"""Exact SAT model of a finite request tree; requires Python 3 and CaDiCaL."""
import argparse
import gzip
import json
import subprocess
import tempfile
from pathlib import Path

from verify import CAP, CASES, hierarchy, histories, verify


def solve(name, case, solver, directory, timeout):
    levels, children = hierarchy(case["clients"])
    tree = histories(case)
    clauses, masks = [], []
    last = 0

    def fresh(n):
        nonlocal last
        last += n
        return list(range(last - n + 1, last + 1))

    for h, (parent, requests) in enumerate(tree):
        row = {s: fresh(CAP) for s in levels}
        masks.append(row)
        for s in levels:
            demand = sum(requests[i] for i in s)
            if parent >= 0:
                clauses.extend([-a, b] for a, b in zip(masks[parent][s], row[s]))
            if demand and (parent < 0 or demand != sum(tree[parent][1][i] for i in s)):
                starts = fresh(CAP - demand + 1)
                clauses.append(starts)
                for pos, select in enumerate(starts):
                    clauses.extend([-select, bit] for bit in row[s][pos:pos+demand])
        for s, (left, right) in children.items():
            for j in range(CAP):
                a, b = row[left][j], row[right][j]
                clauses.append([-a, -b])
                if s in row:
                    clauses.append([-a, row[s][j]])
                    clauses.append([-b, row[s][j]])

    with tempfile.TemporaryDirectory() as tmp:
        cnf = Path(tmp) / "game.cnf"
        proof = Path(tmp) / "game.lrat"
        with cnf.open("w", encoding="ascii") as f:
            f.write(f"p cnf {last} {len(clauses)}\n")
            for c in clauses:
                f.write(" ".join(map(str, c)) + " 0\n")
        try:
            run = subprocess.run([solver, "--lrat", "--no-binary", "-q", str(cnf), str(proof)],
                                 timeout=timeout, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        except subprocess.TimeoutExpired:
            return "TIMEOUT"
        if run.returncode == 20:
            # Untrusted until a separate LRAT checker replays the proof.
            for src in (cnf, proof):
                with gzip.open(directory / (name + src.suffix + ".gz"), "wb") as out:
                    out.write(src.read_bytes())
            return "UNSAT_PENDING_PROOF_CHECK"
        if run.returncode != 10:
            raise RuntimeError((run.returncode, run.stderr[:500]))
        true = {x for line in run.stdout.splitlines() if line.startswith(b"v ")
                for x in map(int, line.split()[1:]) if x > 0}
        cert = [[sum(1 << n for n, v in enumerate(row[s]) if v in true)
                 for s in levels] for row in masks]
        verify(case, cert)
        with gzip.open(directory / (name + ".json.gz"), "wt", encoding="ascii") as out:
            json.dump(cert, out, separators=(",", ":"))
        return "MANAGER"


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("solver")
    parser.add_argument("--timeout", type=int, default=3)
    args = parser.parse_args()
    directory = Path(__file__).resolve().parent
    results = {}
    for name, case in CASES.items():
        verdict = solve(name, case, args.solver, directory, args.timeout)
        results[name] = verdict
        print(name, verdict, flush=True)
        (directory / "results.json").write_text(json.dumps(results, indent=2) + "\n")
        if verdict.startswith("UNSAT"):
            break
