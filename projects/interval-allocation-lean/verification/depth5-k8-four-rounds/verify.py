"""Replay a manager's published masks directly on all 63 vertices of T_5."""
import gzip
import json
from itertools import combinations_with_replacement
from pathlib import Path

CAP, K = 16, 8
FULL = (1 << CAP) - 1
SHAPES = {
    "two-three": ("00", "01", "10", "110", "111"),
    "one-balanced": ("0", "100", "101", "110", "111"),
    "comb": ("0", "10", "110", "1110", "1111"),
}
CASES = {}
for shape, words in SHAPES.items():
    clients = [w.ljust(5, "0") for w in words]
    for tag, initial, third, splits in (
        ("2358", (1, 0, 0, 1, 0), 2, False),
        ("3458", (1, 0, 1, 0, 1), 1, False),
        ("3458-split", (1, 0, 1, 0, 1), 1, True),
    ):
        CASES[shape + "-" + tag] = dict(clients=clients, initial=initial, third=third,
                                        splits=splits)


def support(path, clients):
    return tuple(i for i, c in enumerate(clients) if c.startswith(path))


def hierarchy(clients):
    all_sets = set()
    children = {}
    for c in clients:
        for j in range(6):
            v = c[:j]
            s = support(v, clients)
            all_sets.add(s)
            a, b = support(v+"0", clients), support(v+"1", clients)
            if a and b:
                children[s] = (a, b)
    return sorted(all_sets - {tuple(range(5))}), children


def histories(case):
    tree = [(-1, tuple(case["initial"]))]
    current = [0]
    for stage, amount in enumerate((1, case["third"], 3)):
        bumps = (combinations_with_replacement(range(5), amount)
                 if stage == 2 and case["splits"] else ([i]*amount for i in range(5)))
        deltas = [tuple(b.count(i) for i in range(5)) for b in bumps]
        following = []
        for parent in current:
            a = tree[parent][1]
            for d in deltas:
                following.append(len(tree))
                tree.append((parent, tuple(x+y for x, y in zip(a, d))))
        current = following
    return tree


def verify(case, cert):
    clients = case["clients"]
    assert len(set(clients)) == 5 and all(len(v) == 5 for v in clients)
    paths = [bin(i)[3:] for i in range(1, 64)]
    sets = {p: support(p, clients) for p in paths}
    keys = sorted(set(sets.values()) - {(), tuple(range(5))})
    tree = histories(case)
    assert len(tree) == len(cert)
    past = []
    for (parent, q), record in zip(tree, cert):
        assert len(record) == len(keys) and all(0 <= item <= FULL for item in record)
        owner = dict(zip(keys, record))
        owner[()] = 0
        owner[tuple(range(5))] = FULL
        state = {p: owner[sets[p]] for p in paths}
        assert sum(q) <= K and min(q) >= 0
        if parent >= 0:
            assert all(a <= b for a, b in zip(tree[parent][1], q))
            assert tree[parent][1] != q
        for p, mask in state.items():
            size = sum(q[i] for i in sets[p]) if p else K
            need = (1 << size) - 1
            assert any(mask & (need << j) == need << j for j in range(CAP-size+1))
            if parent >= 0:
                assert past[parent][p] & ~mask == 0
            if p:
                sibling = p[:-1] + ("1" if p[-1] == "0" else "0")
                assert not mask & state[sibling] and not mask & ~state[p[:-1]]
        past.append(state)
    return len(tree)


if __name__ == "__main__":
    directory = Path(__file__).resolve().parent
    if not __debug__:
        raise SystemExit("Run the checker with Python assertions enabled.")
    results = json.loads((directory / "results.json").read_text())
    if results != dict.fromkeys(CASES, "MANAGER"):
        raise ValueError("Expected exactly nine winning manager strategies")
    for name, case in CASES.items():
        with gzip.open(directory / (name+".json.gz"), "rt") as f:
            print(name, verify(case, json.load(f)), "prefixes OK")
