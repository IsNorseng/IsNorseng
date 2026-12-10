"""Reproduce the published CSV and verify the meanings of its five columns."""

import csv
import os
import subprocess
import tempfile
from fractions import Fraction
from pathlib import Path


def main():
    root = Path(__file__).resolve().parents[1]
    published = root / "RESULTS.csv"
    with tempfile.TemporaryDirectory() as directory:
        reproduced = Path(directory) / "reproduced.csv"
        subprocess.run(
            [os.environ.get("NODE", "node"), str(root / "verification/results.cjs"), str(reproduced)],
            check=True,
        )
        if reproduced.read_bytes() != published.read_bytes():
            raise ValueError("Generated CSV differs from RESULTS.csv")

    fields = ["depth", "lower_bound", "upper_bound", "midpoint", "guaranteed_absolute_error"]
    qualifying = []
    with published.open(encoding="utf-8", newline="") as stream:
        reader = csv.DictReader(stream)
        if reader.fieldnames != fields:
            raise ValueError("Unexpected columns")
        rows = list(reader)
    if len(rows) != 999:
        raise ValueError("Expected 999 rows")
    for depth, row in enumerate(rows, start=2):
        if row["depth"] != str(depth) or None in row:
            raise ValueError(f"Invalid depth or number of fields at {depth}")
        lower, upper, midpoint, error = (Fraction(row[field]) for field in fields[1:])
        if lower != 2 or upper < lower or 2 * midpoint != upper + lower or 2 * error != upper - lower:
            raise ValueError(f"Invalid enclosure arithmetic at depth {depth}")
        if depth == 5 and upper != Fraction(37, 8):
            raise ValueError("Depth five differs from the certified reserve construction")
        if error <= 1:
            qualifying.append(depth)
    if qualifying != [2, 3, 4]:
        raise ValueError(f"Unexpected depths meeting the accuracy target: {qualifying}")
    print("999 rows reproduced byte for byte. Absolute error <= 1 at depths 2, 3, 4.")


if __name__ == "__main__":
    main()
