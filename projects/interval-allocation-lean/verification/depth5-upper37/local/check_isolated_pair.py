"""Audit the isolated-pair lemma and its grid boundary case using exact finite minimax.

Usage: python3 check_isolated_pair.py [largest_integer_budget]
Every round increases one of the two integer demands by one.
Both witnesses must lie in a single one of the two physical intervals.
"""
from functools import cache
import sys


def make_solver(old_length, budget, outside_length):
    locations = []
    for length in range(budget + 1):
        inside = range(old_length - length + 1)
        outside = range(old_length, old_length + outside_length - length + 1)
        block = (1 << length) - 1
        locations.append(tuple(block << start for start in (*inside, *outside)))

    @cache
    def winning(a, b, owned_a, owned_b):
        if a + b == budget:
            return True
        if not any(winning(a + 1, b, owned_a | block, owned_b)
                   for block in locations[a + 1] if not block & owned_b):
            return False
        return any(winning(a, b + 1, owned_a, owned_b | block)
                   for block in locations[b + 1] if not block & owned_a)

    return winning


def check(limit):
    comparisons = 0
    for old_length in range(1, limit):
        for budget in range(old_length + 1, limit + 1):
            for outside in range(budget + 1):
                winning = make_solver(old_length, budget, outside)
                for a in range(old_length + 1):
                    for b in range(old_length - a + 1):
                        required = (budget - min(a, b)
                                    if budget == old_length + 1 else budget)
                        owned_a = (1 << a) - 1
                        owned_b = ((1 << b) - 1) << (old_length - b)
                        actual = winning(a, b, owned_a, owned_b)
                        if actual != (outside >= required):
                            raise RuntimeError((old_length, budget, outside, a, b, actual))
                        comparisons += 1
                winning.cache_clear()
    print(f"PASS: {comparisons} configurations, integer H <= {limit}")


if __name__ == "__main__":
    check(int(sys.argv[1]) if len(sys.argv) > 1 else 8)
