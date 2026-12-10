"""Audit the structural part of the two-growing-path proof, on T_5."""
from collections import deque


def ancestor(a, b):
    while b > a:
        b //= 2
    return a == b


def check(depth):
    size = 2 ** (depth + 1)
    start = (frozenset({1}), 0)
    todo, seen = deque([start]), {start}
    transitions = 0

    def labels(support, left):
        if not left:
            return {v: 'left' for v in support}
        fork = left // 2
        right = left ^ 1
        return {v: 'full' if ancestor(v, fork) else
                   'left' if ancestor(left, v) else
                   'right' if ancestor(right, v) else 'invalid'
                for v in support}

    while todo:
        support, left = todo.popleft()
        old = labels(support, left)
        for v in range(2, size):
            if v in support or v // 2 not in support:
                continue
            new_left = left
            if (v ^ 1) in support:
                if left:  # Existing unique fork plus new fork would give width 3.
                    continue
                new_left = v ^ 1
            added = support | {v}
            new = labels(added, new_left)
            assert all(new[x] == old[x] or new[x] == 'full' for x in old)
            for x in added:
                assert new[x] != 'invalid'
                if x != 1:
                    assert new[x // 2] in ('full', new[x])
                for y in added:
                    if not ancestor(x, y) and not ancestor(y, x):
                        assert {new[x], new[y]} == {'left', 'right'}
            transitions += 1
            state = (added, new_left)
            if state not in seen:
                seen.add(state)
                todo.append(state)
    print(f"T_{depth}: {len(seen)} reachable labeled supports, {transitions} legal extensions")


if __name__ == '__main__':
    check(5)
