"""Linear-memory costs of disjoint fresh purchases, with no placement constraints.

State entries are (last crossed threshold, current block capacity).
All block sizes are integer multiples of 1/scale. Actual requests are real.
"""
from functools import cache


def minimax(scale, targets=None, clients=16):
    @cache
    def solve(state):
        past = sum(threshold for threshold, _ in state)
        worst = 0
        for index, (threshold, capacity) in enumerate(state):
            if index and state[index - 1] == state[index]:
                continue
            outside = past - threshold
            if outside + capacity >= scale:
                continue
            rest = state[:index] + state[index + 1:]
            max_useful = scale - outside
            if targets is None:
                choices = range(capacity + 1, max_useful + 1)
            else:
                target = next(value for value in targets if value > capacity)
                choices = [min(target, max_useful)]
            best = min(purchase + solve(tuple(sorted(rest + ((capacity, purchase),))))
                       for purchase in choices)
            worst = max(worst, best)
        return worst

    # At most scale-1 distinct clients can pass the first strict threshold.
    start = ((0, 1),) * min(clients, scale - 1)
    value = solve(start)
    first_costs = {size: size + solve(tuple(sorted(start[1:] + ((1, size),))))
                   for size in range(2, scale + 1)} if targets is None else {}
    return value, first_costs


if __name__ == "__main__":
    d7, first7 = minimax(7)
    d8, _ = minimax(8)
    d8_fixed, _ = minimax(8, (3, 5, 8))
    assert (d7, d8, d8_fixed) == (17, 20, 21)
    assert list(first7.values()) == [18, 17, 18, 19, 20, 21]
    print("All adaptive purchases: scale 7 ->", d7, "; scale 8 ->", d8)
    print("Scale 7, total cost by first purchase:", first7)
    print("Scale 8, targets 3, 5, 8 ->", d8_fixed)
