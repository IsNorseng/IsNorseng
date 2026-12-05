"""Exhaustively check the four-half-cell strategy for the depth-four upper bound."""
from collections import deque
from dataclasses import dataclass


@dataclass(frozen=True)
class State:
    group_heavy: tuple
    clients: tuple
    side: tuple
    group_masks: tuple
    client_masks: tuple


def replace(values, i, v):
    return (*values[:i], v, *values[i + 1:])


def valid(g, b):
    floors = [sum(b[2*i:2*i+2]) for i in range(4)]
    return (all(g[i] or floors[i] < 2 for i in range(4))
            and sum(max(2*g[i], floors[i]) for i in range(4)) < 4)


def add_event(s, group_event, i):
    g, b, side, gm, bm = s.group_heavy, s.clients, s.side, s.group_masks, s.client_masks
    q = i if group_event else i//2
    if group_event:
        if g[i]:
            return None
        g = replace(g, i, 1)
    else:
        if b[i] == 2:
            return None
        b = replace(b, i, b[i]+1)
    if not valid(g, b):
        return None
    if side[q] == -1:
        tag = next(j for j in range(4) if j not in side)
        side = replace(side, q, tag)
    a = side[q]
    unit = 3 if a == 0 else 12
    other_unit = unit ^ 15
    outer = 1 if a == 0 else 8
    inner = unit ^ outer
    def suitable(mask):
        return (all(not(gm[k]&mask) for k in range(4) if k != q) and
                all(not(m&mask) for m in bm))
    if group_event:
        assert a < 2
        assert all(not(gm[k]&unit) for k in range(4) if k!=q)
        gm = replace(gm,q,gm[q]|unit)
    else:
        if b[i] == 2:
            choices = [other_unit if b[i^1] else 6]
        elif 2 in b:
            choices = [outer,outer^9]
        elif a == 2:
            choices = [1,2,4,8]
        else:
            choices = [inner if b[i^1] else outer]
        try:
            mask = next(m for m in choices if suitable(m))
        except StopIteration:
            raise AssertionError((s,group_event,i,choices)) from None
        bm = replace(bm,i,bm[i]|mask)
        gm = replace(gm,q,gm[q]|mask)
    return State(g,b,side,gm,bm)


def check():
    initial = State((0,)*4,(0,)*8,(-1,)*4,(0,)*4,(0,)*8)
    seen = {initial}
    queue = deque([initial])
    transitions = 0
    while queue:
        state = queue.popleft()
        for group_event, count in ((True,4),(False,8)):
            for i in range(count):
                nxt = add_event(state,group_event,i)
                if nxt is None:
                    continue
                transitions += 1
                if nxt not in seen:
                    seen.add(nxt)
                    queue.append(nxt)
    print(len(seen), transitions)


if __name__ == '__main__':
    check()
