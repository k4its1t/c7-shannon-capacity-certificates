"""A greedy closure algorithm for direct edits with unique old separators.

Bit i records whether position i has switched. A constraint (i, choices)
requires at least one bit of choices whenever bit i is set.
"""
from collections import deque
from functools import cache
from itertools import combinations
import random


def valid(state, clauses):
    return all(not state & (1 << i) or state & choices for i, choices in clauses)


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit
        mask ^= bit


def closure(n, clauses, cap):
    """Return the greatest reachable state and a feasible path to it."""
    current = 0
    full = (1 << n)-1
    path = [0]
    while current != full:
        @cache
        def complete(state):
            if (state ^ current).bit_count() > cap:
                return None
            for i, choices in clauses:
                if state & (1 << i) and not state & choices:
                    for bit in bits(choices):
                        completion = complete(state | bit)
                        if completion is not None:
                            return completion
                    return None
            return state

        for bit in bits(full ^ current):
            result = complete(current | bit)
            if result is not None:
                current = result
                path.append(current)
                break
        else:
            break
    return current,path


def exact_reachable(n, clauses, cap):
    """A slow independent oracle allowing both additions and reversals."""
    valid_states = [s for s in range(1 << n) if valid(s,clauses)]
    reached, queue = {0}, deque([0])
    while queue:
        x = queue.popleft()
        new = [y for y in valid_states if y not in reached and (x ^ y).bit_count() <= cap]
        queue.extend(new)
        reached.update(new)
    greatest = 0
    for s in reached:
        greatest |= s
    assert greatest in reached
    return greatest, reached


def covers(word, edge):
    return any(word & (1 << i) for i in edge)


def star(n, edges):
    """Variable n is the shared trigger. The other n variables select sets."""
    trigger = 1 << n
    return [(i,trigger) for i in range(n)] + [
        (n,sum(1 << i for i in edge)) for edge in edges]


def conf(a, b):
    return all((x-y)%7 in (0,1,6) for x,y in zip(a,b))


def encode(variables, clauses):
    tags = (len(clauses)-1).bit_length()
    fixed = []
    for j, (neg, choices) in enumerate(clauses):
        values = [2 if i==neg else (0 if choices & (1 << i) else 1)
                  for i in range(variables)]
        fixed.append(values + [6 if j & (1 << i) else 1 for i in range(tags)])
    return fixed, tags


def test():
    rng = random.Random(20261202)
    cases = 0
    for n in range(2,8):
        for _ in range(24):
            clauses = []
            for i in range(n):
                for _ in range(rng.randrange(3)):
                    choices = sum(1 << k for k in range(n) if k!=i and rng.random()<.42)
                    if choices:
                        clauses.append((i,choices))
            for cap in range(1,n+1):
                expected, reached = exact_reachable(n,clauses,cap)
                current,path = closure(n,clauses,cap)
                assert current == expected
                assert path[0] == 0 and path[-1] == current
                assert all(x in reached for x in path)
                assert all(x & y == x and (y ^ x).bit_count() <= cap for x,y in zip(path,path[1:]))
                cases += 1
    print(cases,'random (instance, cap) pairs agree with reversible BFS')
    cases = 0
    for n in range(2,7):
        for _ in range(12):
            edges = [list(e) for e in combinations(range(n),2) if rng.random()<.4]
            minimum = min(x.bit_count() for x in range(1<<n) if all(covers(x,e) for e in edges))
            clauses = star(n,edges)
            words,tags = encode(n+1,clauses)
            assert all(not conf(a,b) for a,b in combinations(words,2))
            for x in range(1<<(n+1)):
                moving = [2*int(bool(x & (1<<i))) for i in range(n+1)] + [0]*tags
                assert valid(x,clauses) == all(not conf(moving,y) for y in words)
            full = (1<<(n+1))-1
            optimum = min(cap for cap in range(1,n+2) if closure(n+1,clauses,cap)[0]==full)
            assert optimum == minimum+1
            cases += 1
    print(cases,'vertex-cover instances agree with direct scheduling and explicit C7 encodings')


if __name__ == '__main__':
    test()
