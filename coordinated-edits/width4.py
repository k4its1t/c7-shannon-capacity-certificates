"""Exhaust the radius of one and two editable rectangles in the 14-factor library.
Usage: python3 -B width4.py /path/to/c7-shannon-capacity-certificates > result.json
"""

import argparse
import json
import sys
from collections import Counter, defaultdict, deque
from functools import lru_cache
from itertools import combinations, permutations, product
from math import prod
from pathlib import Path


def main(repository):
    sys.path.insert(0, str((repository / "inan700").resolve()))
    import verify as v

    f = v.families()
    sets = list(map(frozenset, f.values()))
    ids = {s: i for i, s in enumerate(v.LABELS)}
    for k in sorted(v.CERT["edits"], key=int):
        for raw in v.CERT["edits"][k]["sets"]:
            if frozenset(raw) not in sets:
                sets.append(frozenset(raw))
    assert len(sets) == 14
    near = list(map(v.nb, sets))
    hit = [[bool(n & s) for s in sets] for n in near]
    x0, x1 = v.nb(f["N"]), v.nb(f["A"] | f["D"])
    counts = {int(k): (val["j"], val["q"]) for k, val in v.CERT["edits"].items()}
    original = v.terminal(v.branches(counts, True))
    assert original == int(v.CERT["M"])
    # Reconstruct the preceding three paired edits, including full geometric checks.
    new_n = sets.index(frozenset(v.CERT["edits"]["4"]["sets"][0]))
    previous = {4: ("NNVN", 2), 5: ("NNNNV", 4), 6: ("NVVVNN", 1)}
    grids = {}
    pre_four = None
    for k, (word, pos) in previous.items():
        g = v.expanded(k, sets, ids, v.CERT["edits"][str(k)])
        if k == 4:
            pre_four = tuple(map(tuple, g))
        row = g[v.SPEC["codes"][str(k)].index(word)]
        assert (row[0], row[pos]) == (ids["N"], ids["V"])
        row[0], row[pos] = new_n, ids["H"]
        counts[k] = v.entire_code(g, sets, x0, x1)
        grids[k] = tuple(map(tuple, g))
    base = grids[4]
    names = v.SPEC["codes"]["4"]
    m_base = v.terminal(v.branches(counts, True))
    assert 3258840600508794624**700 < 10**12600 * m_base < 3258840600508794625**700
    totals = []
    for s in sets:
        h = [0] * 4
        for x in s:
            y = v.sstar(x)
            h[int(y in x0) + 2 * int(y in x1)] += 1
        a, b, c, d = h
        totals.append((len(s), b + c + d, b + c, b - c))

    def value(word):
        j, h, s, t = (prod(totals[a][i] for a in word) for i in range(4))
        return j, j - h + (s - t) // 2

    @lru_cache(None)
    def score(dj, dq):
        j, q = counts[4]
        return v.terminal(v.branches({**counts, 4: (j + dj, q + dq)}, True))

    def separated(a, b):
        return any(not hit[x][y] for x, y in zip(a, b))

    def prefix_report(old, new, rows, index):
        changed = [i for i in range(4) if old[i] != new[i]]
        out = []
        for subset in range(1 << len(changed)):
            mask = {j for t, j in enumerate(changed) if subset >> t & 1}
            w = tuple(new[j] if j in mask else old[j] for j in range(4))
            bad = [
                names[i]
                for i, r in enumerate(rows)
                if i != index and not separated(w, r)
            ]
            j, q = value(w)
            a, b = value(old)
            out.append(
                dict(
                    positions=[j + 1 for j in sorted(mask)],
                    blockers=bad,
                    dj=j - a,
                    dq=q - b,
                )
            )
        return out

    # An external blocker is an old row that the proposed rectangle fails to separate from.
    # A proposal blocked by three old rows cannot occur after deleting at most two.
    col = [
        [
            sum(1 << i for i, w in enumerate(base) if hit[x][w[p]])
            for x in range(len(sets))
        ]
        for p in range(4)
    ]
    bucket = defaultdict(list)
    hist = Counter()
    values = {}
    for w in product(range(len(sets)), repeat=4):
        blocks = col[0][w[0]] & col[1][w[1]] & col[2][w[2]] & col[3][w[3]]
        nblocks = bin(blocks).count("1")
        hist[nblocks] += 1
        if nblocks <= 2:
            bucket[blocks].append(w)
            values[w] = value(w)

    def check_scope(nrows):
        best = m_base
        example = ()
        ties = 0
        examined = improves = 0
        by_group = Counter()
        for indices in combinations(range(len(base)), nrows):
            mask = sum(1 << i for i in indices)
            candidates = list(bucket[0])
            for i in indices:
                candidates.extend(bucket[1 << i])
            if nrows == 2:
                candidates.extend(bucket[mask])
            old = [base[i] for i in indices]
            # Count only genuinely removed rows. Each replacement code is then enumerated once.
            candidates = [w for w in candidates if w not in old]
            oj = sum(values[w][0] for w in old)
            oq = sum(values[w][1] for w in old)
            for chosen in combinations(candidates, nrows):
                if nrows == 2 and not separated(*chosen):
                    continue
                examined += 1
                dj = sum(values[w][0] for w in chosen) - oj
                dq = sum(values[w][1] for w in chosen) - oq
                m = score(dj, dq)
                if m > m_base:
                    improves += 1
                    if nrows == 1:
                        dist = sum(x != y for x, y in zip(old[0], chosen[0]))
                        by_group[dist] += 1
                if m > best:
                    best, ties = m, 0
                    example = tuple(zip(indices, chosen))
                if m == best:
                    ties += 1
        record = dict(
            removed=nrows,
            legal=examined,
            improving=improves,
            improving_by_hamming_distance=dict(by_group),
            maximizers=ties,
            maximum=str(best),
            witness=[(names[i], list(w)) for i, w in example],
        )
        if example:
            grid = list(base)
            for i, w in example:
                grid[i] = w
            jq = v.entire_code(grid, sets, x0, x1)
            assert v.terminal(v.branches({**counts, 4: jq}, True)) == best
            left, right = 3258840600508794624, 3300000000000000000
            assert left**700 < 10**12600 * best < right**700
            while right - left > 1:
                mid = (left + right) // 2
                if mid**700 <= 10**12600 * best:
                    left = mid
                else:
                    right = mid
            assert left**700 < 10**12600 * best < right**700
            record["root_floor_times_1e18"] = left
            record["delta_jq"] = [a - b for a, b in zip(jq, counts[4])]
            if nrows == 1:
                i, w = example[0]
                record["prefixes"] = prefix_report(base[i], w, base, i)
            if nrows == 2:
                indices = [i for i, _ in example]
                direct = []
                for targets in permutations(w for _, w in example):
                    analysis = {}
                    edits = [
                        (i, p, t[p])
                        for i, t in zip(indices, targets)
                        for p, a in enumerate(base[i])
                        if a != t[p]
                    ]
                    # Exact dynamic program on all direct partial edits for this matching.
                    previous_state = {0: None}
                    scores = {0: m_base}
                    for mask in range(1, 1 << len(edits)):
                        trial = list(base)
                        for t, (i, p, a) in enumerate(edits):
                            if mask >> t & 1:
                                word = list(trial[i])
                                word[p] = a
                                trial[i] = tuple(word)
                        if any(
                            not separated(trial[i], w)
                            for i in indices
                            for h, w in enumerate(trial)
                            if i != h
                        ):
                            continue
                        dj, dq = [
                            sum(value(trial[i])[p] - value(base[i])[p] for i in indices)
                            for p in (0, 1)
                        ]
                        scores[mask] = score(dj, dq)
                        for t in range(len(edits)):
                            if not (mask >> t & 1):
                                continue
                            pre = mask ^ (1 << t)
                            if pre in previous_state and scores[pre] <= scores[mask]:
                                previous_state[mask] = (pre, t)
                                break
                    last = (1 << len(edits)) - 1
                    assert scores[last] == best

                    def min_batch(monotone):
                        costs = {0: 0}
                        for state in sorted(scores):
                            if state == 0:
                                continue
                            candidates = [
                                max(costs[pre], bin(state ^ pre).count("1"))
                                for pre in costs
                                if pre & state == pre
                                and (not monotone or scores[pre] <= scores[state])
                            ]
                            if candidates:
                                costs[state] = min(candidates)
                        return costs[last]

                    analysis["geometric_min_batch"] = min_batch(False)
                    analysis["nondecreasing_min_batch"] = min_batch(True)
                    analysis["direct_edit_count"] = len(edits)
                    analysis["legal_direct_states"] = len(scores)
                    path = []
                    if last in previous_state:
                        while last:
                            pre, t = previous_state[last]
                            i, p, a = edits[t]
                            path.append(
                                [names[i], p + 1, a, scores[last] > scores[pre]]
                            )
                            last = pre
                        path.reverse()
                    analysis["direct_nondecreasing_single_steps"] = path
                    analysis["target_matching"] = [
                        [names[i], list(t)] for i, t in zip(indices, targets)
                    ]
                    direct.append(analysis)
                direct.sort(key=lambda a: a["direct_edit_count"])
                record["target_matching"] = direct[0]["target_matching"]
                record["direct_matchings"] = direct
                # Freeze the other 57 rows, but now allow all intermediate library factors,
                # arbitrary detours and either pairing of old and new rows.
                pool = list(bucket[0]) + list(
                    bucket[(1 << indices[0]) | (1 << indices[1])]
                )
                for i in indices:
                    pool.extend(bucket[1 << i])
                pool.sort()
                states = [
                    pair
                    for pair in combinations(range(len(pool)), 2)
                    if separated(pool[pair[0]], pool[pair[1]])
                ]
                j0, q0 = [sum(value(base[i])[p] for i in indices) for p in (0, 1)]
                local_scores = [
                    score(
                        values[pool[a]][0] + values[pool[b]][0] - j0,
                        values[pool[a]][1] + values[pool[b]][1] - q0,
                    )
                    for a, b in states
                ]
                dist = [[sum(x != y for x, y in zip(a, b)) for b in pool] for a in pool]

                def state_index(ws):
                    return states.index(tuple(sorted(pool.index(w) for w in ws)))

                source = state_index(base[i] for i in indices)
                goal = state_index(targets)

                def path_at_cost(limit, monotone):
                    todo = deque([source])
                    parents = {source: None}
                    while todo:
                        node = todo.popleft()
                        if node == goal:
                            path = []
                            while node is not None:
                                path.append([pool[i] for i in states[node]])
                                node = parents[node]
                            return path[::-1], len(parents)
                        a, b = states[node]
                        for t, (c, d) in enumerate(states):
                            if t in parents or (
                                monotone and local_scores[t] < local_scores[node]
                            ):
                                continue
                            cost = min(dist[a][c] + dist[b][d], dist[a][d] + dist[b][c])
                            if cost <= limit:
                                parents[t] = node
                                todo.append(t)
                    return [], len(parents)

                record["detour_pool_rows"] = len(pool)
                record["detour_states"] = len(states)
                for mode, monotone in [
                    ("unrestricted", False),
                    ("nondecreasing", True),
                ]:
                    visited = []
                    for limit in range(1, 9):
                        path, nseen = path_at_cost(limit, monotone)
                        if path:
                            record[mode + "_detours"] = dict(
                                min_batch=limit,
                                shortest_steps=len(path) - 1,
                                smaller_radius_reachable=visited,
                                path=path,
                            )
                            break
                        visited.append(nseen)
        return record

    i = names.index("NNVN")
    single = check_scope(1)
    double = check_scope(2)
    return dict(
        reference_M=str(original),
        starting_M=str(m_base),
        rows=len(base),
        factor_order="BNADOHV then distinct extras in numeric width order and JSON list order",
        factor_count=len(sets),
        histogram=dict(sorted(hist.items())),
        previous_NNVN_prefixes=prefix_report(pre_four[i], base[i], pre_four, i),
        one_row=single,
        two_rows=double,
        distinct_scores=score.cache_info().currsize,
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run Python without -O to enable certificate checks")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repository", type=Path)
    print(json.dumps(main(parser.parse_args().repository), indent=2))
