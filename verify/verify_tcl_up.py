#!/usr/bin/env python3
"""Deterministic finite checks for the exact first-moment gap, sparse routing, and subdivision repair.

Python 3.9+, standard library only.
"""
from collections import deque
from itertools import combinations
from math import comb, exp, expm1, fsum, isclose, log, log1p, sqrt
from random import Random


def bit_count(x: int) -> int:
    return x.bit_count() if hasattr(x, "bit_count") else bin(x).count("1")


def binomial(n, p):
    """Normalized mass vector, scaled at a mode."""
    j = int((n + 1) * p)
    a = [0.0] * (n + 1)
    a[j] = 1.0
    for i in range(j, n):
        a[i + 1] = a[i] * (n - i) / (i + 1) * (p / (1 - p))
    for i in range(j, 0, -1):
        a[i - 1] = a[i] * i / (n - i + 1) * ((1 - p) / p)
    z = fsum(a)
    return [x / z for x in a]


def exact_m1(n, t):
    """Integer arithmetic at p=1/2, including both sides of the crossing."""
    N = comb(t, 2)
    limit = (1 << N) // comb(n, t)
    tail, mass = 0, 1
    for i in range(N, -1, -1):
        if tail + mass > limit:
            assert tail * comb(n, t) <= 1 << N < (tail + mass) * comb(n, t)
            return i + 1
        tail += mass
        mass = mass * i // (N - i + 1)
    return 0


def gap_scales():
    c = 3 * sqrt(2) / 4
    beta = 7 / 16
    assert isclose(1 - c * c / 2, beta)
    assert isclose(0.5 - (sqrt(2) - c) ** 2 / 2, beta)
    assert beta + 1 / 4 == 11 / 16 and beta - 1 / 4 == 3 / 16
    for i in range(501):
        z = i / 1000
        assert isclose(
            z * z / (1 + z * z) - z / 2,
            -z * (1 - z) ** 2 / (2 * (1 + z * z)),
            abs_tol=1e-14,
        )
        gain = sqrt(2 * (1 - z)) + sqrt(1 - 2 * z) - sqrt(2)
        assert abs(gain) < 1e-12 or gain * (beta - z) > 0
    for t in range(2, 80):
        for k in range(1, t + 1):
            D = k * (t - k) + comb(k, 2)
            for i in range(k + 1):
                assert k * (i * (t - k) + comb(i, 2)) <= i * D
            x = 1 - k / (2 * t)
            assert sqrt(x) - sqrt(2) * x <= 1e-14
    print("Swap exponents and 501 overlap/gain checks passed")
    print("t  m1 (exact up to 256)   outer/K  inner/K   (3)*t/K   (4)*n/K")
    for t in (64, 128, 256, 1024, 8192, 65536):
        n, N = t * t, comb(t, 2)
        L, sig = log(n), sqrt(0.25 * t)
        K = n ** beta / sqrt(L)
        if t <= 256:
            m = exact_m1(n, t)
            r, label = m / N, str(m)
        else:
            # Leading shift from the entropy expansion, not an exact crossing.
            r = 0.5 + sqrt(2) * sig * sqrt(L) / t
            label = "leading r"
        h = 0.5 * t + c * sig * sqrt(L)
        theta = sqrt(L / 2) / sig
        out, inside = binomial(t, 0.5), binomial(t - 1, r)
        outer = (n - t) * fsum(w for i, w in enumerate(out) if i > h) / K
        inner = t * fsum(w for i, w in enumerate(inside) if i < h - 1) / K

        def g(i):
            return theta * max(0, h - i) + exp(-theta * max(0, i - h))

        soft = t * fsum(w * expm1(0.2 * g(i)) for i, w in enumerate(inside)) / K
        k = max(1, int(t / L ** 4))
        fresh = binomial(t - k, 0.5)

        def weighted(i, w):
            x = i + r * (k - 1) - h
            return exp(log(w) + theta * (x - 2 * max(0, -x))) if w else 0.0

        incoming = n * fsum(weighted(i, w) for i, w in enumerate(fresh)) / K
        print(f"{t:5d} {label:>12}       {outer:7.4f}  {inner:7.4f}  {soft:8.4f}  {incoming:8.4f}")
        assert all(0 < x < 20 for x in (outer, inner, soft, incoming))


def exact_examples():
    """Exhaust the candidate family in small fixed-seed graphs."""
    rng = Random(883)
    print("Exact fixed-size optimizations, p=1/2")
    print("n   t   m1   M_t   gap   gap*log(n)/n^(11/16)")
    for n in (16, 18, 20, 22):
        t = round(2 * sqrt(n)) + 1
        back = [rng.getrandbits(i) for i in range(n)]

        def visit(start, need, mask, count):
            if not need:
                return count
            return max(
                visit(i + 1, need - 1, mask | (1 << i), count + bit_count(back[i] & mask))
                for i in range(start, n - need + 1)
            )

        best = visit(0, t, 0, 0)
        m1 = exact_m1(n, t)
        assert 0 <= best <= comb(t, 2)
        print(f"{n:2} {t:3} {m1:4} {best:5} {m1-best:5} {(m1-best)*log(n)/n**(11/16):13.4f}")


def finite_graphs():
    """All graphs on six vertices. Test constrained switching and the swap identity."""
    V = tuple(range(6))
    edges = list(combinations(V, 2))
    order = {e: 1 << i for i, e in enumerate(edges)}

    def mask(B):
        return sum(order[e] for e in combinations(sorted(B), 2))

    candidates = [(set(B), mask(B)) for B in combinations(V, 5) if {0, 1} <= set(B)]

    def winner(g):
        return max(candidates, key=lambda pair: bit_count(g & pair[1]))[0]

    swaps = switches = equal = 0
    B = set(range(3))
    for graph in range(1 << len(edges)):

        def e(A):
            return bit_count(graph & mask(A))

        def degree(w, A):
            return sum(bool(graph & order[tuple(sorted((v, w)))]) for v in A if v != w)

        for k in (1, 2, 3):
            S, T = set(range(k)), set(range(3, 3 + k))
            new = (B - S) | T
            diff = e(new) - e(B)
            rhs = sum(degree(w, B) for w in T) - sum(degree(w, B) for w in S)
            rhs += 2 * (e(S) + e(T)) - e(S | T)
            assert diff == rhs
            swaps += 1
            if diff == 0:
                r, h, theta = e(B) / 3, 1.25, 0.8

                def soft(A):
                    return sum(
                        theta * max(0, h - degree(i, A)) + exp(-theta * max(0, degree(i, A) - h))
                        for i in A
                    )

                budget = max(soft(B), soft(new))
                a = [degree(i, B) - h for i in S]
                x = [degree(j, B - S) + r * (k - 1) - h for j in T]
                err = theta * max(sum(abs(degree(i, A) - r * (k - 1)) for i in A) for A in (S, T))
                bound = 3 * budget + 4 * err - theta * sum(max(0, i) for i in a)
                bound += theta * sum(i - 2 * max(0, -i) for i in x)
                assert bound >= -1e-12
                equal += 1
        W = winner(graph)
        for w in W - {0, 1}:
            old = order[0, w] | order[1, w]
            added = mask(W - {0, 1}) ^ mask(W - {0, 1, w})
            if graph & old == old and not graph & added:
                other = graph ^ old ^ added
                assert bit_count(other) == bit_count(graph) and winner(other) == W
                switches += 1
    assert switches > 0
    print(f"All 32768 six-vertex graphs: {swaps} swaps, {equal} equal-count bounds, {switches} switches")


def hit_test():
    """Exact independence polynomials for all nonempty labelled six-vertex pair graphs S."""
    edges = list(combinations(range(6), 2))
    inside = [
        sum(1 << j for j, (u, v) in enumerate(edges) if m >> u & 1 and m >> v & 1)
        for m in range(64)
    ]
    incident = [sum(1 << j for j, e in enumerate(edges) if u in e) for u in range(6)]
    weights = [
        (p, [p ** bit_count(m) * (1 - p) ** (6 - bit_count(m)) for m in range(64)])
        for p in (0.08, 0.25, 0.5, 0.8)
    ]
    worst = 1e10
    for S in range(1, 1 << len(edges)):
        s = bit_count(S)
        delta = max(bit_count(S & m) for m in incident)
        independent = [m for m, msk in enumerate(inside) if not msk & S]
        for p, w in weights:
            miss = fsum(w[m] for m in independent)
            z = min(p * p * s, p * sqrt(s), p * s / delta)
            worst = min(worst, -log(miss) / z)
            assert miss <= exp(-z / 8) + 1e-12
    print(f"Hit bound: {4 * 32767} cases, minimum -log(miss)/z = {worst:.6f}")


def matching(adj, size):
    """Exact augmenting paths, iterative to avoid recursion limits."""
    mate = [-1] * size
    assigned = [-1] * len(adj)
    for start in range(len(adj)):
        parent = {}
        q = deque([start])
        found = False
        while q and not found:
            i = q.popleft()
            for j in adj[i]:
                if j in parent:
                    continue
                parent[j] = i
                if mate[j] >= 0:
                    q.append(mate[j])
                    continue
                while j != -1:
                    i = parent[j]
                    mate[j], assigned[i], j = i, j, assigned[i]
                found = True
                break
    assert all(
        assigned[i] in adj[i] and mate[assigned[i]] == i
        for i in range(len(adj))
        if assigned[i] >= 0
    )
    matched = sum(j >= 0 for j in assigned)
    left = {i for i, j in enumerate(assigned) if j == -1}
    right = set()
    q = deque(left)
    while q:
        for j in adj[q.popleft()]:
            right.add(j)
            assert mate[j] != -1
            if mate[j] not in left:
                left.add(mate[j])
                q.append(mate[j])
    assert len(adj) - len(left) + len(right) == matched
    return matched


def routing():
    rng = Random(6303)
    print("Fixed B, p=n^(-1/3), near capacity. Totals over 4 samples")
    print("n       pairs  unmatched   zero-options   right-isolation deficit   mean hits/w   matching-test miss")
    for n in (256, 1024, 4096, 16384):
        p = n ** (-1 / 3)
        t = int(sqrt(2 * n / (1 - p)))
        while (1 - p) * comb(t, 2) > n - t:
            t -= 1
        total = unmatched = zeros = hits = forced = 0
        for _ in range(4):
            pairs = list(combinations(range(t), 2))
            rng.shuffle(pairs)
            pairs = pairs[: min(n - t, round(len(pairs) * (1 - p)))]
            index = {e: i for i, e in enumerate(pairs)}
            adj = [[] for _ in pairs]
            for j in range(n - t):
                nbrs = [i for i in range(t) if rng.random() < p]
                for pair in combinations(nbrs, 2):
                    i = index.get(pair)
                    if i is not None:
                        adj[i].append(j)
                        hits += 1
            nonisolated = len({w for row in adj for w in row})
            forced += max(0, len(pairs) - nonisolated)
            total += len(pairs)
            unmatched += len(pairs) - matching(adj, n - t)
            zeros += sum(not row for row in adj)
        assert unmatched >= max(zeros, forced)
        mu = (n + 4 * t - 1) // (4 * t)
        print(
            f"{n:5} {total:8} {unmatched:9} {zeros:14} {forced:23} "
            f"{hits / (4 * (n - t)):13.3f} {(1 - p * p) ** mu:18.5f}"
        )


def sparse_scales():
    print("Independent branch set at p=n^(-1/3)")
    print("log10 n    d/L     one-matching miss    log upper mean unusable")
    for e in (6, 12, 18, 24, 30):
        n = 10 ** e
        p = n ** (-1 / 3)
        t = int(sqrt(2 * n / (1 - p)))
        mu = (n + 4 * t - 1) // (4 * t)
        a = [log(comb(t, j)) + (t - j) * log1p(-p) + (j + comb(j, 2)) * log(p) for j in range(4)]
        a.append(6 * log(p))
        m = max(a)
        bound = log(n - t) + m + log(fsum(exp(x - m) for x in a))
        one_miss = exp(mu * log1p(-p * p))
        print(f"{e:7} {p * sqrt(n) / log(n):9.2f} {one_miss:20.8f} {bound:24.3f}")
    assert bound < -60 and one_miss > 0.999


def repair_checks():
    for i in range(10001):
        z = i / 1000
        if z:
            assert z * max(1 - 1 / z, 0) ** 2 <= 2 * (z * log(z) - z + 1) + 1e-12
        assert max(1 - z, 0) ** 2 <= 2 * ((z * log(z) if z else 0) - z + 1) + 1e-12
    for j in range(1, 30):
        assert 3 ** j - 2 * 3 ** (j - 1) >= 1
    rows = [{(i + j) % 8 for j in range(5)} for i in range(5)]
    checks = 0
    for m in range(1 << 8):
        used = {i for i in range(8) if m >> i & 1}
        if len(used) > 3:
            continue
        N = [set.union(*(rows[i] for i in range(5) if a >> i & 1)) - used for a in range(1, 32)]
        slacks = [len(s) - bit_count(a) for a, s in enumerate(N, 1)]
        if min(slacks) < 0:
            continue
        avoid = set().union(*(s for s, y in zip(N, slacks) if y <= 2))
        for k in range(1, 4 - len(used)):
            for batch in combinations(set(range(8)) - used - avoid, k):
                assert all(len(s - set(batch)) >= bit_count(a) for a, s in enumerate(N, 1))
                checks += 1
    print(f"Repair checks: {checks} Hall batches, 29 rank drops, 10001 transport inputs")
    assert checks


if __name__ == "__main__":
    gap_scales()
    exact_examples()
    finite_graphs()
    hit_test()
    routing()
    sparse_scales()
    repair_checks()
    print("All finite checks passed. These computations do not prove asymptotic statements.")
