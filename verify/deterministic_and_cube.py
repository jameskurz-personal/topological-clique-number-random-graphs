#!/usr/bin/env python3
"""Deterministic verification of the finite-graph lemmas (Section 2, Section 6.2)
and finite p-biased cube influence identities (Section 4).

Zero external dependencies (Python 3 standard library only).
"""

import math


def popcount(x: int) -> int:
    return bin(x).count("1")


def verify_exhaustive_graphs():
    """Verify Lemmas 2.2, 2.3, and swap optimality across all labelled simple graphs on n = 2..5."""
    graphs = 0
    steps = 0
    deletions = 0
    swaps = 0

    for n in range(2, 6):
        edges = [(i, j) for i in range(n) for j in range(i)]
        m_edges = len(edges)
        z = 1 << n

        edge_mask = [0] * z
        pop = [0] * z
        for b in range(z):
            pop[b] = popcount(b)
            em = 0
            for idx, (i, j) in enumerate(edges):
                if (b >> i) & 1 and (b >> j) & 1:
                    em |= 1 << idx
            edge_mask[b] = em

        for g in range(1 << m_edges):
            graphs += 1
            best = [-1] * (n + 1)
            win = [0] * (n + 1)
            val = [0] * z
            for b in range(1, z):
                v = popcount(edge_mask[b] & g)
                val[b] = v
                t = pop[b]
                if v > best[t]:
                    best[t] = v
                    win[t] = b

            # Lemma 2.2: two-sided step bounds on F_{t+1} - F_t
            for t in range(1, n):
                steps += 1
                diff_m = best[t + 1] - best[t]
                assert diff_m >= 0, f"M not monotone at n={n}, g={g}, t={t}"
                assert diff_m * (t + 1) <= 2 * best[t + 1], f"Averaging bound failed at n={n}, g={g}, t={t}"
                assert diff_m <= t, f"Strict decrease bound failed at n={n}, g={g}, t={t}"

            # Lemma 2.3: deletion stability under restricted bitmask order
            for t in range(1, n + 1):
                bt = win[t]
                for w in range(z):
                    if w & bt:
                        continue
                    deletions += 1
                    best_w = -1
                    win_w = 0
                    for b in range(1, z):
                        if pop[b] == t and not (b & w):
                            if val[b] > best_w:
                                best_w = val[b]
                                win_w = b
                    assert win_w == bt, f"Deletion stability failed at n={n}, g={g}, t={t}, w={w}"

                # Swap optimality (Section 7.3)
                if 1 <= t < n:
                    for v in range(n):
                        if not ((bt >> v) & 1):
                            continue
                        for w in range(n):
                            if (bt >> w) & 1:
                                continue
                            swaps += 1
                            b_swap = (bt ^ (1 << v)) | (1 << w)
                            assert val[b_swap] <= val[bt], "Swap optimality failed"

    assert graphs == 1098
    print(f"Exhaustive graphs (n=2..5): {graphs} graphs, {steps} step checks, "
          f"{deletions} deletion checks, {swaps} swap checks — ALL PASSED.")


def verify_biased_cube():
    """Verify exact p-biased cube influence identities (Section 4) for n = 2..4."""
    max_resid = 0.0
    cases = 0
    for n in range(2, 5):
        edges = [(i, j) for i in range(n) for j in range(i)]
        m_edges = len(edges)
        z = 1 << n
        edge_mask = [0] * z
        pop = [0] * z
        for b in range(z):
            pop[b] = popcount(b)
            em = 0
            for idx, (i, j) in enumerate(edges):
                if (b >> i) & 1 and (b >> j) & 1:
                    em |= 1 << idx
            edge_mask[b] = em

        m_table = [[0] * (n + 1) for _ in range(1 << m_edges)]
        for g in range(1 << m_edges):
            for b in range(1, z):
                v = popcount(edge_mask[b] & g)
                t = pop[b]
                if v > m_table[g][t]:
                    m_table[g][t] = v

        for p in (0.001, 0.1, 0.3, 0.5, 0.8, 0.99):
            q = 1.0 - p
            weights = [(p ** popcount(g)) * (q ** (m_edges - popcount(g)))
                       for g in range(1 << m_edges)]
            assert abs(sum(weights) - 1.0) < 1e-14
            for t in range(2, n + 1):
                mu = sum(weights[g] * m_table[g][t] for g in range(1 << m_edges))
                deltas = []
                tot_present_piv = 0.0
                for e in range(m_edges):
                    bit = 1 << e
                    d_e = 0.0
                    in_e = 0.0
                    l1_e = 0.0
                    l2_e = 0.0
                    for g in range(1 << m_edges):
                        wt = weights[g]
                        m_plus = m_table[g | bit][t]
                        m_minus = m_table[g & ~bit][t]
                        h = m_plus - m_minus
                        assert h in (0, 1)
                        x = 1 if (g & bit) else 0
                        deriv = (x - p) * h
                        d_e += wt * h
                        in_e += wt * x * h
                        l1_e += wt * abs(deriv)
                        l2_e += wt * deriv * deriv
                    deltas.append(d_e)
                    tot_present_piv += in_e
                    max_resid = max(
                        max_resid,
                        abs(d_e - deltas[0]),
                        abs(in_e - p * d_e),
                        abs(l1_e - 2.0 * p * q * d_e),
                        abs(l2_e - p * q * d_e),
                    )
                assert tot_present_piv <= mu + 1e-12
                cases += 1

    assert max_resid < 1e-14, f"Residual too large: {max_resid}"
    print(f"Biased cube (n=2..4): {cases} cases, max identity residual = {max_resid:.3e} — PASSED.")


def verify_hall_rounding():
    """Verify greedy matching rounding inequality across all 220,314 feasible (n, t) up to n = 2999."""
    count = 0
    for n in range(2, 3000):
        hi = min(n, math.ceil(3.0 * math.sqrt(n)))
        for t in range(2, hi + 1):
            s = n // 2 + 1
            if s > min(t * (t - 1) // 2, n - t):
                continue
            mu = (n + 4 * t - 1) // (4 * t)
            lhs = (s + 2 * t - 4) // (2 * t - 3)
            assert lhs >= mu, f"Rounding failed at n={n}, t={t}"
            count += 1
    assert count == 220314
    print(f"Hall greedy-matching rounding: {count:,} feasible (n, t) pairs through n=2999 — PASSED.")


def main():
    verify_exhaustive_graphs()
    verify_biased_cube()
    verify_hall_rounding()
    print("ALL DETERMINISTIC AND BIASED-CUBE CHECKS PASSED.")


if __name__ == "__main__":
    main()
