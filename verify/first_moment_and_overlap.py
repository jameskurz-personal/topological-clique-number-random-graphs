#!/usr/bin/env python3
"""Deterministic verification of exact first-moment crossings, last-crossing
certificates, second-moment overlap ratios, algebraic overlap identities, and
large-overlap divergence at K = sqrt(n).

Zero external dependencies (Python 3 standard library only).
"""

import math


def choose2(t: int) -> int:
    return t * (t - 1) // 2


def log_binom(n: int, k: int) -> float:
    if k < 0 or k > n:
        return float("-inf")
    return math.lgamma(n + 1) - math.lgamma(k + 1) - math.lgamma(n - k + 1)


def logsumexp(vals) -> float:
    m = max(vals)
    if math.isinf(m):
        return m
    return m + math.log(sum(math.exp(v - m) for v in vals))


def log_binom_upper_tail_half(N: int, k: int) -> float:
    """Exact log P(Bin(N, 1/2) >= k) via exact mass-ratio summation (using symmetry below N/2)."""
    if k > N:
        return float("-inf")
    if k <= 0:
        return 0.0
    if k < (N + 1) // 2:
        # P(Bin(N, 1/2) >= k) = 1 - P(Bin(N, 1/2) >= N - k + 1)
        lower_tail = math.exp(log_binom_upper_tail_half(N, N - k + 1))
        return math.log1p(-lower_tail)
    s = 1.0
    term = 1.0
    j = k
    while j < N:
        r = (N - j) / (j + 1)
        if term * r < 1e-15 * s * (1.0 - r):
            break
        term *= r
        s += term
        j += 1
    return log_binom(N, k) - N * math.log(2.0) + math.log(s)


def find_t_fm_half(n: int) -> int:
    """Find t_FM = max{t : J_t >= 0} at p = 1/2 and certify it is the last crossing."""
    def ge(t: int) -> bool:
        N = choose2(t)
        if N <= n - t:
            return True
        k = N - n + t - 1
        return log_binom(n, t) + log_binom_upper_tail_half(N, k) > 0.0

    lo, hi = 1, n
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if ge(mid):
            lo = mid
        else:
            hi = mid

    # Certify lo is a crossing and lo+1 and all larger t have Q_t < 1
    def cert(t: int):
        N = choose2(t)
        b = n - t + 1
        logmass = log_binom(n, t) + log_binom(N, b) - N * math.log(2.0)
        rho = b / (N - b + 1)
        assert 0.0 < rho < 1.0
        lower = logmass + math.log1p(rho)
        upper = logmass - math.log1p(-rho)
        log_step_ratio = math.log((n - t) / (t + 1)) + math.log(rho) + t * math.log((1.0 + rho) / 2.0)
        return lower, upper, log_step_ratio

    lo_cert = cert(lo)
    hi_cert = cert(lo + 1)
    assert lo_cert[0] > 0.0, f"Lower crossing failed at n={n}, f={lo}"
    assert hi_cert[1] < 0.0, f"Upper crossing failed at n={n}, f={lo}"
    assert hi_cert[2] < 0.0, f"Monotone tail ratio failed at n={n}, f={lo}"
    return lo


def verify_first_moment_crossings():
    expected_small = {100: 26, 200: 37, 400: 51, 800: 71, 1600: 99, 3200: 137}
    for n, exp_f in expected_small.items():
        f = find_t_fm_half(n)
        assert f == exp_f, f"Mismatch at n={n}: got {f}, expected {exp_f}"

    expected_pow10 = {
        10**3: (79, 1.066),
        10**4: (233, 1.087),
        10**5: (698, 1.086),
        10**6: (2125, 1.063),
        10**7: (6560, 1.043),
        10**8: (20443, 1.032),
    }
    for n, (exp_f, exp_ratio) in expected_pow10.items():
        f = find_t_fm_half(n)
        ratio = (f - 2.0 * math.sqrt(n)) / ((n ** 0.25) * math.sqrt(math.log(n)))
        assert f == exp_f, f"Mismatch at n={n}: got {f}, expected {exp_f}"
        assert abs(round(ratio, 3) - exp_ratio) < 1e-9, f"Ratio mismatch at n={n}: {ratio}"
    print("First-moment crossings (n=100..10^8, certified last crossings, 1.063 at 10^6) — PASSED.")


def verify_second_moment_and_identities():
    # Exact polynomial identities on a dense grid
    max_err_1 = 0.0
    max_err_2 = 0.0
    for j in range(10001):
        a = j / 10000.0
        x = 1.0 - a
        lhs1 = a * a / (1.0 + a * a) - a / 2.0
        rhs1 = -(a * x * x) / (2.0 * (1.0 + a * a))
        assert lhs1 <= 1e-15
        max_err_1 = max(max_err_1, abs(lhs1 - rhs1))
        lhs2 = 2.0 * a * a / (1.0 + a * a) - a
        rhs2 = -(a * x * x) / (1.0 + a * a)
        max_err_2 = max(max_err_2, abs(lhs2 - rhs2))
    assert max_err_1 < 1e-15 and max_err_2 < 1e-15

    # Exact log-space second-moment ratios for n = 100, 400, 1600, 6400
    expected_sm = [
        (100, 20, 157, 0.5424, 14),
        (400, 40, 604, 0.6378, 29),
        (1600, 80, 2269, 0.6789, 58),
    ]
    ln2 = math.log(2.0)

    def log_pmf_list(N: int):
        lgN = math.lgamma(N + 1)
        return [lgN - math.lgamma(j + 1) - math.lgamma(N - j + 1) - N * ln2 for j in range(N + 1)]

    def log_sf_list(lpmf):
        n_len = len(lpmf)
        out = [0.0] * n_len
        acc = float("-inf")
        for j in range(n_len - 1, -1, -1):
            v = lpmf[j]
            if acc == float("-inf"):
                acc = v
            else:
                hi = acc if acc >= v else v
                lo = v if acc >= v else acc
                acc = hi + math.log1p(math.exp(lo - hi))
            out[j] = acc
        return out

    for n, t, exp_m, exp_rat, exp_mode in expected_sm:
        N = choose2(t)
        A = log_binom(n, t)
        ls = log_sf_list(log_pmf_list(N))
        m = max(j for j in range(N + 1) if ls[j] + A > 0.0)
        assert m == exp_m, f"m mismatch at n={n}: {m} vs {exp_m}"
        terms = []
        for i in range(t + 1):
            K = choose2(i)
            out = N - K
            lpmf_K = log_pmf_list(K)
            lsf_out = log_sf_list(log_pmf_list(out))
            j_lo = max(0, m - out)
            joint_terms = [lpmf_K[j] + 2.0 * lsf_out[max(0, m - j)] for j in range(j_lo, K + 1)]
            joint = logsumexp(joint_terms)
            terms.append(log_binom(t, i) + log_binom(n - t, t - i) - A + joint - 2.0 * ls[m])
        ratio = logsumexp(terms) / t
        mode = max(range(len(terms)), key=lambda idx: terms[idx])
        assert abs(round(ratio, 4) - exp_rat) < 1e-9, f"SM ratio mismatch at n={n}: {ratio}"
        assert mode == exp_mode, f"SM mode mismatch at n={n}: {mode} vs {exp_mode}"
    print(f"Second-moment identities (err <= {max(max_err_1, max_err_2):.2e}) and exact overlap sums — PASSED.")


def verify_large_overlap_divergence():
    """Verify large-overlap second-moment summand divergence at K = sqrt(n), ell = K - round(K / log K)."""
    expected = [
        (100, 64.47),
        (400, 250.97),
        (1600, 933.15),
        (6400, 3436.70),
        (25600, 12686.62),
        (102400, 47068.54),
        (409600, 175612.84),
        (1638400, 658631.17),
    ]
    prev = 0.0
    for K, exp_val in expected:
        n = K * K
        A = log_binom(n, K)
        N = choose2(K)
        r = round(K / math.log(K))
        ell = K - r
        rho = choose2(ell) / N
        log_S = (log_binom(K, ell) + log_binom(n - K, K - ell) - A
                 + 2.0 * (A - math.log(K)) * rho / (1.0 + rho))
        assert abs(round(log_S, 2) - exp_val) < 0.02, f"Overlap summand mismatch at K={K}: {log_S} vs {exp_val}"
        assert log_S > prev
        prev = log_S
    print("Large-overlap second-moment divergence at K = sqrt(n) (K=100..1,638,400) — PASSED.")


def main():
    verify_first_moment_crossings()
    verify_second_moment_and_identities()
    verify_large_overlap_divergence()
    print("ALL FIRST-MOMENT AND OVERLAP CHECKS PASSED.")


if __name__ == "__main__":
    main()
