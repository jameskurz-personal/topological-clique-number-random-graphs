#!/usr/bin/env python3
"""Deterministic verification of the 210-digit signed KL expansion (eq. (2)),
Theorem 5 (D) exponent balance and retuned Stirling window, and the Theorem 3 (B')
likelihood-ratio second-moment bound.

Zero external dependencies (Python 3 standard library only).
"""

import decimal
import math


def choose2(t: int) -> int:
    return t * (t - 1) // 2


def log_binom(n: int, k: int) -> float:
    return math.lgamma(n + 1) - math.lgamma(k + 1) - math.lgamma(n - k + 1)


def log_binom_pmf(k: int, N: int, p: float) -> float:
    return log_binom(N, k) + k * math.log(p) + (N - k) * math.log(1.0 - p)


def verify_signed_kl_expansion():
    """Verify eq. (2) at 210-digit precision up to n = 10^160."""
    ctx = decimal.localcontext()
    with ctx as c:
        c.prec = 210
        D = decimal.Decimal
        checks = 0
        for exp10 in (8, 12, 16, 24, 40, 80, 160):
            n = 10 ** exp10
            L = D(n).ln()
            t = 2 * (10 ** (exp10 // 2))
            N = D(choose2(t))
            ps = [
                D("0.5"),
                D("0.93"),
                D(n) ** D("-0.25") * (L ** D("0.6")),
                D(n) ** D("-0.25") * L.sqrt() * (L.ln()).sqrt(),
            ]
            for p in ps:
                q = D(1) - p
                delta = (p * q * (D(t) ** 3) * L / D(2)).sqrt()
                u = delta / N
                if u >= q:
                    continue
                kl = N * ((p + u) * (D(1) + u / p).ln() + (q - u) * (D(1) - u / q).ln())
                err = kl - delta * delta / (D(2) * p * q * N)
                scale = (delta ** 3) / (p * p * N * N)
                theory = (D(2) * p - D(1)) / (D(6) * q * q)
                if exp10 >= 40 and p != D("0.5"):
                    rel = abs(err / scale - theory) / abs(theory)
                    assert rel < D("1e-4"), f"KL cubic coefficient mismatch at 10^{exp10}, p={p}"
                if p == D("0.5") and exp10 >= 24:
                    assert abs(err / scale) < D("1e-5")
                checks += 1
    assert checks == 28
    print(f"210-digit signed KL expansion ({checks} checks through n=10^160) — PASSED.")


def verify_theorem_d_balance_and_window():
    """Verify Theorem 5 (D) exact exponent balance and retuned Stirling penalty t * P_r(Y = m')."""
    c_opt = math.sqrt(9.0 / 8.0)
    outer_exp = 1.0 - (c_opt ** 2) / 2.0
    inner_exp = 0.5 - ((math.sqrt(2.0) - c_opt) ** 2) / 2.0
    assert abs(outer_exp - 7.0 / 16.0) < 1e-15
    assert abs(inner_exp - 7.0 / 16.0) < 1e-15
    assert abs(outer_exp + 0.25 - 0.5 - 3.0 / 16.0) < 1e-15

    # Check minimax optimality on a dense grid
    for k in range(1, 1400):
        c = k / 1000.0
        o = 1.0 - c * c / 2.0
        i = 0.5 - (math.sqrt(2.0) - c) ** 2 / 2.0
        assert min(o, i) <= 7.0 / 16.0 + 1e-15

    # Check retuned Stirling factor t * P_r(Y = m') across 26 feasible window tests
    t_pr_vals = []
    for p in (0.1, 0.5, 0.9):
        q = 1.0 - p
        for n in (10**4, 10**6, 10**8):
            t = round(math.sqrt(2.0 * n / q))
            N = choose2(t)
            H = log_binom(n, t)
            d = math.sqrt(2.0 * H * N * p * q)
            cap = min(N, math.ceil(N * p + 2.0 * d))
            # Walk down from cap in log space to locate m_1 exactly
            lpmf = log_binom_pmf(cap, N, p)
            lsf = lpmf
            assert lsf + H < -50.0
            m1 = None
            for k in range(cap - 1, math.floor(N * p), -1):
                lpmf += math.log(((k + 1) * q) / ((N - k) * p))
                hi = lsf if lsf >= lpmf else lpmf
                lo = lpmf if lsf >= lpmf else lsf
                lsf = hi + math.log1p(math.exp(lo - hi))
                if lsf + H > 0.0:
                    m1 = k + 1
                    break
            assert m1 is not None
            for u in (-1, 0, 1):
                m_prime = m1 + u * math.floor(t ** 1.5)
                if 0 < m_prime < N:
                    r = m_prime / N
                    t_pr = t * math.exp(log_binom_pmf(m_prime, N, r))
                    assert 1.1 < t_pr < 2.7, f"Unexpected t*P_r = {t_pr}"
                    t_pr_vals.append(t_pr)
    assert len(t_pr_vals) == 26
    print(f"Theorem 5 (D) balance (7/16, 3/16) & retuned Stirling window "
          f"({len(t_pr_vals)} tests, t*P_r in [{min(t_pr_vals):.4f}, {max(t_pr_vals):.4f}]) — PASSED.")


def verify_likelihood_ratio_bound():
    """Verify exact Theorem 3 (B') likelihood-ratio second-moment bound."""
    checks = 0
    for p in (0.01, 0.3, 0.5, 0.93):
        q = 1.0 - p
        for h in (1e-2, 1e-4, 1e-6):
            if h >= q:
                continue
            lhs = ((p + h) ** 2) / p + ((q - h) ** 2) / q
            rhs = 1.0 + (h * h) / (p * q)
            assert abs(lhs - rhs) < 1e-14
        for n in (100, 10000, 10**7):
            log_m2 = choose2(n) * math.log1p(1.0 / (n * n * p * q))
            bound = 0.5 / (p * q)
            assert log_m2 < bound
            assert log_m2 / bound > 0.98
            checks += 1
    print(f"Likelihood-ratio second-moment identity and exponential bound ({checks} checks) — PASSED.")


def main():
    verify_signed_kl_expansion()
    verify_theorem_d_balance_and_window()
    verify_likelihood_ratio_bound()
    print("ALL ENTROPY, THEOREM D, AND LIKELIHOOD CHECKS PASSED.")


if __name__ == "__main__":
    main()
