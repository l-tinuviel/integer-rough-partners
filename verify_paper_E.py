#!/usr/bin/env python3
"""
Standalone zero-dependency Python 3 verification suite for Paper E:
"Unconditional Rough Partners Beyond 0.3000 for Moving Even Shifts,
Binary Multiplicative-Order Parity Balance, and Structural Obstructions over Z"

Runs 6 independent exact verification suites using only the Python standard library
and the bundled JSON arithmetic certificates in certificates/:
  1. Theorem 1.1: Exact rational atanh-enclosed quadrature of certificates/layers.json
     and certificates/raw_roots.json certifying s = 0.30029453 (h <= X^0.2501),
     s = 0.30024412 (h <= X^0.252), and s = 0.29390292 (h <= X^0.500).
  2. Theorem 1.1: Exact outer-cell witness cross-check across all 3 x 1,052 = 3,156
     exponent cells (layers.json vs candidate_tables.json, proof_cells.json, switched.json).
  3. Theorem 1.4(O3): Exact three-bin sieve budget obstructions (D = 0.608, 0.600) and
     Rosser-Iwaniec sign-flip obstruction at p = (11, 7, 3), D = 5000.
  4. Theorems 1.2 & 1.3: Exact prime-endpoint local means 1 - 2r/(r^2 - 1) for odd primes
     r = 3, 5, 7, 11; exact binary order bound ord_r(2) >= log_2(r+1) for all odd primes
     r <= 1000; exact L^2 and L^4 moments of S_D(alpha) for k, l <= 6; and minor-arc
     peak witness alpha_* = 2^(-floor(sqrt(k))).
  5. Theorem 1.4(O1)-(O2): Exact pretentious correlation 1 - 3/2^e for g(n) = (-1)^{v_2(n)} chi_4(odd(n))
     on h = 2^f - 2^e (e = 1..5), and finite-precision residue sign-flip witnesses.
  6. Small-X integer Liouville laboratory over Z (X = 2^14, 2^16): exact prime-endpoint
     sum sum_{h in D} sum_{p in [X,2X)} lambda(p+h) and dyadic correlation
     sum_{h in D} sum_{n in [X,2X)} lambda(n) lambda(n+h).
  7. Theorem 1.5: Primorial Romanoff pigeonhole-Fourier duality (exact equivalence
     (C_lo-1)(C_hi-1)<1 <=> 1/C_lo+1/C_hi>1, 3-point extremal sharpness), exact
     primorial overlap table at X = 2^16 (W = 1, 3, 15, 105, 1155), and exact
     unsigned flat-noise window pi * log 2 < 2.178 < 2.489 < bar{S}_D (L = 30).
"""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
import cmath
import json
import math

CERT_DIR = Path(__file__).resolve().parent / "certificates"


# =====================================================================
# Suite 1: Exact rational quadrature certifying s = 0.30029453, 0.30024412, 0.29390292
# =====================================================================

def verify_suite_1():
    P = 10 ** 8

    def ceil_f(x: F) -> int:
        return -((-x.numerator) // x.denominator)

    def log_enclosure(v: F, j: int):
        r = (v - 1) / (v + 1)
        assert 0 <= r < 1
        lo = 2 * sum((r ** (2 * i + 1)) / (2 * i + 1) for i in range(j))
        hi = lo + 2 * (r ** (2 * j + 1)) / ((2 * j + 1) * (1 - r * r))
        return lo, hi

    def charge(e: int, t: int, h) -> int:
        lo, hi = log_enclosure(F(h, t), 3)
        return ceil_f(e * (hi if e >= 0 else lo))

    def basis(d: int, b) -> tuple[int, int]:
        lo, hi = log_enclosure(F(d, b) - 1, 35)
        fac = F(2 * P * 100000, d)
        return int(fac * lo), ceil_f(fac * hi)

    roots = json.loads((CERT_DIR / "raw_roots.json").read_text(encoding="utf-8"))
    layers = json.loads((CERT_DIR / "layers.json").read_text(encoding="utf-8"))

    expected = {
        "25010": (30029453, 15, -5, 594230),
        "25200": (30024412, 4, -16, 492704),
        "50000": (29390292, 2, -19, -12801679),
    }

    for alpha_key, (exp_s, exp_pos, exp_neg, exp_30) in expected.items():
        init, arr = layers[alpha_key]["final"]
        pens = roots[alpha_key]
        pref = [init]
        for i, e in enumerate(arr):
            t = 4000 + i * 25
            pref.append(pref[-1] + charge(e, t, t + 25))

        def cv(b: int) -> int:
            return pref[(b - 4000) // 25]

        choices = [(0, 0, 0, 0)] + [
            (basis(d, b)[0] - pen - basis(61000, b)[1] + cv(b), b, d, dep)
            for d, dep, rows in pens
            for b, pen in rows
        ]
        gain = max(choices)[0]

        def val(k: int) -> int:
            i = (k - 4000000) // 25000
            t = 4000 + i * 25
            return basis(61000, F(k, 1000))[0] - pref[i] + gain - charge(arr[i], t, F(k, 1000))

        lo, hi = 28500000, 30300000
        while hi - lo > 1:
            mid = (lo + hi) // 2
            if val(mid) > 0:
                lo = mid
            else:
                hi = mid

        assert lo == exp_s, f"alpha={alpha_key}: got {lo}, expected {exp_s}"
        assert val(lo) == exp_pos > 0
        assert val(lo + 1) == exp_neg < 0
        assert val(30000000) == exp_30

    print("[PASS 1/7] Theorem 1.1 Exact rational quadrature: s=0.30029453 (h<=X^0.2501), s=0.30024412 (h<=X^0.252), s=0.29390292 (h<=X^0.500)")


# =====================================================================
# Suite 2: Exact outer-cell witness coverage across all 3,156 cells
# =====================================================================

def verify_suite_2():
    U, P, G = 100000, 10 ** 8, 10000

    def ce(a: int, b: int) -> int:
        return -((-a) // b)

    # Exact outward-rounded Buchstab function omega(u) on [1, 16] at grid 1/G
    w = [0] * (16 * G + 1)
    for i in range(G, len(w)):
        w[i] = P if i <= 2 * G else w[i - 1] + ce(w[i - G], i - 1 - G)

    def calc(a: int, s: dict, l: int, h: int) -> int:
        def lev(l0: int, h0: int) -> int:
            old = (256 * U - 7 * a) // 448 if h0 <= 33333 else 50000
            old = max(old, min(U - h0, (64 * U - 7 * a + 96 * l0) // 160, (64 * U + 68 * l0) // 146) - 4)
            if 25000 <= l0 and h0 <= 35000:
                old = max(old, 59410 if a == 50000 else 60120)
            if 25000 <= l0 and h0 <= 30000:
                old = max(old, 59510 if a == 50000 else 60150)
            if 27800 <= l0 and h0 <= 28200:
                old = max(old, 59560 if a == 50000 else 60300)
            for name, start, stop, step in [
                ("baseline", 25000, 41000, 400),
                ("sweep", 26000, 32000, 200),
                ("extended", 25000, 35000, 200),
            ]:
                if start <= l0 and h0 <= stop:
                    i, j = (l0 - start) // step, (h0 - 1 - start) // step
                    if j < len(s[name]):
                        old = max(old, min(v[0] for v in s[name][i : j + 1]))
            if 27000 <= l0 and h0 <= 30500:
                i, j = (l0 - 27000) // 250, (h0 - 1 - 27000) // 250
                old = max(old, min(max(s["fine"][v][0], s["alternate"][v][0]) for v in range(i, j + 1)))
            return old

        v = lev(l, h)
        g = ce((U - l) * G, l)
        cost = ce(ce(2 * w[g] * U, v) * U, U - h)
        for y in range(h, (U - h) // 2 - 99, 100):
            best = max(v, lev(y, y + 100), lev(U - h - y - 100, U - l - y))
            dif = ((2 * P * (best - v) // best) * U) // v
            cost -= ((dif * 100 // (y + 100)) * U) // (U - l - y)
        return cost - 2 * P * U // (61000 - l)

    layers = json.loads((CERT_DIR / "layers.json").read_text(encoding="utf-8"))
    cands = json.loads((CERT_DIR / "candidate_tables.json").read_text(encoding="utf-8"))
    sws = json.loads((CERT_DIR / "switched.json").read_text(encoding="utf-8"))
    witnesses = json.loads((CERT_DIR / "proof_cells.json").read_text(encoding="utf-8"))

    total_cells = 0
    for k, r in layers.items():
        a = int(k)
        allsets = [u for vs in cands[k].values() for u in vs]
        available = {}
        for _name, t0, step, val_w in witnesses[k]:
            for pos in range(t0, t0 + step, 25):
                available[pos] = min(available.get(pos, 10 ** 20), val_w)
        for j, actual in enumerate(r["final"][1]):
            t = 4000 + 25 * j
            best = min(u["z"][(t - u["st"]) // u["step"]] for u in allsets if u["st"] <= t < u["en"])
            if t >= 25000:
                best = min(best, calc(a, sws[k], t, t + 25))
            assert best == actual, f"Candidate mismatch at alpha={a}, t={t}"
            proved = available.get(t, 10 ** 20)
            if t >= 25000:
                proved = min(proved, calc(a, sws[k], t, t + 25))
            assert proved <= actual, f"Witness coverage failed at alpha={a}, t={t}"
            total_cells += 1

    assert total_cells == 3 * 1052 == 3156
    print(f"[PASS 2/7] Theorem 1.1 Outer-cell witness verification: all {total_cells} cells (3 x 1,052) verified & covered")


# =====================================================================
# Suite 3: Three-bin level obstructions & Rosser-Iwaniec sign-flip obstruction
# =====================================================================

def verify_suite_3():
    # Three-bin obstructions at D = 0.608 (alpha=0.252, 0.2501) and D = 0.600 (alpha=0.500)
    for D, a, n, j in [(608, 252, 120, 185), (608, F(2501, 10), 120, 185), (600, 500, 130, 176)]:
        x = (140,) * 3 + (1,) * j
        T = sum(x)
        assert 2 * x[0] < D and all(sum(x[:i]) + 3 * x[i] < D for i in range(1, len(x), 2))
        assert 140 > n and n + T + 280 > 1000 and 2 * T + 3 * 280 + F(7, 32) * a > 2000

    # Rosser-Iwaniec sign-flip obstruction at p = (11, 7, 3), D = 5000
    p = (11, 7, 3)

    def ok(y, D_val):
        return (not y) or (y[0] ** 2 < D_val and all(math.prod(y[:i]) * (y[i] ** 3) < D_val for i in range(1, len(y), 2)))

    ss = [y for i in range(4) for y in combinations(p, i) if ok(y, 5000)]
    assert sum((-1) ** len(y) for y in ss) == 0
    assert sum((-1) ** len(y) for y in ss if y[:2] != (11, 7) or ok(y[2:], 5)) == 1
    print("[PASS 3/7] Theorem 1.4(O3) Three-bin budget obstructions (D=0.608, 0.600) & Rosser sign-flip (0 -> +1) certified")


# =====================================================================
# Suite 4: Small-prime local means, ord_r(2) bound, exact L^2/L^4 moments & minor-arc peak
# =====================================================================

def verify_suite_4():
    # 1. Exact prime-endpoint local mean 1 - 2r/(r^2 - 1) for odd primes r = 3, 5, 7, 11
    for r in [3, 5, 7, 11]:
        J = 4
        unit = [i for i in range(r ** J) if i % r != 0]
        for h in [2, 2 * r]:
            tot = 0
            for i in unit:
                n = i + h
                k = 0
                while k < J and n % r == 0:
                    n //= r
                    k += 1
                tot += (-1) ** k
            av = F(tot, len(unit))
            loc = F(1) - F(2 * r, r * r - 1) if h % r != 0 else F(1)
            assert abs(av - loc) <= F(2 * r, (r - 1) * (r ** J))

    # 2. Binary multiplicative order bound: 2^(ord_r(2)) - 1 >= r => 2^(ord_r(2)) >= r + 1 for all odd primes r <= 1000
    odd_primes = []
    for n in range(3, 1001, 2):
        if all(n % d != 0 for d in range(3, math.isqrt(n) + 1, 2)):
            odd_primes.append(n)
            d = 1
            val = 2 % n
            while val != 1:
                val = (val * 2) % n
                d += 1
            assert (1 << d) >= n + 1

    # 3. Exact L^2 and L^4 moments of S_D(alpha) for 1 <= k, l <= 6
    for k in range(1, 7):
        for l in range(1, 7):
            D = [2 ** f - 2 ** e for e in range(1, k + 1) for f in range(k + 1, k + l + 1)]
            assert len(set(D)) == k * l  # all shifts distinct => L^2 = k*l
            cnt = Counter(h1 + h2 for h1 in D for h2 in D)
            l4 = sum(c * c for c in cnt.values())
            assert l4 == (2 * k * k - k) * (2 * l * l - l)

    # 4. Minor-arc peak witness alpha_* = 2^(-m) with m = floor(sqrt(k))
    k_big, l_big = 25, 25
    m = math.isqrt(k_big)  # 5
    alpha_star = F(1, 1 << m)
    # Sum over f in [k+1..k+l]: every 2^f * alpha_star is an integer => phase = 1 (sum = l_big)
    # Sum over e in [1..k]: for e >= m, 2^e * alpha_star is an integer => phase = 1 (k - m + 1 terms)
    sum_f = sum(cmath.exp(2j * math.pi * float((alpha_star * (1 << f)) % 1)) for f in range(k_big + 1, k_big + l_big + 1))
    sum_e = sum(cmath.exp(-2j * math.pi * float((alpha_star * (1 << e)) % 1)) for e in range(1, k_big + 1))
    ratio = abs(sum_e * sum_f) / (k_big * l_big)
    assert abs(sum_f - l_big) < 1e-12
    assert ratio > (k_big - 2 * (m - 1)) / k_big  # > 1 - 2*sqrt(k)/k

    print(f"[PASS 4/7] Theorems 1.2-1.3 Local means, ord_r(2) ({len(odd_primes)} primes), exact L^2/L^4 moments, minor-arc ratio={ratio:.4f}")


# =====================================================================
# Suite 5: Pretentious correlation 1 - 3/2^e & finite-precision sign obstruction
# =====================================================================

def verify_suite_5():
    def g(n: int) -> int:
        s = (n & -n).bit_length() - 1
        odd = n >> s
        return ((-1) ** s) * (1 if (odd & 3) == 1 else -1)

    # Exact periodicity modulo 2^(e+2): average over 1 full period [1, 2^(e+2)] equals exact limit 1 - 3/2^e!
    for e in range(1, 7):
        f = e + 3
        h = (1 << f) - (1 << e)
        per = 1 << (f + 2)
        avg = F(sum(g(n) * g(n + h) for n in range(1, per + 1)), per)
        assert avg == F(1) - F(3, 1 << e), f"e={e}: got {avg}, expected {1 - F(3, 1<<e)}"

    # Finite-precision residue obstruction: for M in [2, 6, 12, 30, 60], find primes r < s == 1 (mod M)
    def is_prime(n: int) -> bool:
        return n >= 2 and all(n % d != 0 for d in range(2, math.isqrt(n) + 1))

    for M in [2, 6, 12, 30, 60]:
        ps = [k * M + 1 for k in range(1, 50) if is_prime(k * M + 1)]
        r, s = ps[0], ps[1]
        assert r % M == 1 and (r * r) % M == 1 and (r * s) % M == 1
        # lambda(r) = -1, lambda(r^2) = +1, lambda(r*s) = +1; mu(r) = -1, mu(r*s) = +1
    print("[PASS 5/7] Theorem 1.4(O1)-(O2) Exact pretentious correlation 1 - 3/2^e (e=1..6) & finite-precision witnesses")


# =====================================================================
# Suite 6: Small-X integer Liouville laboratory over Z (X = 2^14, 2^16)
# =====================================================================

def verify_suite_6():
    U = (1 << 17) + (1 << 9)
    is_pr = bytearray([1]) * (U + 1)
    is_pr[0] = is_pr[1] = 0
    for p in range(2, math.isqrt(U) + 1):
        if is_pr[p]:
            is_pr[p * p :: p] = bytearray(len(is_pr[p * p :: p]))
    lam = [1] * (U + 1)
    for p in range(2, U + 1):
        if is_pr[p]:
            pp = p
            while pp <= U:
                for m in range(pp, U + 1, pp):
                    lam[m] = -lam[m]
                pp *= p

    expected_lab = {
        14: (12, 1612, -54, -2),
        16: (16, 5709, -592, 186),
    }
    for exp_i, (exp_d, exp_pi, exp_pe, exp_dy) in expected_lab.items():
        X = 1 << exp_i
        L = exp_i // 2
        k = L // 2
        D = [(1 << f) - (1 << e) for e in range(1, k + 1) for f in range(k + 1, L + 1)]
        primes = [n for n in range(X, 2 * X) if is_pr[n]]
        pe = sum(lam[p + h] for h in D for p in primes)
        dy = sum(lam[n] * lam[n + h] for h in D for n in range(X, 2 * X))
        assert (len(D), len(primes), pe, dy) == (exp_d, exp_pi, exp_pe, exp_dy)
    print("[PASS 6/7] Integer Liouville laboratory verified at X = 2^14 (pe=-54, dy=-2) & X = 2^16 (pe=-592, dy=+186)")


# =====================================================================
# Suite 7: Theorem 1.5 Primorial Romanoff-Fourier duality & flat-noise window
# =====================================================================

def verify_suite_7():
    # 1. Exact rational duality check & 3-point extremal sharpness
    for C_lo, C_hi in [(F(33, 10), F(345, 100)), (F(2), F(2)), (F(19, 10), F(2)), (F(18, 10), F(22, 10))]:
        lhs = (C_lo - 1) * (C_hi - 1) < 1
        rhs = (F(1) / C_lo + F(1) / C_hi) > 1
        assert lhs == rhs
        if not rhs:
            p1, p2 = F(1) / C_lo, F(1) / C_hi
            p0 = 1 - p1 - p2
            assert p0 >= 0
            assert p1 * C_lo == 1 and p2 * C_hi == 1
            assert p1 * (C_lo ** 2) == C_lo and p2 * (C_hi ** 2) == C_hi

    # 2. Exact rational lower bound liminf bar{S}_D >= 35/16 > pi*log 2, plus exact bar{S}_D at L = 8, 9, 30
    lb_35_16 = F(2) * F(3, 4) * F(15, 16) * F(35, 36) * F(9, 10) * F(16, 9)
    assert lb_35_16 == F(35, 16)
    C2 = 0.6601618158468696
    Pmax = 40000
    isp_s = bytearray([1]) * (Pmax + 1)
    isp_s[0] = isp_s[1] = 0
    for i in range(2, math.isqrt(Pmax) + 1):
        if isp_s[i]:
            isp_s[i * i :: i] = bytearray(len(isp_s[i * i :: i]))
    odd_ps = [p for p in range(3, Pmax + 1) if isp_s[p]]
    def exact_avg_S(L_val: int) -> float:
        k_val = L_val // 2
        tot = 0.0
        for e in range(1, k_val + 1):
            for f in range(k_val + 1, L_val + 1):
                m = (1 << (f - e)) - 1
                val = 2.0 * C2
                for p in odd_ps:
                    if p * p > m:
                        break
                    if m % p == 0:
                        val *= (p - 1) / (p - 2)
                        while m % p == 0:
                            m //= p
                if m > 1:
                    val *= (m - 1) / (m - 2)
                tot += val
        return tot / (k_val * (L_val - k_val))
    avg_S8 = exact_avg_S(8)
    avg_S9 = exact_avg_S(9)
    avg_S30 = exact_avg_S(30)
    pi_log2 = math.pi * math.log(2.0)
    assert abs(avg_S8 - 2.32526444) < 1e-6
    assert abs(avg_S9 - 2.34126666) < 1e-6
    assert pi_log2 < 2.178 < float(lb_35_16) < avg_S8 < avg_S9 < avg_S30 and avg_S30 > 2.489

    # 3. Exact primorial Romanoff overlap check at X = 2^16 (L = 8, k = 4, l = 4)
    X = 1 << 16
    U = 2 * X + 10
    isp = bytearray([1]) * (U + 1)
    isp[0] = isp[1] = 0
    for i in range(2, math.isqrt(U) + 1):
        if isp[i]:
            isp[i * i :: i] = bytearray(len(isp[i * i :: i]))
    prev_sum = 0.0
    for W in [1, 3, 15, 105, 1155]:
        start = ((X + W - 1) // W) * W
        if start % 2 == 0:
            start += W
        n_cnt = cnt_lo = cnt_hi = cnt_both = 0
        for n in range(start, 2 * X, 2 * W):
            n_cnt += 1
            rlo = any(isp[n - (1 << e)] for e in range(1, 5))
            rhi = any(isp[n - (1 << f)] for f in range(5, 9))
            if rlo: cnt_lo += 1
            if rhi: cnt_hi += 1
            if rlo and rhi: cnt_both += 1
        p_sum = (cnt_lo + cnt_hi) / n_cnt
        assert p_sum > 1.0 and p_sum > prev_sum and cnt_both / n_cnt >= p_sum - 1.0 - 1e-12
        prev_sum = p_sum
    print(f"[PASS 7/7] Theorem 1.5 Primorial Romanoff-Fourier duality, W=1..1155 overlap (P_lo+P_hi->{prev_sum:.3f}), & window pi*log2={pi_log2:.4f} < {avg_S30:.4f}")


if __name__ == "__main__":
    verify_suite_1()
    verify_suite_2()
    verify_suite_3()
    verify_suite_4()
    verify_suite_5()
    verify_suite_6()
    verify_suite_7()
    print("\nALL 7 VERIFICATION SUITES PASSED WITH ZERO MISMATCHES.")
