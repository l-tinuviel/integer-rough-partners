# Unconditional Rough Partners Beyond $0.3000$ for Moving Even Shifts, Binary Multiplicative-Order Parity Balance, and Structural Obstructions over $\mathbb{Z}$

[![Verify Lean 4 & Python Certificates](https://github.com/l-tinuviel/integer-rough-partners/actions/workflows/verify.yml/badge.svg)](https://github.com/l-tinuviel/integer-rough-partners/actions/workflows/verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24860222.svg)](https://doi.org/10.5281/zenodo.24860222)

> **Transparency & AI-Assistance Disclosure:** This repository contains an AI-assisted mathematical research draft orchestrated by `l-tinuviel` (outside professional academic mathematics), with sieve optimization searches, bundled arithmetic certificates, automated hostile-referee auditing, LaTeX typesetting, Python verification, and Lean 4 formalization generated using large-language-model agents.
>
> **Scope of Machine Verification:** Every theorem in [`lean/IntegerRough/`](lean/IntegerRough/) (**32 theorems**, Lean 4.36.0, zero external dependencies) is **unconditionally machine-verified** by the Lean 4 kernel with **zero `sorry`**, **zero custom axioms**, and **zero `native_decide`** (verified by `AxiomCheck.lean` and GitHub Actions CI), and all 7 suites in [`verify_paper_E.py`](verify_paper_E.py) independently verify all $3 \times 1{,}052 = 3{,}156$ outer sieve cells, exact rational $\operatorname{atanh}$-enclosed quadrature margins, binary shift moments, local prime-endpoint means, pretentious correlations, small-$X$ Liouville sums, and primorial Romanoff–Fourier duality using only the Python 3 standard library. However, these scripts do **not** formalize the imported analytic prime-distribution theorems of Lichtman (2021, 2023), Fouvry–Grupp (1986), or Siegel–Walfisz, nor have the analytic arguments in [`main.pdf`](main.pdf) yet been line-by-line verified by a human specialist. Independent critique, review, and further formalization are warmly welcomed.

---

## Main Results in [`main.pdf`](main.pdf)

1. **Unconditional Rough Partners Beyond $0.3000$ for Moving Even Shifts (Theorem 1.1):**
   Uniformly for sufficiently large $X$ and every positive even shift $h \le X^\alpha$, the shifted prime $p + h$ ($p \in [1.1 X, 1.9 X]$) satisfies $P^-(p + h) > X^s$ for $\gg \mathfrak{S}(h)\,X/(\log X)^2$ primes, with exact rational $\operatorname{atanh}$-enclosed certificates (bundled in [`certificates/`](certificates/)):
   - **Narrow cross-band regime ($\alpha = 0.2501$):** **$s = 0.30029453 > 0.3000$** (margin $+15 \times 10^{-8}$ at $s$; $+594{,}230 \times 10^{-8}$ at $0.3000$).
   - **Quarter-power moving shifts ($\alpha = 0.252$):** **$s = 0.30024412 > 0.3000$** (margin $+4 \times 10^{-8}$ at $s$; $+492{,}704 \times 10^{-8}$ at $0.3000$).
   - **Full square-root cross-band regime ($\alpha = 0.500$):** **$s = 0.29390292$** (surpassing the classical Fouvry–Grupp $2/7 \approx 0.285714$ benchmark by $> 0.00818$).
2. **Unconditional Small-Prime Liouville Parity Balance on $D = \{2^f - 2^e\}$ (Theorem 1.2):**
   On the cross-band binary shift set $D = \{2^f - 2^e : 1 \le e \le k < f \le L\}$ ($|D| = k\ell \sim \frac{1}{16}(\log_2 X)^2$, $\min D \asymp X^{1/4}$), the $y$-smooth truncated Liouville function $\lambda_y(n) = (-1)^{\sum_{r \le y} v_r(n)}$ ($y = \sqrt{\log\log X}$) satisfies $\frac{1}{|D|}\sum_{h \in D} |\pi_X^{-1}\sum_{X \le p < 2X} \lambda_y(p + h)| = o(1)$, proved via Siegel–Walfisz, exact local mean $1 - \frac{2r}{r^2-1}$, and the binary multiplicative-order bound $\operatorname{ord}_r(2) \ge \log_2(r + 1)$.
3. **Exact Exponential-Sum Moments & Minor-Arc Peak of $S_D(\alpha)$ (Theorem 1.3):**
   Exact moments $\int_0^1 |S_D|^2 = k\ell$ and $\int_0^1 |S_D|^4 = (2k^2 - k)(2\ell^2 - \ell)$ for all $k, \ell \ge 1$, together with a dyadic minor-arc peak $\sup_{\alpha \in \mathfrak{m}}|S_D(\alpha)| \ge (1 - 2\lfloor\sqrt{k}\rfloor/k)\,k\ell$ witnessed at $\alpha_* = 2^{-\lfloor\sqrt{k}\rfloor}$.
4. **Four Structural Obstructions over $\mathbb{Z}$ (Theorem 1.4):**
   - **(O1)** Exact pretentious $2$-adic correlation $1 - 3\cdot 2^{-e} \to 1$ on $D$ for $g(n) = (-1)^{v_2(n)}\chi_4(\mathrm{odd}(n))$;
   - **(O2)** Fixed-precision residue sign-flip obstruction ruling out characteristic-2 Berlekamp transfers to $\mathbb{Z}$;
   - **(O3)** Exact three-bin sieve budget obstructions ($D = 0.608, 0.600$) and Rosser sign-flip witness at $n = 231, z = 12, D = 5000$;
   - **(O4)** Exact rough-factor covariance gap $\mathbb{E}[\lambda(p+h)] = \operatorname{Cov}(\lambda_y(p+h), (-1)^{\Omega_{>y}(p+h)}) + o(1)$.
5. **Primorial Romanoff Pigeonhole–Fourier Duality & Unsigned Flat-Noise Window (Theorem 1.5):**
   - Restricting to odd multiples of the Siegel–Walfisz primorial $W = \prod_{3 \le q \le z} q$ ($z = \frac{1}{2}\log\log X$) drives $\mu_{\mathrm{lo}}, \mu_{\mathrm{hi}} \to \infty$ and collapses the off-diagonal singular-series average to $1 + o(1)$, showing that first- and second-moment bounds alone force cross-band prime-pair overlap (equivalently via physical-space pigeonhole and mean-centered fluctuation orthogonality) if and only if **$\frac{1}{C_{\mathrm{lo}}} + \frac{1}{C_{\mathrm{hi}}} > 1 \iff (C_{\mathrm{lo}}-1)(C_{\mathrm{hi}}-1) < 1$** (illustrative twin-prime sieve benchmarks place Elliott–Halberstam at $1.0000$ and Wu/Lichtman at $\approx 0.593$; real primes at $X=2^{20}, W=15{,}015$ have empirical low-band second-moment ratio $1.2367$ and reach $32/35 = 91.43\%$ overlap).
   - Proves unconditionally **$\liminf_{X \to \infty}\bar{\mathfrak{S}}_D \ge \frac{35}{16} = 2.1875 > \pi\log 2 \approx 2.1776$** (with $\bar{\mathfrak{S}}_D = 2.4894$ at $L = 30$), identifying the heuristic unsigned flat-noise circle-method window strictly below the Hardy–Littlewood main term, while proving $\|S_D\|_{L^{2r}} \asymp |D|$ throughout the Vinogradov H\"older regime $r = \Omega(\log X)$.

---

## Standalone Zero-`sorry` Lean 4 Library (`lean/IntegerRough/`, 32 Theorems)

Zero external dependencies (builds in ~2 seconds on Lean `v4.36.0`):

| Module | Theorems | What is Machine-Verified |
|---|---:|---|
| [`RoughArithmetic.lean`](lean/IntegerRough/RoughArithmetic.lean) | 12 | Roughness milestone orderings ($1/4 < 2/7 < 3/10 < 0.30024412 < 0.30029453$), four-factor product lower bound & $P_3$ implication, exact $3 \times 1{,}052 = 3{,}156$ outer-cell count, $\operatorname{atanh}$ tail denominator identity $(v+1)^2-(v-1)^2 = 4v > 0$, exact three-bin obstructions ($D = 608, 600$, $\kappa = 7/32$), and exact Rosser sign-flip witness (`0 -> +1`) at $(11, 7, 3), D = 5000$ |
| [`BinaryShifts.lean`](lean/IntegerRough/BinaryShifts.lean) | 20 | Universal proofs of shift evenness, $\min D = 2^k$, shift distinctness, uniqueness of sums of two powers of $2$, **full cross-band $L^4$ additive-energy reduction** (`binary_crossband_l4_reduction`), quadruple count $2m^2-m$, binary order lower bound $r \mid (2^d-1) \implies r+1 \le 2^d$, prime-endpoint local mean identity & positivity, minor-arc triangle-inequality bound, pretentious correlation identity $1 - 3\cdot 2^{-e}$, finite-precision residue congruences, **exact pigeonhole–fluctuation duality equivalence**, parity knife-edge at $C=2$, at-most-$3$-point sharpness, variance decomposition, exact $35/16$ rational cancellation, and $\pi\log 2 < 35/16 = 2.1875$ |

---

## Quick Verification

```bash
# 1. Run all 7 exact Python verification suites + all 3,156 outer cells (~2s)
python3 verify_paper_E.py

# 2. Build all 32 zero-sorry Lean 4 theorems and audit axioms (~2s)
cd lean
lake build
lake env lean AxiomCheck.lean

# 3. (Optional, deep upstream replay — requires Node.js, takes several minutes)
node certificates/verify_switch.cjs
node certificates/verify_witnesses.cjs 4
```

## Repository Contents

- [`main.tex`](main.tex) / [`main.pdf`](main.pdf) — Complete `amsart` manuscript (all automated hostile-referee findings addressed)
- [`verify_paper_E.py`](verify_paper_E.py) — Standalone zero-dependency Python 3 verification suite (7 independent suites)
- [`certificates/`](certificates/) — Bundled Round 19 exact JSON arithmetic certificates (`layers.json`, `raw_roots.json`, `switched.json`, `proof_cells.json`, `candidate_tables.json`, `engines_exact.json`, `settings.json`, plus optional Node.js deep replayers)
- [`lean/`](lean/) — Standalone Lean 4.36.0 library (`IntegerRough`) + `AxiomCheck.lean`
- [`.github/workflows/verify.yml`](.github/workflows/verify.yml) — Automated CI running Python + Lean 4 + axiom/sorry audit
- [`.zenodo.json`](.zenodo.json) — Zenodo archive metadata
