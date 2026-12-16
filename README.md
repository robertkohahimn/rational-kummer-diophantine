# Rational Kummer Spectral Bounds

> **Dependency notice.** Every theorem and corollary in this repository is proved **conditionally assuming Theorem 3.5 (together with Lemmas 15.8–15.12)** of OpenAI's December 14, 2026 manuscript *The Erdős–Mollin–Walsh conjecture and gaps in powerful progressions* (`[EMW26]`, available at `https://github.com/openai/math`), which in turn depends on its companion preprints on absolute spectral height inequalities and arithmetic tensor geometry. Those preprints are currently unrefereed, and we do not claim an independent verification of `[EMW26, Theorem 3.5]`. **No result in this repository depends on any other unrefereed preprint**: every auxiliary theorem used in the proofs (Katz–Pratt 2026, Bennett–Chen 2012, Euler 1770, Baker 1969, Brindza 1984, Bugeaud 1997) is published.

This repository contains the arXiv-ready LaTeX preprint, certified 55-digit and exhaustive finite verification scripts, and zero-`sorry` Lean 4 / Mathlib formalization for:

**Rational Kummer Spectral Bounds: Lebesgue–Nagell, Generalized Pillai, Exponent-2 Fermat–Catalan, Leyland Perfect Powers, and Cullen–Woodall Numbers**
*Minh Khoa Pham* — Hexagon preprint: [`2612.02660v1`](https://hexagonmath.org/abs/2612.02660v1)

---

## Core Idea

Extending the pure degree-12 Kummer coordinate from integer shifts $`z^{12} = \varepsilon A`$ to coprime **rational** Kummer coordinates

```math
z^{12} = \varepsilon \frac{A}{D}, \qquad z^{12} - 1 = \varepsilon \frac{B}{D}
```

for coprime positive integers $`A > D \ge 1`$, $`\varepsilon \in \{+1, -1\}`$, and $`B = A - \varepsilon D \ge 1`$ yields two structural properties over $`F = \mathbb{Q}(\sqrt{3})`$:

1. **Exact split-height cancellation:** the finite-place contribution $`\frac{1}{12}\log D`$ from primes $`p \mid D`$ cancels $`-\frac{1}{12}\log D`$ from the archimedean places identically, preserving
   ```math
   h_{\mathrm{sp}} = \frac{1}{12}\log A + \frac{1}{2}\log\!\left(1 + \left(\frac{A}{D}\right)^{-1/6}\right).
   ```
2. **Symmetric $`12`$-defects via inversion:** setting $`z_0 = 1/z`$ at places $`v \mid p`$ ($`p \mid D`$) gives $`z_0^{12} = \varepsilon D/A \in \mathbb{Z}_p`$ and concentrates all inactive local defects outside $`\{2, 3\}`$ onto $`\Delta_{12}(A) + \Delta_{12}(D)`$, where
   ```math
   \Delta_{12}(N) := \sum_{\substack{p \mid N \\ p > 3}} \left(1 - \frac{v_p(N)}{12}\right)_+ \log p.
   ```

At the optimal quadratic interval $`b_* = 1 + \sqrt{5/8}`$, $`\Theta_* = -0.9752`$, Theorem 2.1 / Proposition 3.1 bounds $`A_*\log A`$ ($`A_* = Y_* - R_*/6 \approx 0.180309`$, $`A_*/R_* = \frac{5}{6} - \sqrt{\frac{5}{8}} \approx 0.042764`$) in terms of $`P_{>3}(B)`$ and $`\Delta_{12}(A) + \Delta_{12}(D)`$.

---

## Summary of Main Results (All Conditional on `[EMW26, Theorem 3.5]`)

| Result | Diophantine Equation / Family | Statement | Published Auxiliary Inputs |
|---|---|---|---|
| **Corollary 4.1(i)** | Lebesgue–Nagell $`x^2 - 2 = y^p`$ ($`p`$ odd prime) | Exact classification: only $`(x, y) = (\pm 1, -1)`$ (analytically $`y^p < 10^{57.31}`$ for $`p \ge 13`$, $`y^{11} < 10^{69.65}`$ for $`p = 11`$, plus exhaustive check of $`1{,}086{,}792`$ odd pairs) | Katz–Pratt (2026, Thm. 1.2) for $`3 \le p \le 13`$ |
| **Corollary 4.1(ii)** | Generalized Lebesgue–Nagell $`x^2 + D_0 = y^p`$ ($`p \ge 8`$, coprime) | Explicit uniform bound $`\lvert y\rvert^p \le \max\!\bigl(10^{20}\lvert D_0\rvert^2,\; \exp(6093 + 912\log\operatorname{rad}_{>3}(D_0))\bigr)`$ | None |
| **Corollary 5.1** | Generalized Pillai $`a x^n - b y^m = c`$ ($`x, y, m, n \ge 2`$, $`(m, n) \ne (2, 2)`$) | Effective finiteness in all cases; explicit closed-form bounds for $`n \ge 8`$ and $`m \ge 8`$ | Baker (1969), Brindza (1984), Bugeaud (1997) for the 35 fixed pairs $`2 \le m, n \le 7`$ |
| **Corollary 6.1** | Exponent-2 Fermat–Catalan $`A + D = z^2`$ (coprime $`p`$-full $`A`$, $`q`$-full $`D`$, incl. $`x^p + y^q = z^2`$ for coprime $`x, y \ge 1`$) | Uniform explicit bounds for $`\rho_p + \rho_q < \frac{5}{6} - \sqrt{\frac{5}{8}}`$: $`z^2 < 10^{69}`$ ($`p,q \ge 12`$), $`10^{309}`$ ($`p,q \ge 10`$), $`10^{392}`$ ($`p \ge 9, q \ge 11`$), $`10^{2646}`$ ($`p \ge 8, q \ge 12`$) | Euler (1770) / Cohen (2007, §6.4.9) on $`Y^2 = X^3 + 1`$ (eliminating $`k = 2`$ unconditionally) |
| **Corollary 7.1** | Leyland perfect powers $`x^y + y^x = z^r`$ ($`1 < x < y`$, $`r \ge 2`$) | Exact classification: only $`(2, 4) \mapsto 2^5`$ and $`(2, 6) \mapsto 10^2`$ (analytic exclusion outside box $`\mathcal{B}`$ + exhaustive check of $`80{,}901`$ pairs) | Euler (1770) and Bennett–Chen (2012, Thm. 1) on $`a^2 + b^6 = c^r`$ ($`r \ge 3`$) |
| **Corollary 8.1** | Cullen $`C_n = n \cdot 2^n + 1`$ and Woodall $`W_n = n \cdot 2^n - 1`$ | (i) Effective finiteness of powerful $`C_n, W_n`$ (none for $`n \ge 316`$ uniformly; per-$`n`$ excludes all $`n > 311`$ / $`n > 313`$); (ii) Exact classification of perfect powers ($`n, m \ge 1, r \ge 2`$): only $`C_2 = 3^2`$, $`C_3 = 5^2`$, $`W_1 = 1`$ | None |

---

## Repository Layout

```text
.
├── README.md
├── paper/
│   ├── main.tex                         # Complete arXiv-ready amsart preprint
│   ├── references.bib                   # Verified BibTeX references
│   └── anc/
│       ├── verify_paper2_bounds.py      # 55-digit verification of all constants, margins & cutoffs
│       ├── verify_lebesgue_nagell.py    # Exhaustive exact check of x^2 - 2 = y^p (11 <= p <= 127)
│       └── verify_leyland_cullen.py     # Exhaustive exact check of Leyland box B & Cullen/Woodall
└── lean/
    ├── RationalKummer.lean              # Zero-sorry, zero-custom-axiom Lean 4 formalization
    └── README.md                        # Lean 4 architecture & verification instructions
```

---

## Reproducing All Verifications

All three verification scripts use only the Python 3 standard library and complete in under 5 seconds total:

```bash
# 1. Verify all 55-digit constants, local accounting, stability margins, k=2 bounds & cutoffs (~0.05 s)
python3 paper/anc/verify_paper2_bounds.py

# 2. Verify x^2 - 2 = y^p for 1,086,792 odd (y, p) pairs across 11 <= p <= 127 (~0.5 s)
python3 paper/anc/verify_lebesgue_nagell.py

# 3. Verify all 80,901 Leyland pairs in B and Cullen/Woodall perfect powers for 1 <= n <= 400 (~4 s)
python3 paper/anc/verify_leyland_cullen.py
```

For the Lean 4 formalization (`lean/RationalKummer.lean`, verified with Lean `v4.33.1` + Mathlib, zero `sorry`s, zero warnings, only standard axioms `[propext, Classical.choice, Quot.sound]`), see [`lean/README.md`](lean/README.md).
