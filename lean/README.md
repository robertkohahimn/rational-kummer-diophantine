# Lean 4 Formalization (`RationalKummer.lean`)

`RationalKummer.lean` is a machine-checked Lean 4 / Mathlib formalization of the algebraic constants, split-height cancellation, elliptic-curve $`k = 2`$ reduction, elementary arithmetic lemmas, defect inequalities, and conditional finiteness theorems of *Rational Kummer Spectral Bounds*.

- **Zero `sorry`s**
- **Zero warnings / zero errors**
- **Zero custom axioms** (`#print axioms` prints only `[propext, Classical.choice, Quot.sound]` for all 22 audited theorems)
- Tested against **Lean `v4.33.1`** with Mathlib

---

## Formalization Scope

The analytic Master Rational Kummer Inequality (Theorem 2.1 / Proposition 3.1, derived from `[EMW26, Theorem 3.5]`) is passed explicitly as a `Prop` hypothesis structure `RationalKummerHypothesis` rather than declared as an axiom.

### Section 1 — Optimal Quadratic-Interval Constants & Exact Positivity Margins
- `YStar_div_RStar`: $`Y_* / R_* = 1 - \sqrt{5/8}`$
- `AStar_div_RStar`: $`A_* / R_* = \frac{5}{6} - \sqrt{\frac{5}{8}}`$
- `AStar_div_YStar`: $`A_* / Y_* = (5 - \sqrt{10}) / 9`$
- `AStar_sub_RStar_div_24_pos`: $`0 < A_* - R_* / 24`$
- `fc_margin_10_10_pos`, `fc_margin_9_11_pos`, `fc_margin_8_12_pos`: exact positivity of $`A_* - R_*(\rho_p + \rho_q)`$
- `fc_excl_7`, `fc_excl_9_10`: exact exclusion of $`p = 7`$ and $`(9, 10)`$
- `stab_slope_pos`: $`0 < 1 - s_* / 6`$ (Lemma 3.2 stability monotonicity slope)
- `k2_threshold_lt`: $`(2 + \sqrt{3})^{12} < 7{,}300{,}802`$

### Section 2 — Rational Kummer Field, Split Height, and $`Y^2 = X^3 + 1`$ Reduction
- `one_add_I_pow_twelve`, `sqrt_three_pow_twelve`, `one_add_I_mul_sqrt_three_pow_twelve`: the $`k = 2`$ Kummer classes $`-64, 729, -46656`$
- `split_height_cancellation`: $`\frac{1}{12}\log(A/D) + \frac{1}{12}\log D = \frac{1}{12}\log A`$
- `frame_diagonal_balance`, `rotation_invariance_zero`: Hermitian frame identities
- `euler_sixth_power_to_elliptic`: $`U^6 + V^6 = z^2 \implies (z/V^3)^2 = ((U/V)^2)^3 + 1`$
- `no_pos_sq_in_euler_torsion`: none of $`(-1, 0), (0, \pm 1), (2, \pm 3)`$ has $`X`$ equal to a positive rational square (using `irrational_sqrt_two`)

### Section 3 — Defect Bounds & Elementary Diophantine Lemmas
- `defect12_le_log_radGt3`: $`\Delta_{12}(A) \le \log\operatorname{rad}_{>3}(A)`$
- `defect12_le_of_isMFull`: $`\Delta_{12}(A) \le \rho_m \log A`$ for $`m`$-full integers
- `defect12_le_eleven_twelfths_log`: $`\Delta_{12}(n) \le \frac{11}{12}\log n`$ for all $`n \ge 1`$
- `defect12_mul_two_pow`: $`\Delta_{12}(n \cdot 2^k) = \Delta_{12}(n)`$
- `lebesgue_nagell_y_odd`, `lebesgue_nagell_y_ge_three`: $`x^2 - 2 = y^p`$ ($`p \ge 3`$ odd, $`y \ne -1`$) forces $`y \ge 3`$ odd
- `leyland_gcd_dvd_pow`, `leyland_u_pow_le_A`, `leyland_gap_lower`: $`\gcd(x^y, y^x) \mid \gcd(x, y)^y`$, $`u^y \le x^y / \gcd(x^y, y^x)`$, and $`d(\log x - 1) < (x+d)\log x - x\log(x+d)`$
- `small_solutions_check`: $`2^4 + 4^2 = 2^5`$, $`2^6 + 6^2 = 10^2`$, $`C_2 = 3^2`$, $`C_3 = 5^2`$, $`W_1 = 1^2`$

### Section 4 — Zero-`sorry` Conditional Finiteness Theorems
- `generalized_lebesgue_nagell_bounded` (Corollary 4.1(ii)): uniform boundedness of $`|y|^p`$ for coprime $`x^2 + D_0 = y^p`$, $`p \ge 8`$ (including the $`y < 0`$, $`p`$ odd branch)
- `pillai_cases_2_and_3_bounded` (Corollary 5.1): uniform boundedness of $`a x^n`$ and $`b y^m`$ for $`a x^n - b y^m = c`$ with $`x, y, m, n \ge 2`$ and $`\max(m, n) \ge 8`$ (including the $`b y^m \le c \implies a x^n \le 2c`$ branch)
- `fermat_catalan_exp2_uniform_bounded` (Corollary 6.1): uniform boundedness of $`z^2`$ for coprime $`p`$-full $`A`$ and $`q`$-full $`D`$ with $`A + D = z^2`$ and $`\rho_p + \rho_q < A_* / R_*`$
- `cullen_woodall_powerful_finite` (Corollary 8.1(i)): existence of $`N`$ such that neither $`n \cdot 2^n + 1`$ nor $`n \cdot 2^n - 1`$ is powerful for $`n \ge N`$

---

## Verification Instructions

From any Lean `v4.33.1` project with Mathlib built:

```bash
lake env lean /path/to/rational-kummer-diophantine/lean/RationalKummer.lean
```

The file compiles cleanly with exit code `0`, zero warnings, and prints the axiom audit for all 22 theorems at the end.
