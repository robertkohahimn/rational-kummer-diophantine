import Mathlib

/-!
# Rational Kummer Spectral Bounds: Lean 4 Formalization

This module formalizes the algebraic constants, split-height cancellation, elliptic-curve
`k = 2` reduction, elementary Diophantine lemmas, defect inequalities, and conditional
finiteness theorems of:

  *Rational Kummer Spectral Bounds: Lebesgue–Nagell, Generalized Pillai,
   Exponent-2 Fermat–Catalan, Leyland Perfect Powers, and Cullen–Woodall Numbers*

Every theorem in this file is proved with **zero `sorry`s** and **zero custom axioms**
(`#print axioms` reports only `[propext, Classical.choice, Quot.sound]`). The analytic
Master Rational Kummer Inequality (Theorem 2.1 / Proposition 3.1, derived from OpenAI's
December 14, 2026 [EMW26, Theorem 3.5]) is passed explicitly via the hypothesis structure
`RationalKummerHypothesis`.

## Contents
1. Optimal quadratic-interval constants (`bStar`, `aStar`, `RStar`, `YStar`, `AStar`, `sStar`,
   `rho`) and exact proofs of `AStar / RStar = 5/6 - √(5/8)`, `AStar / YStar = (5 - √10)/9`,
   `0 < AStar - RStar / 24`, exponent-2 Fermat–Catalan margin positivity for `(10,10)`,
   `(9,11)`, `(8,12)`, exclusion of `p = 7` and `(9,10)`, `(2 + √3)^12 < 7300802`, and
   stability slope positivity `0 < 1 - sStar / 6`.
2. Rational Kummer field identities (`(1 + i)^12 = -64`, `(√3)^12 = 729`,
   `((1+i)√3)^12 = -46656`), split-height cancellation
   `(1/12) log(A/D) + (1/12) log D = (1/12) log A`, Hermitian frame diagonal balance and
   rotation-invariance vanishing, and Euler's reduction of `U^6 + V^6 = z^2` to `Y^2 = X^3 + 1`
   together with a proof that none of `(-1, 0), (0, ±1), (2, ±3)` has `X` a positive rational square.
3. Arithmetic primitives (`IsMFull`, `IsPowerful`, `radGt3`, `simplePrimeProdGt3`, `defect12`),
   exact defect bounds (`defect12 A ≤ log (radGt3 A)`, `defect12 A ≤ rho m * log A` for `m`-full
   `A`, `defect12 n ≤ (11/12) log n`, and `defect12 (n * 2^k) = defect12 n`), plus elementary
   lemmas for Lebesgue–Nagell (`2 ∤ y`, `y ≥ 3` for nontrivial solutions), Leyland
   (`gcd(x^y, y^x) ∣ gcd(x, y)^y`, `u^y ≤ x^y / gcd(x^y, y^x)`, and `d(log x - 1) < log(A/D)`),
   and verified small solutions.
4. Zero-sorry conditional derivations from `RationalKummerHypothesis`:
   - Generalized Lebesgue–Nagell (`x^2 + D_0 = y^p`, `p ≥ 8`, coprime),
   - Generalized Pillai Cases 2 & 3 (`a x^n - b y^m = c`, `max(m, n) ≥ 8`, including `b y^m ≤ c`),
   - Uniform exponent-2 Fermat–Catalan (`A + D = z^2` for coprime `p`-full `A` and `q`-full `D`),
   - Effective finiteness of powerful Cullen (`n * 2^n + 1`) and Woodall (`n * 2^n - 1`) numbers.
-/

noncomputable section
open scoped BigOperators
open Real Filter

namespace RationalKummer

/-! ## Section 1. Optimal Quadratic-Interval Constants and Exact Margins -/

def bStar : ℝ := 1 + Real.sqrt (5 / 8)
def aStar : ℝ := 3 / (8 * bStar)
def RStar : ℝ := 8 * bStar / 3 - 1 / bStar
def YStar : ℝ := 2 - 2 / bStar
def AStar : ℝ := YStar - RStar / 6
def sStar : ℝ := 2 / Real.sqrt 3

/-- Defect coefficient `ρ_m = max(0, 1 - m / 12) / m`. -/
def rho (m : ℕ) : ℝ := max (0 : ℝ) (1 - (m : ℝ) / 12) / (m : ℝ)

lemma sqrt_five_eighths_pos : 0 < Real.sqrt (5 / 8) :=
  Real.sqrt_pos.mpr (by norm_num)

lemma sqrt_five_eighths_lt_one : Real.sqrt (5 / 8) < 1 := by
  rw [Real.sqrt_lt' one_pos]
  norm_num

lemma bStar_gt_one : 1 < bStar := by
  unfold bStar
  linarith [sqrt_five_eighths_pos]

lemma bStar_pos : 0 < bStar := lt_trans zero_lt_one bStar_gt_one

lemma sq_sqrt_five_eighths : (Real.sqrt (5 / 8)) ^ 2 = 5 / 8 :=
  Real.sq_sqrt (by norm_num)

lemma RStar_eq : RStar = (8 * bStar ^ 2 - 3) / (3 * bStar) := by
  unfold RStar
  have hb : bStar ≠ 0 := bStar_pos.ne'
  field_simp

lemma YStar_eq : YStar = 2 * (bStar - 1) / bStar := by
  unfold YStar
  have hb : bStar ≠ 0 := bStar_pos.ne'
  field_simp

lemma YStar_pos : 0 < YStar := by
  rw [YStar_eq]
  have h1 : 0 < bStar - 1 := sub_pos.mpr bStar_gt_one
  positivity [bStar_pos]

lemma RStar_pos : 0 < RStar := by
  rw [RStar_eq]
  have h1 : 1 < bStar := bStar_gt_one
  have hnum : 0 < 8 * bStar ^ 2 - 3 := by nlinarith
  positivity [bStar_pos]

/-- Exact identity from [EMW26, §15.6]: `Y_* / R_* = 1 - √(5/8)`. -/
theorem YStar_div_RStar : YStar / RStar = 1 - Real.sqrt (5 / 8) := by
  rw [YStar_eq, RStar_eq]
  have hb : bStar ≠ 0 := bStar_pos.ne'
  have hsq : (Real.sqrt (5 / 8)) ^ 2 = 5 / 8 := sq_sqrt_five_eighths
  have hden : 8 * bStar ^ 2 - 3 ≠ 0 := by
    have h1 : 1 < bStar := bStar_gt_one
    nlinarith
  rw [div_div_div_eq]
  have hmul : 2 * (bStar - 1) * (3 * bStar) / (bStar * (8 * bStar ^ 2 - 3)) =
      6 * (bStar - 1) / (8 * bStar ^ 2 - 3) := by
    field_simp
    ring
  rw [hmul, div_eq_iff hden]
  unfold bStar
  nlinarith [hsq]

/-- Exact closed form `A_* / R_* = 5 / 6 - √(5/8)` (Corollary 6.1 threshold). -/
theorem AStar_div_RStar : AStar / RStar = 5 / 6 - Real.sqrt (5 / 8) := by
  unfold AStar
  have hR : RStar ≠ 0 := RStar_pos.ne'
  rw [sub_div, div_div_cancel_left' hR, YStar_div_RStar]
  ring

/-- Exact closed form `A_* / Y_* = (5 - √10) / 9`. -/
theorem AStar_div_YStar : AStar / YStar = (5 - Real.sqrt 10) / 9 := by
  have hY : YStar ≠ 0 := YStar_pos.ne'
  have hR : RStar ≠ 0 := RStar_pos.ne'
  have hYR : YStar / RStar = 1 - Real.sqrt (5 / 8) := YStar_div_RStar
  have h1 : 1 - Real.sqrt (5 / 8) ≠ 0 := ne_of_gt (sub_pos.mpr sqrt_five_eighths_lt_one)
  have hRY : RStar / YStar = 1 / (1 - Real.sqrt (5 / 8)) := by
    rw [← hYR, one_div_div]
  have hAY : AStar / YStar = 1 - (RStar / YStar) / 6 := by
    unfold AStar
    field_simp
  rw [hAY, hRY]
  have hsq58 : (Real.sqrt (5 / 8)) ^ 2 = 5 / 8 := sq_sqrt_five_eighths
  have hsqrt10 : Real.sqrt 10 = 4 * Real.sqrt (5 / 8) := by
    have h10 : (10 : ℝ) = 16 * (5 / 8) := by norm_num
    rw [h10, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 16)]
    have h16 : Real.sqrt 16 = 4 := by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h16]
  rw [hsqrt10]
  field_simp [h1]
  nlinarith [hsq58]

lemma AStar_pos : 0 < AStar := by
  have hR : 0 < RStar := RStar_pos
  have hAR : AStar = (5 / 6 - Real.sqrt (5 / 8)) * RStar := by
    rw [← AStar_div_RStar, div_mul_cancel₀ _ hR.ne']
  rw [hAR]
  apply mul_pos _ hR
  have hlt : Real.sqrt (5 / 8) < 5 / 6 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  linarith

/-- Exact positivity of the `8`-full net rate `A_* - R_* / 24 > 0`
(Corollaries 4.1(ii), 5.1, and 6.1). -/
theorem AStar_sub_RStar_div_24_pos : 0 < AStar - RStar / 24 := by
  have hR : 0 < RStar := RStar_pos
  have hAR : AStar = (5 / 6 - Real.sqrt (5 / 8)) * RStar := by
    rw [← AStar_div_RStar, div_mul_cancel₀ _ hR.ne']
  have hEq : AStar - RStar / 24 = (19 / 24 - Real.sqrt (5 / 8)) * RStar := by
    rw [hAR]; ring
  rw [hEq]
  apply mul_pos _ hR
  have hlt : Real.sqrt (5 / 8) < 19 / 24 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  linarith

/-- Explicit values of `rho m` for `m ∈ {7, 8, 9, 10, 11, 12}`. -/
lemma rho_7 : rho 7 = 5 / 84 := by unfold rho; norm_num
lemma rho_8 : rho 8 = 1 / 24 := by unfold rho; norm_num
lemma rho_9 : rho 9 = 1 / 36 := by unfold rho; norm_num
lemma rho_10 : rho 10 = 1 / 60 := by unfold rho; norm_num
lemma rho_11 : rho 11 = 1 / 132 := by unfold rho; norm_num
lemma rho_12 : rho 12 = 0 := by unfold rho; norm_num

lemma rho_nonneg (m : ℕ) : 0 ≤ rho m := by
  unfold rho
  positivity

/-- Positivity of the exponent-2 Fermat–Catalan margin for `(p, q) = (10, 10)`. -/
theorem fc_margin_10_10_pos : 0 < AStar - RStar * (rho 10 + rho 10) := by
  rw [rho_10]
  have hR : 0 < RStar := RStar_pos
  have hAR : AStar = (5 / 6 - Real.sqrt (5 / 8)) * RStar := by
    rw [← AStar_div_RStar, div_mul_cancel₀ _ hR.ne']
  have hEq : AStar - RStar * (1 / 60 + 1 / 60) = (4 / 5 - Real.sqrt (5 / 8)) * RStar := by
    rw [hAR]; ring
  rw [hEq]
  apply mul_pos _ hR
  have hlt : Real.sqrt (5 / 8) < 4 / 5 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linarith

/-- Positivity of the exponent-2 Fermat–Catalan margin for `(p, q) = (9, 11)`. -/
theorem fc_margin_9_11_pos : 0 < AStar - RStar * (rho 9 + rho 11) := by
  rw [rho_9, rho_11]
  have hR : 0 < RStar := RStar_pos
  have hAR : AStar = (5 / 6 - Real.sqrt (5 / 8)) * RStar := by
    rw [← AStar_div_RStar, div_mul_cancel₀ _ hR.ne']
  have hEq : AStar - RStar * (1 / 36 + 1 / 132) = (79 / 99 - Real.sqrt (5 / 8)) * RStar := by
    rw [hAR]; ring
  rw [hEq]
  apply mul_pos _ hR
  have hlt : Real.sqrt (5 / 8) < 79 / 99 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linarith

/-- Positivity of the exponent-2 Fermat–Catalan margin for `(p, q) = (8, 12)`. -/
theorem fc_margin_8_12_pos : 0 < AStar - RStar * (rho 8 + rho 12) := by
  rw [rho_8, rho_12, add_zero]
  simpa [div_eq_mul_inv] using AStar_sub_RStar_div_24_pos

/-- Exclusion of `p = 7`: `A_* / R_* < ρ_7`, so `ρ_p + ρ_q < A_* / R_*` forces `p, q ≥ 8`. -/
theorem fc_excl_7 : AStar / RStar < rho 7 := by
  rw [AStar_div_RStar, rho_7]
  have hgt : (65 / 84 : ℝ) < Real.sqrt (5 / 8) := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  linarith

/-- Exclusion of `(p, q) = (9, 10)`: `A_* / R_* < ρ_9 + ρ_10`. -/
theorem fc_excl_9_10 : AStar / RStar < rho 9 + rho 10 := by
  rw [AStar_div_RStar, rho_9, rho_10]
  have hgt : (71 / 90 : ℝ) < Real.sqrt (5 / 8) := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  linarith

/-- Lemma 3.2 stability monotonicity slope: `0 < 1 - s_* / 6`. -/
theorem stab_slope_pos : 0 < 1 - sStar / 6 := by
  unfold sStar
  have hsq : (1 : ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hpos : 0 < Real.sqrt 3 := lt_trans zero_lt_one hsq
  have hdiv : 2 / Real.sqrt 3 / 6 < 1 := by
    rw [div_lt_one (by norm_num : (0 : ℝ) < 6)]
    rw [div_lt_iff₀ hpos]
    linarith
  linarith

/-- Exact `k = 2` threshold for Theorem 2.1(b): `(2 + √3)^12 < 7300802`. -/
theorem k2_threshold_lt : (2 + Real.sqrt 3 : ℝ) ^ 12 < 7300802 := by
  have hsq3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hpos : 0 < (2 - Real.sqrt 3 : ℝ) := by
    have : Real.sqrt 3 < 2 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
  have hpow_pos : 0 < (2 - Real.sqrt 3 : ℝ) ^ 12 := pow_pos hpos 12
  have hsum : (2 + Real.sqrt 3 : ℝ) ^ 12 + (2 - Real.sqrt 3 : ℝ) ^ 12 = 7300802 := by
    have h2 : (2 + Real.sqrt 3 : ℝ) ^ 2 = 7 + 4 * Real.sqrt 3 := by nlinarith [hsq3]
    have h2' : (2 - Real.sqrt 3 : ℝ) ^ 2 = 7 - 4 * Real.sqrt 3 := by nlinarith [hsq3]
    have h4 : (2 + Real.sqrt 3 : ℝ) ^ 4 = 97 + 56 * Real.sqrt 3 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, h2]; nlinarith [hsq3]
    have h4' : (2 - Real.sqrt 3 : ℝ) ^ 4 = 97 - 56 * Real.sqrt 3 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, h2']; nlinarith [hsq3]
    have h6 : (2 + Real.sqrt 3 : ℝ) ^ 6 = 1351 + 780 * Real.sqrt 3 := by
      rw [show (6 : ℕ) = 4 + 2 by rfl, pow_add, h4, h2]; nlinarith [hsq3]
    have h6' : (2 - Real.sqrt 3 : ℝ) ^ 6 = 1351 - 780 * Real.sqrt 3 := by
      rw [show (6 : ℕ) = 4 + 2 by rfl, pow_add, h4', h2']; nlinarith [hsq3]
    rw [show (12 : ℕ) = 6 * 2 by rfl, pow_mul, pow_mul, h6, h6']
    nlinarith [hsq3]
  linarith

/-! ## Section 2. Rational Kummer Field, Split Height, and `Y^2 = X^3 + 1` Reduction -/

theorem one_add_I_pow_twelve : (1 + Complex.I) ^ 12 = -64 := by
  have h2 : (1 + Complex.I) ^ 2 = 2 * Complex.I := by
    ring_nf; simp [Complex.I_sq]
  rw [show (12 : ℕ) = 2 * 6 by rfl, pow_mul, h2, mul_pow]
  have hI6 : Complex.I ^ 6 = -1 := by
    rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, Complex.I_sq]; norm_num
  rw [hI6]; norm_num

theorem sqrt_three_pow_twelve : ((Real.sqrt 3 : ℝ) : ℂ) ^ 12 = 729 := by
  norm_cast
  rw [show (12 : ℕ) = 2 * 6 by rfl, pow_mul, Real.sq_sqrt (by norm_num)]
  norm_num

theorem one_add_I_mul_sqrt_three_pow_twelve :
    ((1 + Complex.I) * ((Real.sqrt 3 : ℝ) : ℂ)) ^ 12 = -46656 := by
  rw [mul_pow, one_add_I_pow_twelve, sqrt_three_pow_twelve]
  norm_num

/-- Exact split-height cancellation in Step 3 of Theorem 2.1:
`(1/12) log(A/D) + (1/12) log D = (1/12) log A` for `A, D > 0`. -/
theorem split_height_cancellation {A D : ℝ} (hA : 0 < A) (hD : 0 < D) :
    (1 / 12 : ℝ) * Real.log (A / D) + (1 / 12 : ℝ) * Real.log D = (1 / 12 : ℝ) * Real.log A := by
  rw [Real.log_div hA.ne' hD.ne']
  ring

theorem frame_diagonal_balance {M : ℝ} (hM : 0 < M) :
    M ^ 2 / (1 + M ^ 2) + (M⁻¹) ^ 2 / (1 + (M⁻¹) ^ 2) = 1 := by
  have hM0 : M ≠ 0 := hM.ne'
  have h1 : 1 + M ^ 2 ≠ 0 := by positivity
  have h2 : 1 + (M⁻¹) ^ 2 ≠ 0 := by positivity
  field_simp [hM0, h1, h2]
  ring

theorem rotation_invariance_zero {η ω : ℂ} (hη : η ≠ 1) (hrot : η * ω = ω) : ω = 0 := by
  have h : (η - 1) * ω = 0 := by linear_combination hrot
  rcases mul_eq_zero.mp h with h1 | h2
  · exact absurd (sub_eq_zero.mp h1) hη
  · exact h2

/-- Reduction of the `k = 2` sixth-power locus `U^6 + V^6 = z^2` to a rational point
`(X, Y) = ((U/V)^2, z/V^3)` on `Y^2 = X^3 + 1` with `X` a positive rational square. -/
theorem euler_sixth_power_to_elliptic {U V z : ℚ} (hV : V ≠ 0) (heq : U ^ 6 + V ^ 6 = z ^ 2) :
    (z / V ^ 3) ^ 2 = ((U / V) ^ 2) ^ 3 + 1 := by
  have hV6 : V ^ 6 ≠ 0 := pow_ne_zero 6 hV
  field_simp [hV, hV6]
  linear_combination -heq

/-- None of the rational points `(-1, 0), (0, ±1), (2, ±3)` on `Y^2 = X^3 + 1` has
`X`-coordinate equal to a positive rational square `q^2` (`q ≠ 0`). -/
theorem no_pos_sq_in_euler_torsion (q : ℚ) (hq : q ≠ 0) :
    q ^ 2 ≠ -1 ∧ q ^ 2 ≠ 0 ∧ q ^ 2 ≠ 2 := by
  refine ⟨?_, ?_, ?_⟩
  · have hpos : (0 : ℚ) < q ^ 2 := sq_pos_of_ne_zero hq
    linarith
  · exact pow_ne_zero 2 hq
  · intro h2
    have hreal : ((q : ℝ)) ^ 2 = 2 := by exact_mod_cast h2
    have hsq : Real.sqrt 2 = |(q : ℝ)| := by
      rw [← Real.sqrt_sq_eq_abs, hreal]
    have hrat : ∃ r : ℚ, (r : ℝ) = Real.sqrt 2 := ⟨|q|, by rw [hsq]; push_cast; rfl⟩
    exact irrational_sqrt_two hrat

/-! ## Section 3. Arithmetic Primitives, Defect Bounds, and Elementary Lemmas -/

def IsMFull (m n : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ n → p ^ m ∣ n

def IsPowerful (n : ℕ) : Prop :=
  IsMFull 2 n

theorem isMFull_pow (m x : ℕ) : IsMFull m (x ^ m) := by
  intro p hp hdvd
  exact pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow hdvd) m

theorem isPowerful_pow {r : ℕ} (hr : 2 ≤ r) (x : ℕ) : IsPowerful (x ^ r) := by
  intro p hp hdvd
  have hpx : p ∣ x := hp.dvd_of_dvd_pow hdvd
  exact dvd_trans (pow_dvd_pow_of_dvd hpx 2) (pow_dvd_pow x hr)

/-- The `> 3` radical `rad_{>3}(A) = ∏_{p ∣ A, p > 3} p`. -/
def radGt3 (A : ℕ) : ℕ :=
  ∏ p ∈ A.primeFactors.filter (· > 3), p

/-- The `> 3` simple-prime product `P_{>3}(B) = ∏_{p ∥ B, p > 3} p`. -/
def simplePrimeProdGt3 (B : ℕ) : ℕ :=
  ∏ p ∈ B.primeFactors.filter (fun p => p > 3 ∧ padicValNat p B = 1), p

/-- The `12`-defect `Δ_12(A) = ∑_{p ∣ A, p > 3} max(0, 1 - v_p(A)/12) * log p`. -/
def defect12 (A : ℕ) : ℝ :=
  ∑ p ∈ A.primeFactors.filter (· > 3),
    max (0 : ℝ) (1 - (padicValNat p A : ℝ) / 12) * Real.log (p : ℝ)

lemma radGt3_pos (A : ℕ) : 0 < radGt3 A := by
  unfold radGt3
  apply Finset.prod_pos
  intro p hp
  have hgt : 3 < p := (Finset.mem_filter.mp hp).2
  omega

lemma simplePrimeProdGt3_pos (B : ℕ) : 0 < simplePrimeProdGt3 B := by
  unfold simplePrimeProdGt3
  apply Finset.prod_pos
  intro p hp
  have hgt : 3 < p := (Finset.mem_filter.mp hp).2.1
  omega

lemma simplePrimeProdGt3_eq_one_of_isPowerful {B : ℕ} (hB : B ≠ 0) (hpow : IsPowerful B) :
    simplePrimeProdGt3 B = 1 := by
  unfold simplePrimeProdGt3
  apply Finset.prod_eq_one
  intro p hp
  have hmem : p ∈ B.primeFactors := (Finset.mem_filter.mp hp).1
  have hv1 : padicValNat p B = 1 := (Finset.mem_filter.mp hp).2.2
  have hpr : p.Prime := Nat.prime_of_mem_primeFactors hmem
  have hdvd : p ∣ B := Nat.dvd_of_mem_primeFactors hmem
  have hp2 : p ^ 2 ∣ B := hpow p hpr hdvd
  have hge2 : 2 ≤ padicValNat p B := by
    have : Fact p.Prime := ⟨hpr⟩
    exact (padicValNat_dvd_iff_le hB).mp hp2
  omega

lemma defect12_nonneg (A : ℕ) : 0 ≤ defect12 A := by
  unfold defect12
  apply Finset.sum_nonneg
  intro p hp
  have hgt : 3 < p := (Finset.mem_filter.mp hp).2
  have hlog : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
  exact mul_nonneg (le_max_left 0 _) hlog

lemma log_finset_prod_nat {S : Finset ℕ} (hpos : ∀ p ∈ S, (p : ℝ) ≠ 0) :
    Real.log ((∏ p ∈ S, p : ℕ) : ℝ) = ∑ p ∈ S, Real.log (p : ℝ) := by
  rw [Nat.cast_prod, Real.log_prod hpos]

theorem defect12_le_log_radGt3 (A : ℕ) :
    defect12 A ≤ Real.log (radGt3 A : ℝ) := by
  unfold defect12 radGt3
  have hpos : ∀ p ∈ A.primeFactors.filter (· > 3), (p : ℝ) ≠ 0 := by
    intro p hp
    have hgt : 3 < p := (Finset.mem_filter.mp hp).2
    exact Nat.cast_ne_zero.mpr (by omega)
  rw [log_finset_prod_nat hpos]
  apply Finset.sum_le_sum
  intro p hp
  have hgt : 3 < p := (Finset.mem_filter.mp hp).2
  have hlog : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
  have hcoeff : max (0 : ℝ) (1 - (padicValNat p A : ℝ) / 12) ≤ 1 := by
    apply max_le (by norm_num)
    have hnn : (0 : ℝ) ≤ (padicValNat p A : ℝ) / 12 := by positivity
    linarith
  calc max (0 : ℝ) (1 - (padicValNat p A : ℝ) / 12) * Real.log (p : ℝ)
      ≤ 1 * Real.log (p : ℝ) := mul_le_mul_of_nonneg_right hcoeff hlog
    _ = Real.log (p : ℝ) := one_mul _

lemma sum_padicValNat_mul_log_le {A : ℕ} (hA : 1 ≤ A) (S : Finset ℕ)
    (hS : S ⊆ A.primeFactors) :
    ∑ p ∈ S, (padicValNat p A : ℝ) * Real.log (p : ℝ) ≤ Real.log (A : ℝ) := by
  have hA0 : A ≠ 0 := by omega
  have hdvd : (∏ p ∈ S, p ^ padicValNat p A) ∣ A := by
    have hprod_eq : ∏ p ∈ A.primeFactors, p ^ padicValNat p A = A := by
      calc ∏ p ∈ A.primeFactors, p ^ padicValNat p A
          = ∏ p ∈ A.primeFactors, p ^ A.factorization p := by
              apply Finset.prod_congr rfl
              intro p hp
              rw [← Nat.factorization_def A (Nat.prime_of_mem_primeFactors hp)]
        _ = A.factorization.prod (fun p k => p ^ k) := by
              simp [Finsupp.prod, Nat.support_factorization]
        _ = A := Nat.prod_factorization_pow_eq_self hA0
    have hsub : (∏ p ∈ S, p ^ padicValNat p A) ∣ ∏ p ∈ A.primeFactors, p ^ padicValNat p A :=
      Finset.prod_dvd_prod_of_subset S A.primeFactors (fun p => p ^ padicValNat p A) hS
    rwa [hprod_eq] at hsub
  have hprod_pos : 0 < ∏ p ∈ S, p ^ padicValNat p A := by
    apply Finset.prod_pos
    intro p hp
    exact pow_pos (Nat.prime_of_mem_primeFactors (hS hp)).pos _
  have hle : (∏ p ∈ S, p ^ padicValNat p A : ℕ) ≤ A := Nat.le_of_dvd (by omega) hdvd
  have hlog_le : Real.log ((∏ p ∈ S, p ^ padicValNat p A : ℕ) : ℝ) ≤ Real.log (A : ℝ) :=
    Real.log_le_log (Nat.cast_pos.mpr hprod_pos) (Nat.cast_le.mpr hle)
  have hcast : Real.log ((∏ p ∈ S, p ^ padicValNat p A : ℕ) : ℝ) =
      ∑ p ∈ S, (padicValNat p A : ℝ) * Real.log (p : ℝ) := by
    rw [Nat.cast_prod, Real.log_prod]
    · apply Finset.sum_congr rfl
      intro p _
      rw [Nat.cast_pow, Real.log_pow]
    · intro p hp
      exact Nat.cast_ne_zero.mpr (pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero)
  linarith

/-- Uniform `m`-full defect bound: `Δ_12(A) ≤ ρ_m * log A`. -/
theorem defect12_le_of_isMFull {m A : ℕ} (hm : 1 ≤ m) (hA : 1 ≤ A) (hfull : IsMFull m A) :
    defect12 A ≤ rho m * Real.log (A : ℝ) := by
  unfold defect12 rho
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsum : ∑ p ∈ A.primeFactors.filter (· > 3),
      max (0 : ℝ) (1 - (padicValNat p A : ℝ) / 12) * Real.log (p : ℝ) ≤
      ∑ p ∈ A.primeFactors.filter (· > 3),
        (max (0 : ℝ) (1 - (m : ℝ) / 12) / (m : ℝ)) *
          ((padicValNat p A : ℝ) * Real.log (p : ℝ)) := by
    apply Finset.sum_le_sum
    intro p hp
    have hmem : p ∈ A.primeFactors := (Finset.mem_filter.mp hp).1
    have hgt : 3 < p := (Finset.mem_filter.mp hp).2
    have hpr : p.Prime := Nat.prime_of_mem_primeFactors hmem
    have hdvd : p ∣ A := Nat.dvd_of_mem_primeFactors hmem
    have hpm : p ^ m ∣ A := hfull p hpr hdvd
    have hval_ge : m ≤ padicValNat p A := by
      have : Fact p.Prime := ⟨hpr⟩
      exact (padicValNat_dvd_iff_le (by omega : A ≠ 0)).mp hpm
    have hval_real : (m : ℝ) ≤ (padicValNat p A : ℝ) := Nat.cast_le.mpr hval_ge
    have hlog_nn : 0 ≤ Real.log (p : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
    have hcoeff1 : max (0 : ℝ) (1 - (padicValNat p A : ℝ) / 12) ≤
        max (0 : ℝ) (1 - (m : ℝ) / 12) :=
      max_le_max_left 0 (by linarith)
    have hcoeff2 : max (0 : ℝ) (1 - (m : ℝ) / 12) ≤
        (max (0 : ℝ) (1 - (m : ℝ) / 12) / (m : ℝ)) * (padicValNat p A : ℝ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hm_pos]
      exact mul_le_mul_of_nonneg_left hval_real (le_max_left 0 _)
    calc max (0 : ℝ) (1 - (padicValNat p A : ℝ) / 12) * Real.log (p : ℝ)
        ≤ ((max (0 : ℝ) (1 - (m : ℝ) / 12) / (m : ℝ)) * (padicValNat p A : ℝ)) * Real.log (p : ℝ) :=
          mul_le_mul_of_nonneg_right (le_trans hcoeff1 hcoeff2) hlog_nn
      _ = (max (0 : ℝ) (1 - (m : ℝ) / 12) / (m : ℝ)) * ((padicValNat p A : ℝ) * Real.log (p : ℝ)) := by
          ring
  calc ∑ p ∈ A.primeFactors.filter (· > 3),
        max (0 : ℝ) (1 - (padicValNat p A : ℝ) / 12) * Real.log (p : ℝ)
      ≤ ∑ p ∈ A.primeFactors.filter (· > 3),
          (max (0 : ℝ) (1 - (m : ℝ) / 12) / (m : ℝ)) *
            ((padicValNat p A : ℝ) * Real.log (p : ℝ)) := hsum
    _ = (max (0 : ℝ) (1 - (m : ℝ) / 12) / (m : ℝ)) *
          ∑ p ∈ A.primeFactors.filter (· > 3), (padicValNat p A : ℝ) * Real.log (p : ℝ) := by
        rw [← Finset.mul_sum]
    _ ≤ (max (0 : ℝ) (1 - (m : ℝ) / 12) / (m : ℝ)) * Real.log (A : ℝ) := by
        apply mul_le_mul_of_nonneg_left
        · exact sum_padicValNat_mul_log_le hA _ (Finset.filter_subset _ _)
        · positivity

/-- Sharp universal bound used in Corollary 8.1: `Δ_12(n) ≤ (11/12) log n` for all `n ≥ 1`. -/
theorem defect12_le_eleven_twelfths_log {n : ℕ} (hn : 1 ≤ n) :
    defect12 n ≤ (11 / 12 : ℝ) * Real.log (n : ℝ) := by
  have h1full : IsMFull 1 n := by
    intro p _ hdvd; simpa using hdvd
  have h := defect12_le_of_isMFull (le_refl 1) hn h1full
  have hrho1 : rho 1 = 11 / 12 := by unfold rho; norm_num
  rwa [hrho1] at h

/-- Powers of `2` do not change the `12`-defect: `Δ_12(n * 2^k) = Δ_12(n)`. -/
theorem defect12_mul_two_pow {n k : ℕ} (hn : n ≠ 0) :
    defect12 (n * 2 ^ k) = defect12 n := by
  unfold defect12
  have hset : (n * 2 ^ k).primeFactors.filter (· > 3) = n.primeFactors.filter (· > 3) := by
    ext p
    simp only [Finset.mem_filter, Nat.mem_primeFactors, ne_eq, mul_eq_zero, pow_eq_zero_iff',
      OfNat.ofNat_ne_zero, false_and, or_false]
    constructor
    · rintro ⟨⟨hp, hdvd, _⟩, hgt⟩
      have hcop : Nat.Coprime p (2 ^ k) :=
        (hp.coprime_iff_not_dvd.mpr (by intro h; have := Nat.le_of_dvd (by norm_num) h; omega)).pow_right k
      exact ⟨⟨hp, hcop.dvd_of_dvd_mul_right hdvd, hn⟩, hgt⟩
    · rintro ⟨⟨hp, hdvd, _⟩, hgt⟩
      exact ⟨⟨hp, dvd_mul_of_dvd_left hdvd _, hn⟩, hgt⟩
  rw [hset]
  apply Finset.sum_congr rfl
  intro p hp
  have hgt : 3 < p := (Finset.mem_filter.mp hp).2
  have hpr : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  have : Fact p.Prime := ⟨hpr⟩
  have hv2 : padicValNat p (2 ^ k) = 0 := by
    have hndvd : ¬ p ∣ 2 ^ k := by
      intro h
      have h2 := hpr.dvd_of_dvd_pow h
      have := Nat.le_of_dvd (by norm_num) h2
      omega
    exact padicValNat.eq_zero_of_not_dvd hndvd
  rw [padicValNat.mul hn (pow_ne_zero k (by norm_num)), hv2, add_zero]

/-! ### Elementary Lemmas for Lebesgue–Nagell, Leyland, and Cullen–Woodall -/

/-- Lebesgue–Nagell parity lemma: if `x^2 - 2 = y^p` (`p ≥ 2`), then `y` is odd. -/
theorem lebesgue_nagell_y_odd {x y : ℤ} {p : ℕ} (hp : 2 ≤ p) (heq : x ^ 2 - 2 = y ^ p) :
    ¬ (2 : ℤ) ∣ y := by
  intro ⟨k, hk⟩
  have h4 : (4 : ℤ) ∣ y ^ p := by
    rw [hk, mul_pow]
    have h2 : (2 : ℤ) ^ 2 ∣ (2 : ℤ) ^ p := pow_dvd_pow 2 hp
    exact dvd_mul_of_dvd_left (by simpa using h2) (k ^ p)
  have hmod : (x ^ 2 - 2) % 4 = 0 := by
    rw [heq]; exact Int.emod_eq_zero_of_dvd h4
  have hx : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
  have hsq : (x ^ 2 - 2) % 4 = ((x % 4) ^ 2 - 2) % 4 := by
    have h1 : x = 4 * (x / 4) + x % 4 := by omega
    have : x ^ 2 - 2 = 4 * (4 * (x / 4) ^ 2 + 2 * (x / 4) * (x % 4)) + ((x % 4) ^ 2 - 2) := by
      calc x ^ 2 - 2 = (4 * (x / 4) + x % 4) ^ 2 - 2 := by rw [← h1]
        _ = _ := by ring
    rw [this, Int.mul_add_emod_self_left]
  rw [hsq] at hmod
  rcases hx with h | h | h | h <;> rw [h] at hmod <;> norm_num at hmod

/-- Lebesgue–Nagell sign lemma: for odd `p ≥ 3`, every solution to `x^2 - 2 = y^p`
with `y ≠ -1` satisfies `y ≥ 3`. -/
theorem lebesgue_nagell_y_ge_three {x y : ℤ} {p : ℕ} (hp : 3 ≤ p) (hodd : Odd p)
    (heq : x ^ 2 - 2 = y ^ p) (hne : y ≠ -1) : 3 ≤ y := by
  have hy_odd : ¬ (2 : ℤ) ∣ y := lebesgue_nagell_y_odd (by omega) heq
  by_contra hlt
  push Not at hlt
  have hcases : y ≤ -3 ∨ y = 1 := by omega
  rcases hcases with hneg | rfl
  · have hpow : y ^ p ≤ (-3 : ℤ) ^ p := by
      rcases hodd with ⟨k, rfl⟩
      have hle : (3 : ℤ) ≤ -y := by omega
      have hpos : (3 : ℤ) ^ (2 * k + 1) ≤ (-y) ^ (2 * k + 1) :=
        pow_le_pow_left₀ (by norm_num) hle _
      have hneg1 : (-y) ^ (2 * k + 1) = -(y ^ (2 * k + 1)) := by
        rw [Odd.neg_pow ⟨k, rfl⟩]
      have hneg2 : (-3 : ℤ) ^ (2 * k + 1) = -((3 : ℤ) ^ (2 * k + 1)) := by
        rw [Odd.neg_pow ⟨k, rfl⟩]
      linarith
    have h3p : (27 : ℤ) ≤ (3 : ℤ) ^ p := by
      have := pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 3) hp
      linarith [show (3 : ℤ) ^ 3 = 27 by norm_num]
    have hneg3p : (-3 : ℤ) ^ p = -((3 : ℤ) ^ p) := hodd.neg_pow 3
    have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
    linarith
  · rw [one_pow] at heq
    have hx2 : x ^ 2 = 3 := by linarith
    have hle : |x| ≤ 2 := by nlinarith [sq_abs x]
    have hbox : -2 ≤ x ∧ x ≤ 2 := abs_le.mp hle
    have hxlo : -2 ≤ x := hbox.1
    have hxhi : x ≤ 2 := hbox.2
    interval_cases x <;> norm_num at hx2

/-- Leyland elementary estimate (1): `gcd(x^y, y^x) ∣ gcd(x, y)^y` for `1 ≤ x ≤ y`. -/
theorem leyland_gcd_dvd_pow {x y : ℕ} (hx : 1 ≤ x) (hxy : x ≤ y) :
    Nat.gcd (x ^ y) (y ^ x) ∣ (Nat.gcd x y) ^ y := by
  have hx0 : x ≠ 0 := by omega
  have hy0 : y ≠ 0 := by omega
  have hgcd0 : Nat.gcd (x ^ y) (y ^ x) ≠ 0 := Nat.gcd_ne_zero_left (pow_ne_zero y hx0)
  have hd0 : (Nat.gcd x y) ^ y ≠ 0 := pow_ne_zero y (Nat.gcd_ne_zero_left hx0)
  rw [← Nat.factorization_le_iff_dvd hgcd0 hd0]
  intro p
  by_cases hp : p.Prime
  · rw [Nat.factorization_gcd (pow_ne_zero y hx0) (pow_ne_zero x hy0),
      Finsupp.inf_apply, Nat.factorization_pow, Nat.factorization_pow,
      Nat.factorization_pow, Nat.factorization_gcd hx0 hy0,
      Finsupp.smul_apply, Finsupp.smul_apply, Finsupp.smul_apply,
      Finsupp.inf_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    show min (y * x.factorization p) (x * y.factorization p) ≤
      y * min (x.factorization p) (y.factorization p)
    by_cases hle : x.factorization p ≤ y.factorization p
    · rw [min_eq_left hle]
      exact min_le_left _ _
    · push Not at hle
      rw [min_eq_right (le_of_lt hle)]
      exact le_trans (min_le_right _ _) (Nat.mul_le_mul_right _ hxy)
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/-- Leyland elementary estimate (1'): `u^y ≤ x^y / gcd(x^y, y^x)` where `x = d * u`, `d = gcd(x, y)`. -/
theorem leyland_u_pow_le_A {x y u : ℕ} (hx : 1 ≤ x) (hxy : x ≤ y)
    (hu : x = Nat.gcd x y * u) :
    u ^ y ≤ x ^ y / Nat.gcd (x ^ y) (y ^ x) := by
  set d := Nat.gcd x y
  set g := Nat.gcd (x ^ y) (y ^ x)
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ (pow_pos (by omega) y)
  have hg_dvd_dy : g ∣ d ^ y := leyland_gcd_dvd_pow hx hxy
  have hg_le_dy : g ≤ d ^ y := Nat.le_of_dvd (pow_pos (Nat.gcd_pos_of_pos_left _ (by omega)) y) hg_dvd_dy
  rw [Nat.le_div_iff_mul_le hg_pos, hu, mul_pow]
  calc u ^ y * g ≤ u ^ y * d ^ y := Nat.mul_le_mul_left _ hg_le_dy
    _ = d ^ y * u ^ y := Nat.mul_comm _ _

/-- Leyland elementary estimate (2): `d * (log x - 1) < (x + d) * log x - x * log (x + d)`
for all real `x > 0`, `d > 0`. -/
theorem leyland_gap_lower {x d : ℝ} (hx : 0 < x) (hd : 0 < d) :
    d * (Real.log x - 1) < (x + d) * Real.log x - x * Real.log (x + d) := by
  have h1 : 1 + d / x ≠ 1 := by
    have : 0 < d / x := div_pos hd hx
    linarith
  have hpos : 0 < 1 + d / x := by positivity
  have hlog : Real.log (1 + d / x) < d / x := by
    have := Real.log_lt_sub_one_of_pos hpos h1
    linarith
  have hmul : x * Real.log (1 + d / x) < d := by
    have := mul_lt_mul_of_pos_left hlog hx
    rwa [mul_div_cancel₀ d hx.ne'] at this
  have hlog_sum : Real.log (x + d) = Real.log x + Real.log (1 + d / x) := by
    have heq : x + d = x * (1 + d / x) := by field_simp [hx.ne']
    rw [heq, Real.log_mul hx.ne' hpos.ne']
  rw [hlog_sum]
  linarith

/-- Verified small perfect-power Leyland, Cullen, and Woodall solutions. -/
theorem small_solutions_check :
    2 ^ 4 + 4 ^ 2 = 2 ^ 5 ∧
    2 ^ 6 + 6 ^ 2 = 10 ^ 2 ∧
    2 * 2 ^ 2 + 1 = 3 ^ 2 ∧
    3 * 2 ^ 3 + 1 = 5 ^ 2 ∧
    1 * 2 ^ 1 - 1 = 1 ^ 2 := by
  norm_num

/-! ## Section 4. Formal Interface for Proposition 3.1 and Downstream Finiteness Proofs -/

/-- Explicit formal interface combining Proposition 3.1 (derived from [EMW26, Theorem 3.5]
at `b = b_*`) with the trivial stability-failure dichotomy: when Stability Hypothesis (a)
of Theorem 2.1 fails, `log B - log P_{>3}(B) - log 24 ≤ S_act ≤ T_rat(log A)` already gives
`(1 - s_*/6) log A ≤ log P_{>3}(B) + O(1)`, which implies the bound below with a larger
constant because `Y_* * (1 - s_*/6) ≈ 0.7131 > A_* ≈ 0.1803`.
It isolates two clean regimes matching our paper:
1. `bound_no_k2`: coprime `A > D ≥ 1`, `B = A + D`, `A ≥ 10^20`, when `A/D` is not a 6th power
   (so `k > 2` unconditionally, eliminating the off-diagonal term without any `A/D` lower bound).
2. `bound_large_ratio`: coprime `A > D ≥ 1`, `B = A - D` or `B = A + D`, when `A ≥ 10^20 * D^2`
   (absorbing the `k = 2` off-diagonal term into `-R_* log 12` and controlling `log(B/A)`). -/
structure RationalKummerHypothesis : Prop where
  /-- Uniform bound for `B = A + D` when `A/D` is not a sixth power (`k > 2`). -/
  bound_no_k2 : ∃ C : ℝ, ∀ (A D B : ℕ),
    10 ^ 20 ≤ A → 1 ≤ D → D < A → Nat.Coprime A D → B = A + D →
    (¬ ∃ U V : ℕ, A = U ^ 6 ∧ D = V ^ 6) →
    AStar * Real.log (A : ℝ) ≤
      C + YStar * Real.log (simplePrimeProdGt3 B : ℝ) +
        RStar * (defect12 A + defect12 D)
  /-- Uniform bound for `B = A ± D` when `A ≥ 10^20 * D^2` (absorbing `k = 2`). -/
  bound_large_ratio : ∃ C : ℝ, ∀ (A D B : ℕ),
    10 ^ 20 * D ^ 2 ≤ A → 1 ≤ D → Nat.Coprime A D → (B + D = A ∨ B = A + D) →
    AStar * Real.log (A : ℝ) ≤
      C + YStar * Real.log (simplePrimeProdGt3 B : ℝ) +
        RStar * (defect12 A + defect12 D)

/-- Helper: bounding `log (A : ℝ) ≤ K` implies `A ≤ Nat.ceil (Real.exp K)`. -/
lemma nat_le_ceil_exp_of_log_le {A : ℕ} {K : ℝ} (hA : 1 ≤ A)
    (hlog : Real.log (A : ℝ) ≤ K) : A ≤ Nat.ceil (Real.exp K) := by
  have h1 : (A : ℝ) ≤ Real.exp K := by
    rw [← Real.exp_log (Nat.cast_pos.mpr (by omega : 0 < A))]
    exact Real.exp_le_exp.mpr hlog
  exact_mod_cast le_trans h1 (Nat.le_ceil (Real.exp K))

/-- Helper for Pillai: if `p > 3` and `p ∥ (b * y^m / g)` with `m ≥ 2` and `g ∣ b * y^m`,
then `p ∣ b * g`, hence `simplePrimeProdGt3 (b * y^m / g) ≤ b * c`. -/
lemma simplePrimeProdGt3_div_le {b y m g c : ℕ} (hb : 1 ≤ b) (hc : 1 ≤ c) (hm : 2 ≤ m)
    (hg_pos : 1 ≤ g) (hg_dvd_c : g ∣ c) (hg_dvd_num : g ∣ b * y ^ m) (hy : 1 ≤ y) :
    simplePrimeProdGt3 (b * y ^ m / g) ≤ b * c := by
  set B := b * y ^ m / g
  have hB_pos : 1 ≤ B := by
    have hnum_pos : 0 < b * y ^ m := Nat.mul_pos (by omega) (pow_pos (by omega) m)
    exact Nat.div_pos (Nat.le_of_dvd hnum_pos hg_dvd_num) (by omega)
  have hB0 : B ≠ 0 := by omega
  have hbc_pos : 0 < b * c := Nat.mul_pos (by omega) (by omega)
  have hbg_dvd_bc : b * g ∣ b * c := Nat.mul_dvd_mul_left b hg_dvd_c
  -- Every prime p ∈ simplePrimeProdGt3 B divides b * g (hence divides b * c)
  have hdvd_bc : simplePrimeProdGt3 B ∣ b * c := by
    unfold simplePrimeProdGt3
    apply Finset.prod_primes_dvd
    · intro p hp
      exact (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).prime
    · intro p hp
      have hmem := (Finset.mem_filter.mp hp).1
      have hv1 := (Finset.mem_filter.mp hp).2.2
      have hpr : p.Prime := Nat.prime_of_mem_primeFactors hmem
      have : Fact p.Prime := ⟨hpr⟩
      have hnum : B * g = b * y ^ m := Nat.div_mul_cancel hg_dvd_num
      have hval_eq : padicValNat p B + padicValNat p g =
          padicValNat p b + m * padicValNat p y := by
        calc padicValNat p B + padicValNat p g
            = padicValNat p (B * g) := (padicValNat.mul hB0 (by omega)).symm
          _ = padicValNat p (b * y ^ m) := by rw [hnum]
          _ = padicValNat p b + padicValNat p (y ^ m) :=
              padicValNat.mul (by omega) (pow_ne_zero m (by omega))
          _ = padicValNat p b + m * padicValNat p y := by
              rw [← Nat.factorization_def (y ^ m) hpr, ← Nat.factorization_def y hpr,
                Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
      -- If p ∤ b and p ∤ g, then padicValNat p b = 0 and padicValNat p g = 0,
      -- forcing 1 = m * padicValNat p y, contradicting m ≥ 2!
      by_cases hpb : p ∣ b
      · exact dvd_trans hpb (dvd_mul_right b c)
      · by_cases hpg : p ∣ g
        · exact dvd_trans (dvd_trans hpg hg_dvd_c) (dvd_mul_left c b)
        · exfalso
          have hvb : padicValNat p b = 0 := padicValNat.eq_zero_of_not_dvd hpb
          have hvg : padicValNat p g = 0 := padicValNat.eq_zero_of_not_dvd hpg
          rw [hv1, hvb, hvg] at hval_eq
          have h1 : m * padicValNat p y = 1 := by omega
          have hm1 : m = 1 := (mul_eq_one.mp h1).1
          omega
  exact Nat.le_of_dvd hbc_pos hdvd_bc

/-- Helper for Pillai defect bound: for `A = a * x^n / g` (`n ≥ 8`, `g ∣ c`, `g ∣ a * x^n`),
`Δ_12(A) ≤ (1/24) log A + log (a * c)`. -/
lemma defect12_pillai_A_le {a x n g c : ℕ} (ha : 1 ≤ a) (hc : 1 ≤ c) (hx : 1 ≤ x) (hn : 8 ≤ n)
    (hg_pos : 1 ≤ g) (hg_dvd_c : g ∣ c) (hg_dvd_num : g ∣ a * x ^ n) :
    defect12 (a * x ^ n / g) ≤ (1 / 24 : ℝ) * Real.log ((a * x ^ n / g : ℕ) : ℝ) +
      Real.log ((a * c : ℕ) : ℝ) := by
  set A := a * x ^ n / g
  have hA_pos : 1 ≤ A := by
    have hnum_pos : 0 < a * x ^ n := Nat.mul_pos (by omega) (pow_pos (by omega) n)
    exact Nat.div_pos (Nat.le_of_dvd hnum_pos hg_dvd_num) (by omega)
  have hA0 : A ≠ 0 := by omega
  have hac_pos : 0 < a * c := Nat.mul_pos (by omega) (by omega)
  -- Split S = A.primeFactors.filter (> 3) into S_bad (p ∣ a*c) and S_good (¬ p ∣ a*c)
  set S := A.primeFactors.filter (· > 3)
  set S_bad := S.filter (fun p => p ∣ a * c)
  set S_good := S.filter (fun p => ¬ p ∣ a * c)
  have hsplit : defect12 A =
      (∑ p ∈ S_bad, max (0 : ℝ) (1 - (padicValNat p A : ℝ) / 12) * Real.log (p : ℝ)) +
      (∑ p ∈ S_good, max (0 : ℝ) (1 - (padicValNat p A : ℝ) / 12) * Real.log (p : ℝ)) := by
    unfold defect12
    rw [← Finset.sum_filter_add_sum_filter_not S (fun p => p ∣ a * c)]
  -- Bound S_bad by log (a * c)
  have hbad : ∑ p ∈ S_bad, max (0 : ℝ) (1 - (padicValNat p A : ℝ) / 12) * Real.log (p : ℝ) ≤
      Real.log ((a * c : ℕ) : ℝ) := by
    have h1 : ∑ p ∈ S_bad, max (0 : ℝ) (1 - (padicValNat p A : ℝ) / 12) * Real.log (p : ℝ) ≤
        ∑ p ∈ S_bad, Real.log (p : ℝ) := by
      apply Finset.sum_le_sum
      intro p hp
      have hgt : 3 < p := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
      have hlog : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
      have hcoeff : max (0 : ℝ) (1 - (padicValNat p A : ℝ) / 12) ≤ 1 := by
        apply max_le (by norm_num)
        have hnn : (0 : ℝ) ≤ (padicValNat p A : ℝ) / 12 := by positivity
        linarith
      calc _ ≤ 1 * Real.log (p : ℝ) := mul_le_mul_of_nonneg_right hcoeff hlog
        _ = Real.log (p : ℝ) := one_mul _
    have hpos : ∀ p ∈ S_bad, (p : ℝ) ≠ 0 := by
      intro p hp
      have hgt : 3 < p := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
      exact Nat.cast_ne_zero.mpr (by omega)
    have hprod_dvd : (∏ p ∈ S_bad, p) ∣ a * c := by
      apply Finset.prod_primes_dvd
      · intro p hp
        exact (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).prime
      · intro p hp
        exact (Finset.mem_filter.mp hp).2
    have hprod_pos : 0 < ∏ p ∈ S_bad, p := by
      apply Finset.prod_pos
      intro p hp
      have hgt : 3 < p := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
      omega
    have h2 : Real.log ((∏ p ∈ S_bad, p : ℕ) : ℝ) ≤ Real.log ((a * c : ℕ) : ℝ) :=
      Real.log_le_log (Nat.cast_pos.mpr hprod_pos) (Nat.cast_le.mpr (Nat.le_of_dvd hac_pos hprod_dvd))
    rw [log_finset_prod_nat hpos] at h2
    linarith
  -- Bound S_good by (1/24) log A (every p ∈ S_good has v_p(A) = n * v_p(x) ≥ 8)
  have hgood : ∑ p ∈ S_good, max (0 : ℝ) (1 - (padicValNat p A : ℝ) / 12) * Real.log (p : ℝ) ≤
      (1 / 24 : ℝ) * Real.log (A : ℝ) := by
    have h1 : ∑ p ∈ S_good, max (0 : ℝ) (1 - (padicValNat p A : ℝ) / 12) * Real.log (p : ℝ) ≤
        ∑ p ∈ S_good, (1 / 24 : ℝ) * ((padicValNat p A : ℝ) * Real.log (p : ℝ)) := by
      apply Finset.sum_le_sum
      intro p hp
      have hS := (Finset.mem_filter.mp hp).1
      have hndvd_ac := (Finset.mem_filter.mp hp).2
      have hmem := (Finset.mem_filter.mp hS).1
      have hgt := (Finset.mem_filter.mp hS).2
      have hpr : p.Prime := Nat.prime_of_mem_primeFactors hmem
      have : Fact p.Prime := ⟨hpr⟩
      have hndvd_a : ¬ p ∣ a := fun h => hndvd_ac (dvd_mul_of_dvd_left h c)
      have hndvd_g : ¬ p ∣ g := fun h => hndvd_ac (dvd_mul_of_dvd_right (dvd_trans h hg_dvd_c) a)
      have hnum : A * g = a * x ^ n := Nat.div_mul_cancel hg_dvd_num
      have hval_eq : padicValNat p A + padicValNat p g =
          padicValNat p a + n * padicValNat p x := by
        calc padicValNat p A + padicValNat p g
            = padicValNat p (A * g) := (padicValNat.mul hA0 (by omega)).symm
          _ = padicValNat p (a * x ^ n) := by rw [hnum]
          _ = padicValNat p a + padicValNat p (x ^ n) :=
              padicValNat.mul (by omega) (pow_ne_zero n (by omega))
          _ = padicValNat p a + n * padicValNat p x := by
              rw [← Nat.factorization_def (x ^ n) hpr, ← Nat.factorization_def x hpr,
                Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
      rw [padicValNat.eq_zero_of_not_dvd hndvd_a, padicValNat.eq_zero_of_not_dvd hndvd_g,
        add_zero, zero_add] at hval_eq
      have hvA_pos : 1 ≤ padicValNat p A := by
        have hdvd : p ∣ A := Nat.dvd_of_mem_primeFactors hmem
        exact (padicValNat_dvd_iff_le hA0).mp (by simpa using hdvd)
      have hvx_pos : 1 ≤ padicValNat p x := by
        by_contra h0; push Not at h0
        have : padicValNat p x = 0 := by omega
        rw [this, mul_zero] at hval_eq; omega
      have hvA_ge8 : (8 : ℝ) ≤ (padicValNat p A : ℝ) := by
        have : 8 ≤ padicValNat p A := by nlinarith
        exact_mod_cast this
      have hcoeff : max (0 : ℝ) (1 - (padicValNat p A : ℝ) / 12) ≤
          (1 / 24 : ℝ) * (padicValNat p A : ℝ) := by
        apply max_le (by positivity)
        linarith
      have hlog : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
      calc max (0 : ℝ) (1 - (padicValNat p A : ℝ) / 12) * Real.log (p : ℝ)
          ≤ ((1 / 24 : ℝ) * (padicValNat p A : ℝ)) * Real.log (p : ℝ) :=
            mul_le_mul_of_nonneg_right hcoeff hlog
        _ = (1 / 24 : ℝ) * ((padicValNat p A : ℝ) * Real.log (p : ℝ)) := by ring
    calc _ ≤ ∑ p ∈ S_good, (1 / 24 : ℝ) * ((padicValNat p A : ℝ) * Real.log (p : ℝ)) := h1
      _ = (1 / 24 : ℝ) * ∑ p ∈ S_good, (padicValNat p A : ℝ) * Real.log (p : ℝ) := by
          rw [← Finset.mul_sum]
      _ ≤ (1 / 24 : ℝ) * Real.log (A : ℝ) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact sum_padicValNat_mul_log_le hA_pos S_good
            (Finset.Subset.trans (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  linarith

/-- **Corollary 4.1(ii) (Generalized Lebesgue–Nagell, `p ≥ 8`):**
Assuming `RationalKummerHypothesis`, for any fixed nonzero integer `D_0`, all coprime
integer solutions `(x, y, p)` to `x^2 + D_0 = y^p` with `p ≥ 8` satisfy a uniform bound
`|y|^p ≤ M`. -/
theorem generalized_lebesgue_nagell_bounded
    (H : RationalKummerHypothesis) (D0 : ℤ) (hD0 : D0 ≠ 0) :
    ∃ M : ℕ, ∀ (x y : ℤ) (p : ℕ), 8 ≤ p → Int.gcd x y = 1 →
      x ^ 2 + D0 = y ^ p → y.natAbs ^ p ≤ M := by
  rcases H.bound_large_ratio with ⟨C, hC⟩
  set D := D0.natAbs
  have hD_pos : 1 ≤ D := Int.natAbs_pos.mpr hD0
  set K := (C + RStar * Real.log (radGt3 D : ℝ)) / (AStar - RStar / 24)
  refine ⟨max (10 ^ 20 * D ^ 2) (Nat.ceil (Real.exp K)), ?_⟩
  intro x y p hp hgcd heq
  set A := y.natAbs ^ p
  by_cases hsmall : A ≤ 10 ^ 20 * D ^ 2
  · exact le_trans hsmall (le_max_left _ _)
  · push Not at hsmall
    -- Eliminate y < 0 with p odd (which forces y.natAbs^p ≤ D < 10^20 * D^2)
    have hA_pos : 1 ≤ A := by
      have : 1 ≤ 10 ^ 20 * D ^ 2 := Nat.mul_pos (by norm_num) (pow_pos (by omega) 2)
      omega
    have hy_pow_pos : (0 : ℤ) ≤ y ^ p := by
      by_contra hneg
      push Not at hneg
      have hsum : x ^ 2 + (-y ^ p) = -D0 := by linarith
      have hx2 : (0 : ℤ) ≤ x ^ 2 := sq_nonneg x
      have habs : (A : ℤ) = -y ^ p := by
        have h1 : (A : ℤ) = |y| ^ p := by
          simp only [A, Nat.cast_pow, Int.natCast_natAbs]
        have h2 : |y ^ p| = |y| ^ p := abs_pow y p
        have h3 : |y ^ p| = -(y ^ p) := abs_of_neg hneg
        linarith
      have hD_le : (A : ℤ) ≤ (D : ℤ) := by
        have hD_eq : (D : ℤ) = |D0| := Int.natCast_natAbs D0
        have hD0_neg : -D0 ≤ |D0| := neg_le_abs D0
        linarith
      have hAD : A ≤ D := by exact_mod_cast hD_le
      have : D ≤ 10 ^ 20 * D ^ 2 := by nlinarith
      omega
    have hA_eq_yp : (A : ℤ) = y ^ p := by
      have h1 : (A : ℤ) = |y| ^ p := by simp only [A, Nat.cast_pow, Int.natCast_natAbs]
      have h2 : |y ^ p| = |y| ^ p := abs_pow y p
      have h3 : |y ^ p| = y ^ p := abs_of_nonneg hy_pow_pos
      linarith
    set B := x.natAbs ^ 2
    have hB_eq : (B : ℤ) = x ^ 2 := by
      simp only [B, Nat.cast_pow, Int.natCast_natAbs, sq_abs]
    have hrel : B + D = A ∨ B = A + D := by
      rcases le_or_gt 0 D0 with hpos | hneg
      · left
        have hD_eq : (D : ℤ) = D0 := Int.natAbs_of_nonneg hpos
        exact_mod_cast (by linarith : (B : ℤ) + (D : ℤ) = (A : ℤ))
      · right
        have hD_eq : (D : ℤ) = -D0 := Int.ofNat_natAbs_of_nonpos (le_of_lt hneg)
        exact_mod_cast (by linarith : (B : ℤ) = (A : ℤ) + (D : ℤ))
    have hB_ne : B ≠ 0 := by
      rcases hrel with h1 | h2
      · -- If B = 0 then D = A, contradicting A > 10^20 * D^2
        intro h0; rw [h0, zero_add] at h1
        have : D ≤ 10 ^ 20 * D ^ 2 := by nlinarith
        omega
      · omega
    have hcop : Nat.Coprime A D := by
      -- Any prime dividing both A = |y|^p and D = |D0| divides y and x^2 = y^p - D0, hence x
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne
      obtain ⟨q, hq_pr, hq_dvd⟩ := Nat.exists_prime_and_dvd hne
      have hqA : q ∣ A := dvd_trans hq_dvd (Nat.gcd_dvd_left A D)
      have hqD : q ∣ D := dvd_trans hq_dvd (Nat.gcd_dvd_right A D)
      have hqy : q ∣ y.natAbs := hq_pr.dvd_of_dvd_pow hqA
      have hqB : q ∣ B := by
        rcases hrel with h1 | h2
        · exact (Nat.dvd_add_left hqD).mp (h1 ▸ hqA)
        · exact h2 ▸ dvd_add hqA hqD
      have hqx : q ∣ x.natAbs := hq_pr.dvd_of_dvd_pow hqB
      have hqg : q ∣ Int.gcd x y := Nat.dvd_gcd hqx hqy
      rw [hgcd] at hqg
      exact hq_pr.not_dvd_one hqg
    have hbound := hC A D B (le_of_lt hsmall) hD_pos hcop hrel
    have hP1 : simplePrimeProdGt3 B = 1 :=
      simplePrimeProdGt3_eq_one_of_isPowerful hB_ne (isPowerful_pow (le_refl 2) x.natAbs)
    have hdefA : defect12 A ≤ (1 / 24 : ℝ) * Real.log (A : ℝ) := by
      have hfull : IsMFull 8 A := by
        intro q hq hdvd
        exact dvd_trans (pow_dvd_pow_of_dvd (hq.dvd_of_dvd_pow hdvd) 8) (pow_dvd_pow _ hp)
      have := defect12_le_of_isMFull (by norm_num : 1 ≤ 8) hA_pos hfull
      rwa [rho_8] at this
    have hdefD : defect12 D ≤ Real.log (radGt3 D : ℝ) := defect12_le_log_radGt3 D
    rw [hP1, Nat.cast_one, Real.log_one, mul_zero, add_zero] at hbound
    have hRnn : 0 ≤ RStar := le_of_lt RStar_pos
    have hcomb : (AStar - RStar / 24) * Real.log (A : ℝ) ≤
        C + RStar * Real.log (radGt3 D : ℝ) := by
      nlinarith
    have hlogA : Real.log (A : ℝ) ≤ K :=
      (le_div_iff₀ AStar_sub_RStar_div_24_pos).mpr (by linarith)
    exact le_trans (nat_le_ceil_exp_of_log_le hA_pos hlogA) (le_max_right _ _)

/-- **Corollary 5.1 (Generalized Pillai, Cases 2 & 3):**
Assuming `RationalKummerHypothesis`, for any fixed positive integers `a, b, c`, every
solution `(x, y, m, n)` to `a * x^n = b * y^m + c` with `x, y, m, n ≥ 2` and
`n ≥ 8 ∨ m ≥ 8` satisfies a uniform effective bound `a * x^n ≤ M` and `b * y^m ≤ M`. -/
theorem pillai_cases_2_and_3_bounded
    (H : RationalKummerHypothesis) (a b c : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    ∃ M : ℕ, ∀ (x y m n : ℕ), 2 ≤ x → 2 ≤ y → 2 ≤ m → 2 ≤ n → (8 ≤ n ∨ 8 ≤ m) →
      a * x ^ n = b * y ^ m + c → a * x ^ n ≤ M ∧ b * y ^ m ≤ M := by
  rcases H.bound_large_ratio with ⟨C, hC⟩
  have hden : 0 < AStar - RStar / 24 := AStar_sub_RStar_div_24_pos
  have hRnn : 0 ≤ RStar := le_of_lt RStar_pos
  have hYnn : 0 ≤ YStar := le_of_lt YStar_pos
  set K2 := (C + YStar * Real.log ((b * c : ℕ) : ℝ) +
      RStar * (Real.log ((a * c : ℕ) : ℝ) + Real.log (c : ℝ))) / (AStar - RStar / 24)
  set K3 := (C + YStar * Real.log ((a * c : ℕ) : ℝ) +
      RStar * (Real.log ((b * c : ℕ) : ℝ) + Real.log (c : ℝ))) / (AStar - RStar / 24)
  set M2 := c * max (10 ^ 20 * c ^ 2) (Nat.ceil (Real.exp K2))
  set M3 := max (2 * c) (c * max (10 ^ 20 * c ^ 2) (Nat.ceil (Real.exp K3)) + c)
  refine ⟨max M2 M3, ?_⟩
  intro x y m n hx hy hm hn hge8 heq
  set g := Nat.gcd (a * x ^ n) (b * y ^ m)
  have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_left _ (Nat.mul_pos (by omega) (pow_pos (by omega) n))
  have hg_dvd_ax : g ∣ a * x ^ n := Nat.gcd_dvd_left _ _
  have hg_dvd_by : g ∣ b * y ^ m := Nat.gcd_dvd_right _ _
  have hg_dvd_c : g ∣ c := (Nat.dvd_add_right hg_dvd_by).mp (heq ▸ hg_dvd_ax)
  have hg_le_c : g ≤ c := Nat.le_of_dvd (by omega) hg_dvd_c
  set A := a * x ^ n / g
  set B := b * y ^ m / g
  set D := c / g
  have hD_pos : 1 ≤ D := Nat.div_pos hg_le_c hg_pos
  have hD_le_c : D ≤ c := Nat.div_le_self c g
  have hA_mul : A * g = a * x ^ n := Nat.div_mul_cancel hg_dvd_ax
  have hB_mul : B * g = b * y ^ m := Nat.div_mul_cancel hg_dvd_by
  have hD_mul : D * g = c := Nat.div_mul_cancel hg_dvd_c
  have hrel : B + D = A := by
    have hmul : (B + D) * g = A * g := by rw [add_mul, hB_mul, hD_mul, hA_mul, heq]
    exact Nat.eq_of_mul_eq_mul_right hg_pos hmul
  have hcopAB : Nat.Coprime A B := Nat.coprime_div_gcd_div_gcd hg_pos
  have hcopAD : Nat.Coprime A D := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hne
    have hqA : q ∣ A := dvd_trans hqd (Nat.gcd_dvd_left _ _)
    have hqD : q ∣ D := dvd_trans hqd (Nat.gcd_dvd_right _ _)
    have hqB : q ∣ B := (Nat.dvd_add_left hqD).mp (hrel ▸ hqA)
    have hq1 : q ∣ Nat.gcd A B := Nat.dvd_gcd hqA hqB
    rw [hcopAB.gcd_eq_one] at hq1
    exact hq.not_dvd_one hq1
  have hcopBD : Nat.Coprime B D := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hne
    have hqB : q ∣ B := dvd_trans hqd (Nat.gcd_dvd_left _ _)
    have hqD : q ∣ D := dvd_trans hqd (Nat.gcd_dvd_right _ _)
    have hqA : q ∣ A := hrel ▸ dvd_add hqB hqD
    have hq1 : q ∣ Nat.gcd A B := Nat.dvd_gcd hqA hqB
    rw [hcopAB.gcd_eq_one] at hq1
    exact hq.not_dvd_one hq1
  have hdefD : defect12 D ≤ Real.log (c : ℝ) := by
    have h1 := defect12_le_log_radGt3 D
    have hrad_le_D : radGt3 D ≤ D := by
      unfold radGt3
      have hdvd : (∏ p ∈ D.primeFactors.filter (· > 3), p) ∣ D := by
        apply Finset.prod_primes_dvd
        · intro p hp; exact (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).prime
        · intro p hp; exact Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hp).1
      exact Nat.le_of_dvd (by omega) hdvd
    have h2 : Real.log (radGt3 D : ℝ) ≤ Real.log (c : ℝ) :=
      Real.log_le_log (Nat.cast_pos.mpr (radGt3_pos D)) (Nat.cast_le.mpr (le_trans hrad_le_D hD_le_c))
    linarith
  rcases hge8 with hn8 | hm8
  · -- Case 2: n ≥ 8, m ≥ 2
    have hA_le : A ≤ max (10 ^ 20 * c ^ 2) (Nat.ceil (Real.exp K2)) := by
      by_cases hsmall : A ≤ 10 ^ 20 * c ^ 2
      · exact le_trans hsmall (le_max_left _ _)
      · push Not at hsmall
        have hratio : 10 ^ 20 * D ^ 2 ≤ A := by
          have : D ^ 2 ≤ c ^ 2 := Nat.pow_le_pow_left hD_le_c 2
          nlinarith
        have hA_pos : 1 ≤ A := by
          have : 1 ≤ 10 ^ 20 * D ^ 2 := Nat.mul_pos (by norm_num) (pow_pos (by omega) 2)
          omega
        have hbound := hC A D B hratio hD_pos hcopAD (Or.inl hrel)
        have hPB : Real.log (simplePrimeProdGt3 B : ℝ) ≤ Real.log ((b * c : ℕ) : ℝ) :=
          Real.log_le_log (Nat.cast_pos.mpr (simplePrimeProdGt3_pos B))
            (Nat.cast_le.mpr (simplePrimeProdGt3_div_le hb hc hm hg_pos hg_dvd_c hg_dvd_by (by omega)))
        have hdefA := defect12_pillai_A_le ha hc (by omega) hn8 hg_pos hg_dvd_c hg_dvd_ax
        have hcomb : (AStar - RStar / 24) * Real.log (A : ℝ) ≤
            C + YStar * Real.log ((b * c : ℕ) : ℝ) +
              RStar * (Real.log ((a * c : ℕ) : ℝ) + Real.log (c : ℝ)) := by
          nlinarith
        have hlogA : Real.log (A : ℝ) ≤ K2 := (le_div_iff₀ hden).mpr (by linarith)
        exact le_trans (nat_le_ceil_exp_of_log_le hA_pos hlogA) (le_max_right _ _)
    have hax_le : a * x ^ n ≤ M2 := by
      rw [← hA_mul]
      exact le_trans (Nat.mul_le_mul_left A hg_le_c)
        (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left c hA_le)
    exact ⟨le_trans hax_le (le_max_left _ _), le_trans (by omega) (le_trans hax_le (le_max_left _ _))⟩
  · -- Case 3: m ≥ 8, n ≥ 2 (handle b * y^m ≤ c first!)
    by_cases hBD : b * y ^ m ≤ c
    · have hax : a * x ^ n ≤ 2 * c := by omega
      have h2c : 2 * c ≤ M3 := le_max_left _ _
      exact ⟨le_trans hax (le_trans h2c (le_max_right _ _)),
        le_trans (by omega) (le_trans h2c (le_max_right _ _))⟩
    · push Not at hBD
      have hB_le : B ≤ max (10 ^ 20 * c ^ 2) (Nat.ceil (Real.exp K3)) := by
        by_cases hsmall : B ≤ 10 ^ 20 * c ^ 2
        · exact le_trans hsmall (le_max_left _ _)
        · push Not at hsmall
          have hratio : 10 ^ 20 * D ^ 2 ≤ B := by
            have : D ^ 2 ≤ c ^ 2 := Nat.pow_le_pow_left hD_le_c 2
            nlinarith
          have hB_pos : 1 ≤ B := by
            have : 1 ≤ 10 ^ 20 * D ^ 2 := Nat.mul_pos (by norm_num) (pow_pos (by omega) 2)
            omega
          have hbound := hC B D A hratio hD_pos hcopBD (Or.inr hrel.symm)
          have hPA : Real.log (simplePrimeProdGt3 A : ℝ) ≤ Real.log ((a * c : ℕ) : ℝ) :=
            Real.log_le_log (Nat.cast_pos.mpr (simplePrimeProdGt3_pos A))
              (Nat.cast_le.mpr (simplePrimeProdGt3_div_le ha hc hn hg_pos hg_dvd_c hg_dvd_ax (by omega)))
          have hdefB := defect12_pillai_A_le hb hc (by omega) hm8 hg_pos hg_dvd_c hg_dvd_by
          have hcomb : (AStar - RStar / 24) * Real.log (B : ℝ) ≤
              C + YStar * Real.log ((a * c : ℕ) : ℝ) +
                RStar * (Real.log ((b * c : ℕ) : ℝ) + Real.log (c : ℝ)) := by
            nlinarith
          have hlogB : Real.log (B : ℝ) ≤ K3 := (le_div_iff₀ hden).mpr (by linarith)
          exact le_trans (nat_le_ceil_exp_of_log_le hB_pos hlogB) (le_max_right _ _)
      have hby_le : b * y ^ m ≤ c * max (10 ^ 20 * c ^ 2) (Nat.ceil (Real.exp K3)) := by
        rw [← hB_mul]
        exact le_trans (Nat.mul_le_mul_left B hg_le_c)
          (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left c hB_le)
      have hax_le : a * x ^ n ≤ M3 := le_trans (by omega) (le_max_right _ _)
      exact ⟨le_trans hax_le (le_max_right _ _), le_trans (by omega) (le_trans hax_le (le_max_right _ _))⟩

/-- **Corollary 6.1 (Uniform Exponent-2 Fermat–Catalan for `p`-full + `q`-full = `z^2`):**
Assuming `RationalKummerHypothesis` and Euler's theorem (`U^6 + V^6 ≠ z^2` for positive `U, V`),
for every `(p, q)` with `ρ_p + ρ_q < A_* / R_*`, there is a uniform constant `M` bounding `z^2`
for all coprime `p`-full `A` and `q`-full `D` with `A + D = z^2`. -/
theorem fermat_catalan_exp2_uniform_bounded
    (H : RationalKummerHypothesis)
    (hEuler : ∀ U V z : ℕ, 1 ≤ U → 1 ≤ V → U ^ 6 + V ^ 6 ≠ z ^ 2)
    {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hrho : rho p + rho q < AStar / RStar) :
    ∃ M : ℕ, ∀ (A D z : ℕ), 1 ≤ A → 1 ≤ D → Nat.Coprime A D →
      IsMFull p A → IsMFull q D → A + D = z ^ 2 → z ^ 2 ≤ M := by
  rcases H.bound_no_k2 with ⟨C, hC⟩
  have hRpos : 0 < RStar := RStar_pos
  have hrate : 0 < AStar - RStar * (rho p + rho q) := by
    have := (lt_div_iff₀ hRpos).mp hrho
    linarith
  set K := C / (AStar - RStar * (rho p + rho q))
  refine ⟨2 * max (10 ^ 20) (Nat.ceil (Real.exp K)), ?_⟩
  intro A D z hA hD hcop hpA hqD heq
  -- Helper proving max(A, D) ≤ max(10^20, ceil(exp K)) in either order
  have hmax : ∀ (A' D' : ℕ) (p' q' : ℕ), 1 ≤ p' → 1 ≤ q' →
      rho p' + rho q' = rho p + rho q →
      1 ≤ A' → 1 ≤ D' → D' < A' → Nat.Coprime A' D' →
      IsMFull p' A' → IsMFull q' D' → A' + D' = z ^ 2 →
      A' ≤ max (10 ^ 20) (Nat.ceil (Real.exp K)) := by
    intro A' D' p' q' hp' hq' hsum hA' hD' hlt hcop' hpA' hqD' heq'
    by_cases hsmall : A' ≤ 10 ^ 20
    · exact le_trans hsmall (le_max_left _ _)
    · push Not at hsmall
      have hno6 : ¬ ∃ U V : ℕ, A' = U ^ 6 ∧ D' = V ^ 6 := by
        rintro ⟨U, V, rfl, rfl⟩
        have hU : 1 ≤ U := by
          by_contra h0; push Not at h0
          have : U = 0 := by omega
          rw [this] at hA'; norm_num at hA'
        have hV : 1 ≤ V := by
          by_contra h0; push Not at h0
          have : V = 0 := by omega
          rw [this] at hD'; norm_num at hD'
        exact hEuler U V z hU hV heq'
      have hbound := hC A' D' (z ^ 2) (le_of_lt hsmall) hD' hlt hcop' heq'.symm hno6
      have hz2_ne : z ^ 2 ≠ 0 := by omega
      have hP1 : simplePrimeProdGt3 (z ^ 2) = 1 :=
        simplePrimeProdGt3_eq_one_of_isPowerful hz2_ne (isPowerful_pow (le_refl 2) z)
      rw [hP1, Nat.cast_one, Real.log_one, mul_zero, add_zero] at hbound
      have hdefA : defect12 A' ≤ rho p' * Real.log (A' : ℝ) :=
        defect12_le_of_isMFull hp' hA' hpA'
      have hdefD : defect12 D' ≤ rho q' * Real.log (A' : ℝ) := by
        have h1 := defect12_le_of_isMFull hq' hD' hqD'
        have h2 : Real.log (D' : ℝ) ≤ Real.log (A' : ℝ) :=
          Real.log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr (le_of_lt hlt))
        exact le_trans h1 (mul_le_mul_of_nonneg_left h2 (rho_nonneg q'))
      have hcomb : (AStar - RStar * (rho p + rho q)) * Real.log (A' : ℝ) ≤ C := by
        rw [← hsum]
        nlinarith [le_of_lt hRpos]
      have hlogA' : Real.log (A' : ℝ) ≤ K := (le_div_iff₀ hrate).mpr (by linarith)
      exact le_trans (nat_le_ceil_exp_of_log_le hA' hlogA') (le_max_right _ _)
  rcases lt_trichotomy D A with hlt | heqAD | hgt
  · have := hmax A D p q hp hq rfl hA hD hlt hcop hpA hqD heq
    omega
  · -- A = D with gcd(A, D) = 1 forces A = D = 1, z^2 = 2, impossible
    exfalso
    subst heqAD
    rw [Nat.coprime_self] at hcop
    rw [hcop] at heq
    have hz : z ≤ 2 := by nlinarith
    interval_cases z <;> norm_num at heq
  · have := hmax D A q p hq hp (add_comm _ _) hD hA hgt hcop.symm hqD hpA (by omega)
    omega

/-- **Corollary 8.1(i) (Effective finiteness of powerful Cullen & Woodall numbers):**
Assuming `RationalKummerHypothesis`, there exists `N : ℕ` such that for all `n ≥ N`,
neither `C_n = n * 2^n + 1` nor `W_n = n * 2^n - 1` is powerful. -/
theorem cullen_woodall_powerful_finite (H : RationalKummerHypothesis) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ¬ IsPowerful (n * 2 ^ n + 1) ∧ ¬ IsPowerful (n * 2 ^ n - 1) := by
  rcases H.bound_large_ratio with ⟨C, hC⟩
  -- Since (A_* * log 2) * n grows linearly while ((11/12) * R_* - A_*) * log n grows logarithmically,
  -- pick N large enough that n * 2^n ≥ 10^20 and A_* * n * log 2 > C + (11/12) * R_* * log n.
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hAlog2 : 0 < AStar * Real.log 2 := mul_pos AStar_pos hlog2
  -- Using log x ≤ x / k for x > 0 (since log (x/k) < x/k => log x ≤ log k + x/k), choose a clean explicit N!
  -- Specifically, set α := A_* * log 2 / 2 > 0 and β := (11/12) * R_* > 0.
  -- Since log t ≤ t for all t > 0, log (α/β * n) ≤ α/β * n, so β * log n ≤ α * n + β * log(β/α)!
  set α := AStar * Real.log 2 / 2
  set β := (11 / 12 : ℝ) * RStar
  have hα : 0 < α := half_pos hAlog2
  have hβ : 0 < β := mul_pos (by norm_num) RStar_pos
  set N0 := max 100 (Nat.ceil ((max C 0 + β * Real.log (β / α) + 1) / α) + 1)
  refine ⟨N0, ?_⟩
  intro n hn
  have hn100 : 100 ≤ n := le_trans (le_max_left _ _) hn
  have hn_pos : 1 ≤ n := by omega
  set A := n * 2 ^ n
  have hA_big : 10 ^ 20 * 1 ^ 2 ≤ A := by
    have h2 : 10 ^ 20 ≤ 2 ^ 100 := by norm_num
    have hpow : 2 ^ 100 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn100
    calc 10 ^ 20 * 1 ^ 2 = 10 ^ 20 := by ring
      _ ≤ 2 ^ 100 := h2
      _ ≤ 2 ^ n := hpow
      _ ≤ n * 2 ^ n := Nat.le_mul_of_pos_left _ hn_pos
  -- Common contradiction for B = A ± 1 powerful
  have hcontra : ∀ B : ℕ, (B + 1 = A ∨ B = A + 1) → ¬ IsPowerful B := by
    intro B hrel hpowB
    have hB_ne : B ≠ 0 := by omega
    have hbound := hC A 1 B hA_big (le_refl 1) (Nat.coprime_one_right A) hrel
    have hP1 : simplePrimeProdGt3 B = 1 :=
      simplePrimeProdGt3_eq_one_of_isPowerful hB_ne hpowB
    have hdef1 : defect12 1 = 0 := by unfold defect12; simp
    have hdefA : defect12 A ≤ (11 / 12 : ℝ) * Real.log (n : ℝ) := by
      rw [defect12_mul_two_pow (by omega : n ≠ 0)]
      exact defect12_le_eleven_twelfths_log hn_pos
    rw [hP1, Nat.cast_one, Real.log_one, mul_zero, add_zero, hdef1, add_zero] at hbound
    have hlogA : (n : ℝ) * Real.log 2 ≤ Real.log (A : ℝ) := by
      have hle : (2 ^ n : ℕ) ≤ A := Nat.le_mul_of_pos_left _ hn_pos
      have h1 : Real.log ((2 ^ n : ℕ) : ℝ) ≤ Real.log (A : ℝ) :=
        Real.log_le_log (Nat.cast_pos.mpr (pow_pos (by norm_num) n)) (Nat.cast_le.mpr hle)
      rw [Nat.cast_pow, Real.log_pow] at h1
      simpa using h1
    have hA_ge : 2 * α * (n : ℝ) ≤ AStar * Real.log (A : ℝ) := by
      have : 2 * α * (n : ℝ) = AStar * ((n : ℝ) * Real.log 2) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hlogA (le_of_lt AStar_pos)
    -- Bound β * log n ≤ α * n + β * log(β / α)
    have hn_real_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    have hlog_step : Real.log ((α / β) * (n : ℝ)) ≤ (α / β) * (n : ℝ) :=
      le_trans (Real.log_le_sub_one_of_pos (by positivity)) (by linarith)
    have hlog_expand : Real.log ((α / β) * (n : ℝ)) = Real.log (n : ℝ) - Real.log (β / α) := by
      rw [Real.log_mul (div_pos hα hβ).ne' hn_real_pos.ne', Real.log_div hα.ne' hβ.ne',
        Real.log_div hβ.ne' hα.ne']
      ring
    have hβlog : β * Real.log (n : ℝ) ≤ α * (n : ℝ) + β * Real.log (β / α) := by
      have h1 : Real.log (n : ℝ) ≤ (α / β) * (n : ℝ) + Real.log (β / α) := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hβ)
      have hmul : β * ((α / β) * (n : ℝ) + Real.log (β / α)) = α * (n : ℝ) + β * Real.log (β / α) := by
        field_simp [hβ.ne']
      linarith
    have hRdef : RStar * defect12 A ≤ β * Real.log (n : ℝ) := by
      have : β * Real.log (n : ℝ) = RStar * ((11 / 12 : ℝ) * Real.log (n : ℝ)) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hdefA (le_of_lt RStar_pos)
    have hn_large : (max C 0 + β * Real.log (β / α) + 1) / α < (n : ℝ) := by
      have h1 : Nat.ceil ((max C 0 + β * Real.log (β / α) + 1) / α) + 1 ≤ n :=
        le_trans (le_max_right _ _) hn
      have h2 : (max C 0 + β * Real.log (β / α) + 1) / α ≤
          (Nat.ceil ((max C 0 + β * Real.log (β / α) + 1) / α) : ℝ) := Nat.le_ceil _
      have h3 : (Nat.ceil ((max C 0 + β * Real.log (β / α) + 1) / α) : ℝ) + 1 ≤ (n : ℝ) := by
        exact_mod_cast h1
      linarith
    have hαn : max C 0 + β * Real.log (β / α) + 1 < α * (n : ℝ) := by
      linarith [(div_lt_iff₀ hα).mp hn_large]
    have hC_le : C ≤ max C 0 := le_max_left C 0
    linarith
  exact ⟨hcontra (A + 1) (Or.inr rfl),
    hcontra (A - 1) (Or.inl (Nat.sub_add_cancel (by omega)))⟩

end RationalKummer

/-! ## Section 5. Axiom Audit -/
#print axioms RationalKummer.AStar_div_RStar
#print axioms RationalKummer.AStar_div_YStar
#print axioms RationalKummer.AStar_sub_RStar_div_24_pos
#print axioms RationalKummer.fc_margin_10_10_pos
#print axioms RationalKummer.fc_margin_9_11_pos
#print axioms RationalKummer.fc_margin_8_12_pos
#print axioms RationalKummer.fc_excl_7
#print axioms RationalKummer.k2_threshold_lt
#print axioms RationalKummer.split_height_cancellation
#print axioms RationalKummer.euler_sixth_power_to_elliptic
#print axioms RationalKummer.no_pos_sq_in_euler_torsion
#print axioms RationalKummer.lebesgue_nagell_y_odd
#print axioms RationalKummer.lebesgue_nagell_y_ge_three
#print axioms RationalKummer.leyland_gcd_dvd_pow
#print axioms RationalKummer.leyland_u_pow_le_A
#print axioms RationalKummer.leyland_gap_lower
#print axioms RationalKummer.defect12_le_eleven_twelfths_log
#print axioms RationalKummer.defect12_mul_two_pow
#print axioms RationalKummer.generalized_lebesgue_nagell_bounded
#print axioms RationalKummer.pillai_cases_2_and_3_bounded
#print axioms RationalKummer.fermat_catalan_exp2_uniform_bounded
#print axioms RationalKummer.cullen_woodall_powerful_finite
