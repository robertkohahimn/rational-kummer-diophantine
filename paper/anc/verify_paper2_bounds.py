#!/usr/bin/env python3
"""
Certified 55-digit decimal verification of EVERY numerical constant, stability
inequality, k=2 off-diagonal absorption bound, and displayed inequality in:

  Rational Kummer Spectral Bounds: Lebesgue-Nagell, Generalized Pillai,
  Exponent-2 Fermat-Catalan, Leyland Perfect Powers, and Cullen-Woodall Numbers

Every assertion in this script verifies the exact displayed inequality in
paper/main.tex with 55-digit Decimal arithmetic. Zero third-party packages required.
"""

from decimal import Decimal, getcontext
import math

getcontext().prec = 55

# =============================================================================
# 1. Fundamental constants for the optimal quadratic interval b = b_*
# =============================================================================
D = Decimal

sqrt3 = D(3).sqrt()
b_star = D(1) + (D(5) / D(8)).sqrt()
a_star = D(3) / (D(8) * b_star)
Theta_star = D("-0.9752")
B_star = (D(8) * b_star * b_star / D(3)).ln()
R_star = D(8) * b_star / D(3) - D(1) / b_star
s_star = D(2) / sqrt3
l_const = D(2).ln() / D(2)
Y_star = D(2) - D(2) / b_star
A_star = Y_star - R_star / D(6)
J_inf = D(4) / sqrt3 - D(2) / b_star

ln2 = D(2).ln()
ln3 = D(3).ln()
ln10 = D(10).ln()
ln12 = D(12).ln()
ln24 = D(24).ln()

C0 = R_star * (ln12 + B_star + ln12 + D(4) * Theta_star)
C0_2 = R_star * (B_star + ln12 + D(4) * Theta_star)

# Local p=2,3 loss allowances
L23_sq = R_star * ln3 + (D(2) * Y_star + D(2) * R_star) * ln2
L23 = R_star * ln3 + (D(3) * Y_star + D(2) * R_star) * ln2
L23_gen = (D(3) / D(2)) * R_star * ln3 + (D(3) * Y_star + D(2) * R_star) * ln2

C_rat = C0 + R_star * ln2 + L23_gen
T_rat_slope = s_star / D(6)
T_rat_const = D(2) * s_star * ln2 + R_star
stab_slope = D(1) - T_rat_slope  # 1 - s_*/6

# Algebraic identities
A_over_R = A_star / R_star
A_over_R_exact = D(5) / D(6) - (D(5) / D(8)).sqrt()
A_over_Y = A_star / Y_star
A_over_Y_exact = (D(5) - D(10).sqrt()) / D(9)

assert abs(A_over_R - A_over_R_exact) < D("1e-50")
assert abs(A_over_Y - A_over_Y_exact) < D("1e-50")

# Off-diagonal threshold (2 + sqrt(3))^12
k2_thresh = (D(2) + sqrt3) ** 12
assert D(7300801) < k2_thresh < D(7300802)

print("=== SECTION 3: CERTIFIED CONSTANTS (15 digits) ===")
for name, val in [
    ("b_*", b_star),
    ("a_*", a_star),
    ("B_*", B_star),
    ("R_*", R_star),
    ("Y_*", Y_star),
    ("A_*", A_star),
    ("A_*/R_*", A_over_R),
    ("A_*/Y_*", A_over_Y),
    ("J_inf", J_inf),
    ("C_0", C0),
    ("C_{0,2}", C0_2),
    ("R_* log 12", R_star * ln12),
    ("L_{2,3}^{sq}", L23_sq),
    ("L_{2,3}", L23),
    ("L_{2,3}^{gen}", L23_gen),
    ("C_rat", C_rat),
    ("C_rat / A_*", C_rat / A_star),
    ("R_* / A_*", R_star / A_star),
    ("s_*/6", T_rat_slope),
    ("1 - s_*/6", stab_slope),
    ("2 s_* log 2 + R_*", T_rat_const),
    ("(2+sqrt(3))^12", k2_thresh),
    ("A_* - R_*/24", A_star - R_star / D(24)),
]:
    print(f"  {name:20s} = {val:.15f}")

# Check exact rounding certificates used in paper/main.tex
assert D("5.817125") < T_rat_const < D("5.817126")
assert D("0.807549") < stab_slope < D("0.807550")

# =============================================================================
# 2. Local accounting at p = 2, 3 (Proposition 3.1)
# =============================================================================
def J_func(m):
    m = D(m)
    return D(2) * s_star * (D(1) - D(1) / (m * m)).sqrt() - D(2) / b_star

assert abs(J_func(2) - Y_star) < D("1e-50")

# p = 3 active shortfall maximized at m_3 = 2
shortfall_3_m2 = D(2) * Y_star - D(1) * J_func(2)
shortfall_3_m3 = D(3) * Y_star - D(2) * J_func(4)
assert abs(shortfall_3_m2 - Y_star) < D("1e-50")
assert shortfall_3_m3 < Y_star < R_star
for m3 in range(2, 50):
    sf = D(m3) * Y_star - D(m3 - 1) * J_func(2 * (m3 - 1))
    assert sf <= Y_star + D("1e-45")

# p = 3 all cases <= (3/2) R_* log 3
assert (Y_star + R_star) < (D(17) / D(12)) * R_star < (D(3) / D(2)) * R_star

# p = 2 active shortfall maximized at m_2 = 4 (since J_inf > Y_*)
assert J_inf > Y_star
shortfall_2_m4 = D(4) * Y_star - D(2) * J_inf
assert shortfall_2_m4 < D(2) * Y_star + D(2) * R_star < D(3) * Y_star + D(2) * R_star
assert (D(23) / D(12)) * R_star < D(2) * Y_star + D(2) * R_star
print("\n=== PROPOSITION 3.1: LOCAL p=2,3 ACCOUNTING VERIFIED ===")
print(f"  p=3: Y_*+R_* = {Y_star + R_star:.6f} < (17/12)R_* = {(D(17)/D(12))*R_star:.6f} < (3/2)R_* = {(D(3)/D(2))*R_star:.6f}")
print(f"  p=2: 4Y_*-2J_inf = {shortfall_2_m4:.6f}, (23/12)R_* = {(D(23)/D(12))*R_star:.6f} < 2Y_*+2R_* = {D(2)*Y_star+D(2)*R_star:.6f} < 3Y_*+2R_* = {D(3)*Y_star+D(2)*R_star:.6f}")

# =============================================================================
# 3. Corollary 4.1: Lebesgue-Nagell x^2 - 2 = y^p and x^2 + D_0 = y^p (p >= 8)
# =============================================================================
print("\n=== COROLLARY 4.1: LEBESGUE-NAGELL ===")
# Part (i): stability for y >= 3, p >= 11
cor2_stab_lhs = stab_slope * (D(11) * ln3)
cor2_stab_rhs = ln3 + T_rat_const
assert cor2_stab_lhs > cor2_stab_rhs + D("2.84")
print(f"  Part (i) stability at 3^11: {cor2_stab_lhs:.6f} > {cor2_stab_rhs:.6f} (margin +{cor2_stab_lhs - cor2_stab_rhs:.6f})")

# Part (i): y^p >= 10^20 archimedean term
arch_cor2 = R_star * (D(1) + (D("5e19")) ** (D(-1) / D(6))).ln()
assert arch_cor2 < D("0.0022") < D("0.003")
cor2_rhs_exact = C0 + R_star * ln3 + (D(23) / D(12)) * R_star * ln2 + arch_cor2
cor2_rhs_disp = C0 + R_star * ln3 + (D(23) / D(12)) * R_star * ln2 + D("0.003")
assert cor2_rhs_exact < cor2_rhs_disp < D("23.792")
print(f"  Part (i) arch term (y^p>=10^20) = {arch_cor2:.6f} < 0.003")
print(f"  Part (i) RHS (exact)            = {cor2_rhs_exact:.6f}")
print(f"  Part (i) RHS (with +0.003)      = {cor2_rhs_disp:.6f} < 23.792")

# Displayed bound using 23.792
log10_p13_disp = (D("23.792") / A_star) / ln10
log10_p11_disp = (D("23.792") / (A_star - R_star / D(132))) / ln10
y_max_13 = int(((D("23.792") / A_star) / D(13)).exp())
y_max_11 = int(((D("23.792") / (A_star - R_star / D(132))) / D(11)).exp())
p_max_cor2 = int((D("23.792") / A_star) / ln3)
assert log10_p13_disp < D("57.31")
assert log10_p11_disp < D("69.65")
assert p_max_cor2 == 120  # largest prime <= 120 is 113
# Also check exact y_max with exact RHS
y_max_13_exact = int(((cor2_rhs_exact / A_star) / D(13)).exp())
y_max_11_exact = int(((cor2_rhs_exact / (A_star - R_star / D(132))) / D(11)).exp())
print(f"  Part (i) p >= 13 (from 23.792):  log10(y^p) <= {log10_p13_disp:.6f} < 57.31, y <= {y_max_13} (exact: {y_max_13_exact}), p <= {p_max_cor2} (max prime 113)")
print(f"  Part (i) p = 11  (from 23.792):  log10(y^11) <= {log10_p11_disp:.6f} < 69.65, y <= {y_max_11} (exact: {y_max_11_exact})")
# Verify y^p < 10^20 lies strictly inside searched range
assert int((D(20) * ln10 / D(11)).exp()) == 65 < y_max_11
assert int((D(20) * ln10 / D(13)).exp()) == 34 < y_max_13
assert int((D(20) * ln10) / ln3) == 41 < 113

# Part (ii): x^2 + D_0 = y^p, p >= 8, A = |y|^p > 10^20 * |D_0|^2
denom_8 = A_star - R_star / D(24)
assert denom_8 > D("0.004626")
# k=2 absorption at A >= 10^20 D^2:
# 4 s_* (10^20 D)^{-1/12} (log 2 + 20 log 10 + 2 log D), decreasing in D >= 1 since 20 log 10 + log 2 > 24
assert D(20) * ln10 + ln2 > D(24)
k2_abs_part2 = D(4) * s_star * (D("1e20") ** (D(-1) / D(12))) * (ln2 + D(20) * ln10)
assert k2_abs_part2 < D("4.652") < R_star * ln12
# Stability at A >= 10^20 D^2 >= 10^20, D/A <= 10^-20, K = log 12:
stab_part2_margin = stab_slope * (D(20) * ln10) + (D(1) - D("1e-20")).ln() - ln12 - T_rat_const
assert stab_part2_margin > D("28.88")
# Error terms: -Y_* log(1 - 10^-20) + R_* log(1 + 10^{-20/6})
err_1e20 = -Y_star * (D(1) - D("1e-20")).ln() + R_star * (D(1) + (D("1e20") ** (D(-1) / D(6)))).ln()
assert err_1e20 < D("0.00196") < D("0.002")
cor2_p2_num = C0 + L23_gen + D("0.002")
cor2_p2_c0 = cor2_p2_num / denom_8
cor2_p2_c1 = R_star / denom_8
assert cor2_p2_c0 < D("6093")
assert cor2_p2_c1 < D("912")
print(f"  Part (ii) k=2 absorption max    = {k2_abs_part2:.6f} < R_* log 12 = {R_star * ln12:.6f}")
print(f"  Part (ii) stability margin      = +{stab_part2_margin:.6f}")
print(f"  Part (ii) err(10^20)            = {err_1e20:.6f} < 0.002")
print(f"  Part (ii) log(|y|^p) <= {cor2_p2_c0:.4f} + {cor2_p2_c1:.4f} log rad_{{>3}}(D_0)  (displayed: 6093 + 912 log rad_{{>3}}(D_0))")

# =============================================================================
# 4. Corollary 5.1: Generalized Pillai a x^n - b y^m = c
# =============================================================================
print("\n=== COROLLARY 5.1: GENERALIZED PILLAI ===")
# Case 2 & Case 3 consolidated threshold A >= 10^20 (bc)^2 (resp. A' >= 10^20 (ac)^2)
# k=2 absorption (Case 2: log A; Case 3: log(2A)):
k2_abs_case2 = D(4) * s_star * (D("1e20") ** (D(-1) / D(12))) * (D(20) * ln10)
k2_abs_case3 = k2_abs_part2
assert k2_abs_case2 < D("4.583") < R_star * ln12
assert k2_abs_case3 < D("4.652") < R_star * ln12
# Stability margin: (1 - s_*/6)(20 log 10 + 2 log u) + log(1 - 10^-20) - log u - log 24 - T_rat_const
# Coefficient of log u is 2*(1 - s_*/6) - 1 = 1 - s_*/3 > 0.615
pillai_u_slope = D(1) - s_star / D(3)
assert pillai_u_slope > D("0.615")
pillai_stab_base = stab_slope * (D(20) * ln10) + (D(1) - D("1e-20")).ln() - ln24 - T_rat_const
assert pillai_stab_base > D("28.193")
# Final explicit coefficients
pillai_c0 = cor2_p2_num / denom_8
pillai_cY = Y_star / denom_8
pillai_cR = R_star / denom_8
assert pillai_c0 < D("6093")
assert pillai_cY < D("191")
assert pillai_cR < D("912")
print(f"  Case 2 k=2 max = {k2_abs_case2:.6f}, Case 3 k=2 max = {k2_abs_case3:.6f} < {R_star*ln12:.6f}")
print(f"  Stability margin >= {pillai_stab_base:.6f} + {pillai_u_slope:.6f} log(bc) (Case 2; ac for Case 3)")
print(f"  Bound: log A <= {pillai_c0:.4f} + {pillai_cY:.4f} log rad_{{>3}}(bc) + {pillai_cR:.4f} log rad_{{>3}}(ac)")
print(f"  Displayed integer upper bounds: 6093 + 191 log rad_{{>3}}(bc) + 912 log rad_{{>3}}(ac)")

# =============================================================================
# 5. Corollary 6.1: Exponent-2 Fermat-Catalan A + D = z^2 (p-full, q-full)
# =============================================================================
print("\n=== COROLLARY 6.1: EXPONENT-2 FERMAT-CATALAN ===")
def rho(m):
    m = D(m)
    return max(D(0), D(1) - m / D(12)) / m

# Verify rho_7 > A_*/R_*, so rho_p + rho_q < A_*/R_* automatically forces p, q >= 8
assert rho(7) > A_over_R
assert rho(8) < A_over_R
assert rho(10) + rho(10) < A_over_R
assert rho(9) + rho(11) < A_over_R
assert rho(8) + rho(12) < A_over_R
assert rho(9) + rho(10) > A_over_R
assert rho(8) + rho(11) > A_over_R

# Stability at A >= 10^20 (B = z^2 square => S_act >= log B - log 3 - 2 log 2 > log A - log 12)
fc_stab_margin = stab_slope * (D(20) * ln10) - ln12 - T_rat_const
assert fc_stab_margin > D("28.887")
print(f"  Stability margin at A = 10^20 (using B = z^2, K = log 12): +{fc_stab_margin:.6f}")

# RHS using L_{2,3}^{sq} (valid since B = z^2 forces m_3 != 1 and m_2 != 1, 3, and p,q >= 8 forces Delta_3 <= 5/6 < 1)
fc_rhs = C0 + R_star * ln2 + L23_sq
assert fc_rhs < D("28.1793")
print(f"  RHS = C_0 + R_* log 2 + L_{{2,3}}^{{sq}} = {fc_rhs:.6f} < 28.1793")

fc_cases = [
    (12, 12, D("68.1743"), 69),
    (10, 10, D("308.0788"), 309),
    (9, 11, D("391.9844"), 392),
    (8, 12, D("2645.5683"), 2646),
]
for p, q, disp_ub, exp_ceil in fc_cases:
    rate = A_star - R_star * (rho(p) + rho(q))
    log10_z2_exact = (fc_rhs / rate + ln2) / ln10
    log10_z2_disp = (D("28.1793") / rate + ln2) / ln10
    assert log10_z2_exact < log10_z2_disp < disp_ub < D(exp_ceil)
    assert log10_z2_disp > D(exp_ceil - 1)
    print(f"  (p, q) >= ({p:2d}, {q:2d}): rate = {rate:.8f}, log10(z^2) from 28.1793 = {log10_z2_disp:.5f} < {disp_ub} < {exp_ceil}")

# =============================================================================
# 6. Corollary 7.1: Leyland Perfect Powers x^y + y^x = z^r (1 < x < y, r >= 2)
# =============================================================================
print("\n=== COROLLARY 7.1: LEYLAND PERFECT POWERS ===")
# Box B := {2 <= x <= 11, y <= 550} U {12 <= x < y <= 400}
# (Using y <= 550 for x <= 11 gives a wide +32.97 margin in log A at x = 2, y = 551!)
C_rat_over_A = C_rat / A_star
R_over_A = R_star / A_star
assert D("172.523") < C_rat_over_A < D("172.524")
assert D("23.384") < R_over_A < D("23.3843")

# Stability requirement: log A > (log 24 + T_rat_const + log d) / stab_slope
ley_stab_c0 = (ln24 + T_rat_const) / stab_slope
ley_stab_c1 = D(1) / stab_slope
assert ley_stab_c0 < D("11.139") < C_rat_over_A
assert ley_stab_c1 < D("1.239") < R_over_A
print(f"  Stability requires log A > {ley_stab_c0:.4f} + {ley_stab_c1:.4f} log d (strictly implied by {C_rat_over_A:.4f} + {R_over_A:.4f} log d)")

# Regime 1: 2 <= x <= 11, y >= 551
# Check monotonicity in y for y >= 551:
# f_x(y) = y log x - x log y - C_rat/A_* - (R_*/A_*)(log y + log x)
# f'_x(y) = log x - (x + R_*/A_*)/y > 0 whenever y > (x + R_*/A_*)/log x
for x in range(2, 12):
    dx = D(x)
    y_crit = (dx + R_over_A) / dx.ln()
    assert y_crit < D("36.63") < D(551)
    y0 = D(551)
    margin = y0 * dx.ln() - dx * y0.ln() - C_rat_over_A - R_over_A * (y0.ln() + dx.ln())
    assert margin > D("32.9738")
    if x in (2, 3, 11):
        print(f"  Regime 1 (x={x:2d}, y=551): margin = +{margin:.5f} (monotone for y > {y_crit:.4f})")

# Regime 1 k=2 off-diagonal bound: min log(A/D) at (2, 551), max (x log y)/(y log x) at (11, 551)
min_log_AD_r1 = D(551) * ln2 - D(2) * D(551).ln()
assert min_log_AD_r1 > D("369.3")
max_ratio_r1 = max((D(x) * D(551).ln()) / (D(551) * D(x).ln()) for x in range(2, 12))
assert max_ratio_r1 == (D(11) * D(551).ln()) / (D(551) * D(11).ln())
assert max_ratio_r1 < D("0.05255") < D("0.06")
# For every 2 <= x <= 11 and y >= 551, y log x <= log(A/D) / 0.94 and log(A/D) >= min_log_AD_r1
t_r1 = min_log_AD_r1
k2_r1_max = D(4) * s_star * (-t_r1 / D(12)).exp() * (t_r1 / D("0.94") + ln2)
assert k2_r1_max < D("7.84e-11") < R_star * ln12
print(f"  Regime 1 k=2: min log(A/D) = {min_log_AD_r1:.4f}, max (x log y)/(y log x) = {max_ratio_r1:.6f} < 0.06, off-diag <= {k2_r1_max:.3e} << {R_star*ln12:.4f}")

# Regime 2: 12 <= x < y, y >= 401
# Subcase (b) of k=2: d <= 80 => dv >= 2^v => 80 v >= 2^v => v <= 9
assert 80 * 9 >= 2**9
assert 80 * 10 < 2**10

# Exhaustive sign-safe check of ALL (u, v, d) with 1 <= u < v <= 9, gcd(u, v) = 1, 1 <= d <= 80, y = dv > 400, x = du >= 12
def factorize(n):
    fac = {}
    p = 2
    while p * p <= n:
        while n % p == 0:
            fac[p] = fac.get(p, 0) + 1
            n //= p
        p += 1
    if n > 1:
        fac[n] = fac.get(n, 0) + 1
    return fac

def is_k2_leyland(x, y):
    # z^{12} = -A/D = -(x^y / y^x). k=2 iff v_2(A/D) % 12 == 6, v_3(A/D) % 6 == 0, v_p(A/D) % 12 == 0 for p > 3
    # Python's % always returns non-negative residue in {0, ..., m-1} even for negative valuations!
    fx = factorize(x)
    fy = factorize(y)
    primes = set(fx.keys()) | set(fy.keys())
    v2 = y * fx.get(2, 0) - x * fy.get(2, 0)
    if v2 % 12 != 6:
        return False
    v3 = y * fx.get(3, 0) - x * fy.get(3, 0)
    if v3 % 6 != 0:
        return False
    for p in primes:
        if p > 3:
            vp = y * fx.get(p, 0) - x * fy.get(p, 0)
            if vp % 12 != 0:
                return False
    return True

k2_hits_d80 = []
for v in range(2, 10):
    for u in range(1, v):
        if math.gcd(u, v) != 1:
            continue
        for d in range(1, 81):
            x, y = d * u, d * v
            if x >= 12 and y > 400:
                if is_k2_leyland(x, y):
                    k2_hits_d80.append((x, y))

assert k2_hits_d80 == [(216, 486)]
# Check off-diagonal for (216, 486)
log_AD_216 = D(486) * D(216).ln() - D(216) * D(486).ln()
k2_216 = D(4) * s_star * (-log_AD_216 / D(12)).exp() * (D(486) * D(216).ln() + ln2)
assert log_AD_216 > D("1276")
assert k2_216 < D("1e-42") < R_star * ln12
print(f"  Regime 2 k=2 Subcase (b), d <= 80: unique hit = {k2_hits_d80}, log(A/D) = {log_AD_216:.2f}, off-diag = {k2_216:.3e}")

# Regime 2 Subcase (b), d >= 81:
# Branch 1: v >= 2u => y >= 2x, x >= d >= 81
# Ratio (y log x - x log y)/(y log x) = 1 - (x/y)(log y / log x) >= 1 - (1/2)(1 + log 2 / log 81)
ratio_d81 = D(1) - (D(1) / D(2)) * (D(1) + ln2 / D(81).ln())
assert ratio_d81 > D("0.421")
# Minimum log(A/D) when x >= 81, y >= 2x: 162 log 81 - 81 log 162
min_AD_b1 = D(162) * D(81).ln() - D(81) * D(162).ln()
assert min_AD_b1 > D("299")
k2_b1 = D(4) * s_star * (-min_AD_b1 / D(12)).exp() * (min_AD_b1 / D("0.42") + ln2)
assert k2_b1 < D("1e-7") < R_star * ln12

# Branch 2: v < 2u => u >= 2 (since 1 <= u < v < 2u), so x = du >= 2d >= 162, and dv >= 2^v => v <= log_2(2x)
# log(A/D) > d(log x - 1), log(2A) <= y log x + log 2 <= d log_2(2x) log x + log 2
# Since x >= 162 and d >= 81, (x/e)^{-d/12} * (d log_2(2x) log x + log 2) is strictly decreasing in d >= 81 and x >= 162!
x0_b2 = D(162)
d0_b2 = D(81)
log_AD_b2 = d0_b2 * (x0_b2.ln() - D(1))
assert log_AD_b2 > D("331") > k2_thresh.ln()
v_ub_b2 = (D(2) * x0_b2).ln() / ln2
k2_b2 = D(4) * s_star * (-log_AD_b2 / D(12)).exp() * (d0_b2 * v_ub_b2 * x0_b2.ln() + ln2)
assert k2_b2 < D("2e-8") < R_star * ln12
print(f"  Regime 2 k=2 Subcase (b), d >= 81: v>=2u ratio={ratio_d81:.4f}, off-diag<{k2_b1:.3e}; v<2u (x>=162) off-diag<{k2_b2:.3e}")

# Regime 2 analytic contradictions:
# Branch A: d >= 82: d(log d - 1) > C_rat/A_* + (R_*/A_*) log d
# Derivative of h(d) = d(log d - 1) - (R_*/A_*) log d is log d - (R_*/A_*)/d > 0 for d >= 11 (negative at d = 10!)
assert D(10).ln() - R_over_A / D(10) < D(0)
assert D(11).ln() - R_over_A / D(11) > D(0)
ley_d82 = D(82) * (D(82).ln() - D(1)) - (C_rat_over_A + R_over_A * D(82).ln())
ley_d81 = D(81) * (D(81).ln() - D(1)) - (C_rat_over_A + R_over_A * D(81).ln())
assert ley_d81 < D(0) < ley_d82
assert ley_d82 > D("3.7801")
# Branch B: 1 <= d <= 81, u >= 2: y log 2 >= 401 log 2 > C_rat/A_* + (R_*/A_*) log 81
ley_u2 = D(401) * ln2 - (C_rat_over_A + R_over_A * D(81).ln())
assert ley_u2 > D("2.668")
# Branch C: 12 <= d <= 81, u = 1 (x = d, y = dv >= 401):
# log(A/D) = d((v - 1) log d - log v), increasing in v >= 2, and v >= ceil(401/d)
min_u1_margin = D("1e9")
for d_val in range(12, 82):
    v_min = (401 + d_val - 1) // d_val
    dd, dv = D(d_val), D(v_min)
    m_val = dd * ((dv - D(1)) * dd.ln() - dv.ln()) - (C_rat_over_A + R_over_A * dd.ln())
    if m_val < min_u1_margin:
        min_u1_margin = m_val
assert min_u1_margin > D("711")
print(f"  Regime 2 margins: d=82 -> +{ley_d82:.4f} (d=81: {ley_d81:.4f}); d<=81,u>=2 -> +{ley_u2:.4f}; 12<=d<=81,u=1 -> +{min_u1_margin:.2f}")

# =============================================================================
# 7. Corollary 8.1: Cullen and Woodall Numbers C_n = n*2^n + 1, W_n = n*2^n - 1
# =============================================================================
print("\n=== COROLLARY 8.1: CULLEN AND WOODALL ===")
# Stability for n >= 24: S_act >= log(n*2^n - 1) - log 3
A_24 = D(24) * (D(2) ** 24)
cw_stab_24 = stab_slope * A_24.ln() + (D(1) - D(1) / A_24).ln() - ln3 - T_rat_const
assert cw_stab_24 > D("9.08")
print(f"  Stability at n = 24: margin = +{cw_stab_24:.4f}")

# Sharper uniform accounting for n >= 300:
# Lambda_2 = 0 (since n + v_2(n) >= 24),
# Lambda_3 + R_* Delta_12(n) <= R_* log 3 + (11/12) R_* log n (for both 3 | n and 3 \nmid n!)
# Verify k=2 absorption & error terms for n >= 300:
A_300 = D(300) * (D(2) ** 300)
k2_cw_300 = D(4) * s_star * (A_300 ** (D(-1) / D(12))) * (A_300 + D(1)).ln()
err_cw_300 = -Y_star * (D(1) - D(1) / A_300).ln() + R_star * (D(1) + A_300 ** (D(-1) / D(6))).ln()
assert k2_cw_300 < D("1e-4") < R_star * ln12
assert err_cw_300 < D("1e-14") < D("0.001")

# Displayed uniform inequality for n >= 300:
# A_* n log 2 - ((11/12) R_* - A_*) log n <= C_0 + R_* log 3 + 0.001
cw_coeff_logn = (D(11) / D(12)) * R_star - A_star
cw_rhs_disp = C0 + R_star * ln3 + D("0.001")
# Derivative g'(n) = A_* log 2 - cw_coeff_logn / n > 0 for n > cw_coeff_logn / (A_* log 2)
cw_n_mono = cw_coeff_logn / (A_star * ln2)
assert D("29.482") < cw_n_mono < D("29.483") < D(30)

def cw_margin(n):
    dn = D(n)
    return A_star * dn * ln2 - cw_coeff_logn * dn.ln() - cw_rhs_disp

assert cw_margin(315) < D(0) < cw_margin(316)
print(f"  Uniform sharper cutoff: monotone for n >= 30 (crit {cw_n_mono:.2f})")
print(f"  RHS = C_0 + R_* log 3 + 0.001 = {cw_rhs_disp:.6f}")
print(f"  Margin at n = 315: {cw_margin(315):+.6f}")
print(f"  Margin at n = 316: {cw_margin(316):+.6f}")
print(f"  Margin at n = 317: {cw_margin(317):+.6f}")

# Exact per-n evaluation of Proposition 3.1 for 24 <= n <= 315 (both C_n and W_n)
def exact_cw_excluded(n, eps):
    """Return True if Proposition 3.1 + exact Delta_12(n*2^n) rules out powerful B = n*2^n - eps."""
    # eps = -1 => C_n; eps = +1 => W_n
    A_val = D(n) * (D(2) ** n)
    logA = A_val.ln()
    B_val = A_val - D(eps)
    logB = B_val.ln()
    # Stability holds for all n >= 24 (verified above)
    fac = factorize(n)
    # Check k = 2: n*2^n with eps
    v2 = n + fac.get(2, 0)
    v3 = fac.get(3, 0)
    is_k2 = (v2 % 12 == (0 if eps == 1 else 6)) and (v3 % 6 == 0) and all(
        e % 12 == 0 for p, e in fac.items() if p > 3
    )
    if is_k2:
        if A_val < k2_thresh:
            return False
        M = A_val ** (D(1) / D(12))
        off_diag = D(4) * s_star / (M + D(1) / M) * logB - R_star * ln12
    else:
        off_diag = D(0)
    # Exact Delta_12(n) for p > 3
    d12 = sum(max(D(0), D(1) - D(e) / D(12)) * D(p).ln() for p, e in fac.items() if p > 3)
    # Exact Lambda_2 (v2 >= 24 => 0)
    lam2 = max(D(0), D(2) - D(v2) / D(12)) * R_star * ln2
    # Exact Lambda_3
    B_int = n * (1 << n) - eps
    if v3 > 0:
        lam3 = max(D(0), D(3) / D(2) - D(v3) / D(12)) * R_star * ln3
    elif B_int % 3 == 0:
        # B powerful => 3^2 | B => active shortfall <= Y_* log 3
        lam3 = Y_star * ln3
    else:
        lam3 = R_star * ln3
    lhs = A_star * logA + Y_star * (logB - logA) - R_star * d12
    rhs = C0 + R_star * (D(1) + A_val ** (D(-1) / D(6))).ln() + lam2 + lam3 + off_diag
    return lhs > rhs

max_not_excl_C = max(n for n in range(24, 316) if not exact_cw_excluded(n, -1))
max_not_excl_W = max(n for n in range(24, 316) if not exact_cw_excluded(n, +1))
assert max_not_excl_C == 311
assert max_not_excl_W == 313
print(f"  Exact per-n largest unexcluded index: C_n -> n = {max_not_excl_C}, W_n -> n = {max_not_excl_W}")

print("\nALL 55-DIGIT ASSERTIONS PASSED.")
