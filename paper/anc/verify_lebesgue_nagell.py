#!/usr/bin/env python3
"""
Exhaustive exact integer verification for Corollary 4.1(i) (Lebesgue-Nagell):

  x^2 - 2 = y^p,  p prime with 11 <= p <= 127 (covering all primes <= 113 and beyond),

checking every odd positive integer 3 <= y <= y_max(p) + 1, where y_max(p) is
derived from the certified displayed bound (23.792) in Section 4 of the paper:
  - p = 11:   y^11 <= exp(23.792 / (A_* - R_*/132)) => y <= 2,143,966
  - p >= 13:  y^p  <= exp(23.792 / A_*)             => y <= floor(exp(131.95162 / p))

Also checks y in {-1, 1} directly (odd y <= -3 gives y^p + 2 < 0, impossible).
Uses exact Python integer arithmetic (math.isqrt). Zero third-party dependencies.
"""

from decimal import Decimal, getcontext
import math
import time

getcontext().prec = 55
D = Decimal

b_star = D(1) + (D(5) / D(8)).sqrt()
R_star = D(8) * b_star / D(3) - D(1) / b_star
Y_star = D(2) - D(2) / b_star
A_star = Y_star - R_star / D(6)

RHS_DISP = D("23.792")
primes = [p for p in range(11, 128) if all(p % d != 0 for d in range(2, int(p**0.5) + 1))]
assert primes[-1] == 127

t0 = time.perf_counter()
total_checked = 0
solutions = []

for p in primes:
    rho_p = (D(1) / D(132)) if p == 11 else D(0)
    log_yp_max = RHS_DISP / (A_star - R_star * rho_p)
    y_max = int((log_yp_max / D(p)).exp()) + 1  # +1 safety margin
    # Check y = -1 and y = 1
    for y in (-1, 1):
        val = pow(y, p) + 2
        if val >= 0:
            s = math.isqrt(val)
            if s * s == val:
                solutions.append((s, y, p))
    # Check all odd 3 <= y <= y_max
    for y in range(3, y_max + 1, 2):
        val = pow(y, p) + 2
        # Quick mod 8 / mod 9 / mod 5 / mod 7 quadratic residue filter?
        # Even simpler: math.isqrt in CPython is C-speed Karatsuba sqrt!
        s = math.isqrt(val)
        if s * s == val:
            solutions.append((s, y, p))
        total_checked += 1
    if p in (11, 13, 17, 19, 113, 127):
        print(f"  p = {p:3d}: checked odd y in [3, {y_max:>9,d}]")

elapsed = time.perf_counter() - t0
print(f"\nChecked {total_checked:,d} odd (y, p) pairs with y >= 3 across {len(primes)} primes (11 <= p <= 127) in {elapsed:.2f} s.")
print(f"Solutions found (x >= 0): {solutions}")
assert all(y == -1 and x == 1 for (x, y, _p) in solutions)
assert len(solutions) == len(primes)
print("VERIFIED: Only trivial solutions (x, y) = (+-1, -1) exist for all primes 11 <= p <= 127 up to y_max(p).")
