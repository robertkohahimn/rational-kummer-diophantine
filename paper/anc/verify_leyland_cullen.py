#!/usr/bin/env python3
"""
Exhaustive exact integer verifications for Corollaries 7.1 and 8.1:

1. Corollary 7.1 (Leyland perfect powers x^y + y^x = z^r, 1 < x < y, r >= 2):
   Checks EVERY pair in the finite box
     B = {2 <= x <= 11, x < y <= 550} U {12 <= x < y <= 400}
   (80,901 pairs) using exact integer perfect-power detection.

2. Corollary 8.1(ii) (Cullen and Woodall perfect powers n*2^n +- 1 = m^r, r >= 2):
   Checks EVERY 1 <= n <= 400 (exceeding the certified cutoff n >= 316).

Uses ONLY exact integer arithmetic:
  - exact small-prime valuation gcd filter (if q^e || N, then r | e),
  - exact Euler/Fermat p-th power residue filters (if N = m^p and q = k*p + 1
    is prime with q \nmid N, then N^((q-1)/p) == 1 (mod q)),
  - exact Newton integer p-th root verification for any surviving candidate.
Zero third-party dependencies.
"""

import math
import time


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def iroot(n: int, k: int) -> int:
    """Exact floor(n^(1/k)) for integers n >= 0, k >= 2."""
    if n < 2:
        return n
    if k == 2:
        return math.isqrt(n)
    bits = n.bit_length()
    x = 1 << ((bits + k - 1) // k)
    while True:
        x_next = ((k - 1) * x + n // pow(x, k - 1)) // k
        if x_next >= x:
            return x
        x = x_next


# Precompute odd primes up to 700 (sufficient since max bit_length ~ 3500, log2(53) > 5.72 => max p <= 615)
ODD_PRIMES = [p for p in range(3, 700) if is_prime(p)]

# For each odd prime p, precompute two primes q_1, q_2 == 1 (mod p) for exact p-th power residue rejection
POWER_MODS = {}
for p in ODD_PRIMES:
    mods = []
    q = 2 * p + 1
    while len(mods) < 2:
        if is_prime(q):
            mods.append((q, (q - 1) // p))
        q += 2 * p
    POWER_MODS[p] = mods

TRIAL_PRIMES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47)
LOG2_53 = math.log2(53)


def odd_prime_divisors(n: int):
    """Exact list of all distinct odd prime factors of a positive integer n."""
    res = []
    while (n & 1) == 0:
        n >>= 1
    d = 3
    while d * d <= n:
        if n % d == 0:
            res.append(d)
            while n % d == 0:
                n //= d
        d += 2
    if n > 1:
        res.append(n)
    return res


def is_perfect_power_exact(N: int):
    """
    Exact perfect-power test for integers N >= 0.
    Returns (m, r) with m^r == N and r >= 2 prime if N is a perfect power, else None.
    Sound for arbitrary N (handles arbitrarily large valuation gcds g > 0).
    """
    if N < 2:
        return (N, 2)
    # 1. Exact square test
    s = math.isqrt(N)
    if s * s == N:
        return (s, 2)
    # 2. Exact small-prime valuation gcd filter: if q^e || N then any valid r divides e
    g = 0
    for q in TRIAL_PRIMES:
        if N % q == 0:
            e = 0
            tmp = N
            while tmp % q == 0:
                tmp //= q
                e += 1
            g = math.gcd(g, e)
            if g == 1:
                return None
    if g > 0:
        # Exact factorization of g (covers ALL odd prime divisors of g, regardless of size!)
        cand_primes = odd_prime_divisors(g)
    else:
        # No prime <= 47 divides N => any base m >= 53 => p <= log_{53}(N)
        max_p = int(N.bit_length() / LOG2_53) + 1
        assert max_p < 700, f"Increase ODD_PRIMES bound beyond {max_p}"
        cand_primes = [p for p in ODD_PRIMES if p <= max_p]
    # 3. Exact Fermat p-th power residue test + exact Newton iroot fallback
    for p in cand_primes:
        possible = True
        if p in POWER_MODS:
            for q, exp in POWER_MODS[p]:
                rem = N % q
                if rem != 0 and pow(rem, exp, q) != 1:
                    possible = False
                    break
        if possible:
            r = iroot(N, p)
            if pow(r, p) == N:
                return (r, p)
    return None

# Self-test: verify soundness on high prime-power exponent > 700
assert is_perfect_power_exact(1 << 701) == (2, 701)


# =============================================================================
# Part 1: Leyland perfect powers in B = {2<=x<=11, x<y<=550} U {12<=x<y<=400}
# =============================================================================
t0 = time.perf_counter()
leyland_hits = []
count = 0

for x in range(2, 12):
    for y in range(x + 1, 551):
        val = pow(x, y) + pow(y, x)
        res = is_perfect_power_exact(val)
        if res is not None:
            leyland_hits.append((x, y, res))
        count += 1

for x in range(12, 400):
    for y in range(x + 1, 401):
        val = pow(x, y) + pow(y, x)
        res = is_perfect_power_exact(val)
        if res is not None:
            leyland_hits.append((x, y, res))
        count += 1

t1 = time.perf_counter()
print("=== COROLLARY 7.1: LEYLAND BOX VERIFICATION ===")
print(f"  Checked {count:,d} pairs in {t1 - t0:.2f} s.")
print(f"  Perfect powers found: {leyland_hits}")
assert count == sum(550 - x for x in range(2, 12)) + (389 * 388) // 2
assert count == 80901
assert leyland_hits == [(2, 4, (2, 5)), (2, 6, (10, 2))]

# =============================================================================
# Part 2: Cullen & Woodall perfect powers for 1 <= n <= 400
# =============================================================================
t2 = time.perf_counter()
cullen_hits = []
woodall_hits = []
for n in range(1, 401):
    cn = (n << n) + 1
    wn = (n << n) - 1
    rc = is_perfect_power_exact(cn)
    rw = is_perfect_power_exact(wn)
    if rc is not None:
        cullen_hits.append((n, rc))
    if rw is not None:
        woodall_hits.append((n, rw))
t3 = time.perf_counter()

print("\n=== COROLLARY 8.1(ii): CULLEN & WOODALL PERFECT POWERS (1 <= n <= 400) ===")
print(f"  Checked n = 1..400 in {t3 - t2:.2f} s.")
print(f"  Cullen perfect powers:  {cullen_hits}")
print(f"  Woodall perfect powers: {woodall_hits}")
assert cullen_hits == [(2, (3, 2)), (3, (5, 2))]
assert woodall_hits == [(1, (1, 2))]
print("\nALL EXHAUSTIVE FINITE VERIFICATIONS PASSED.")
