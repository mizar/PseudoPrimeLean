from fractions import Fraction as F
from math import factorial, isqrt, prod

if not __debug__:
    raise SystemExit("Run without -O to enable the checks.")

PRIMES = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43]

def v2(x):
    assert x > 0
    return (x & -x).bit_length() - 1

def mr_pass(n, a):
    s = v2(n - 1)
    d = (n - 1) >> s
    x = pow(a, d, n)
    if s == 0:
        return x == 1
    if x in (1, n - 1):
        return True
    for _ in range(s - 1):
        x = x * x % n
        if x == n - 1:
            return True
    return False

def prime_trial(p):
    if p < 2:
        return False
    if p % 2 == 0:
        return p == 2
    return all(p % d for d in range(3, isqrt(p) + 1, 2))

def first_prime_witness(n):
    return next(p for p in PRIMES if not mr_pass(n, p))

assert mr_pass(2, 1) and not mr_pass(2, 2)
assert mr_pass(4, 1) and not mr_pass(4, 3)
assert PRIMES == [a for a in range(2, 44) if prime_trial(a)]

# (published M_k, prime factors, first failing prime base)
threshold_rows = [
    (2047, [23, 89], 3),
    (1373653, [829, 1657], 5),
    (25326001, [2251, 11251], 7),
    (3215031751, [151, 751, 28351], 11),
    (2152302898747, [6763, 10627, 29947], 13),
    (3474749660383, [1303, 16927, 157543], 17),
    (341550071728321, [10670053, 32010157], 23),
    (341550071728321, [10670053, 32010157], 23),
    (3825123056546413051, [149491, 747451, 34233211], 37),
    (3825123056546413051, [149491, 747451, 34233211], 37),
    (3825123056546413051, [149491, 747451, 34233211], 37),
    (318665857834031151167461, [399165290221, 798330580441], 41),
    (3317044064679887385961981, [1287836182261, 2575672364521], 43),
]

assert len(threshold_rows) == 13
assert 2**81 < threshold_rows[-1][0] < 2**82
for k, (n, factors, expected_witness) in enumerate(threshold_rows, 1):
    assert len(factors) == len(set(factors)) in (2, 3)
    assert prod(factors) == n
    assert all(prime_trial(p) for p in factors)
    assert all(mr_pass(n, p) for p in PRIMES[:k])
    assert first_prime_witness(n) == expected_witness
    if len(factors) == 3:
        assert all((n - 1) % (p - 1) == 0 for p in factors)
        assert {v2(p - 1) for p in factors} == {1}

# (initial A382791 term, prime factors, common valuation, first witness)
uniform_rows = [
    (8911, [7, 19, 67], 1, 2),
    (29341, [13, 37, 61], 2, 3),
    (314821, [13, 61, 397], 2, 3),
    (410041, [41, 73, 137], 3, 2),
    (1024651, [19, 199, 271], 1, 2),
    (1152271, [43, 127, 211], 1, 2),
    (5481451, [31, 151, 1171], 1, 2),
    (10267951, [67, 331, 463], 1, 2),
    (14913991, [43, 127, 2731], 1, 2),
    (15247621, [61, 181, 1381], 2, 3),
]

assert len(uniform_rows) == 10
for n, factors, t, expected_witness in uniform_rows:
    assert len(factors) == len(set(factors)) == 3
    assert all(prime_trial(p) for p in factors)
    assert prod(factors) == n
    assert all((n - 1) % (p - 1) == 0 for p in factors)
    assert all(v2(p - 1) == t for p in factors)
    assert v2(n - 1) == t
    assert first_prime_witness(n) == expected_witness

# Agreement of the three local signs need not imply a pass.
for n, factors, signs, base in (
    (8911, [7, 19, 67], [1, -1, -1], 2),
    (29341, [13, 37, 61], [1, 1, 1], 3),
):
    for p, sign in zip(factors, signs):
        assert pow(base, (p-1)//2, p) == sign % p
    assert not mr_pass(n, base)
assert pow(2, 4455, 8911) == 6364
assert pow(3, 7335, 29341) == 22569
assert pow(3, 14670, 29341) == 1

# Rational comparisons used in the finite-range corollary.
e_upper = sum((F(1, factorial(j)) for j in range(7)), F(0))
e_upper += F(8, 7 * factorial(7))
assert e_upper == F(31967, 11760) < F(68, 25)
assert F(68, 25)**17 < threshold_rows[2][0]
assert F(68, 25)**44 < 2**64 < threshold_rows[11][0]
assert 5 < F(4, 25)*8**2
assert 41 < F(4, 25)*17**2
if __name__ == "__main__":
    print("OK: 13 threshold rows and 10 uniform triples")
    print("M_13: first 13 primes pass, base 43 rejects")
