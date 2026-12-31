"""Reproduce the paper's numerical comparisons with Python 3.9+ and exact arithmetic.

These checks reproduce arithmetic consequences of the analytic estimates and
test small odd inputs against a sieve. They do not prove the estimates or run Lean.
"""

import argparse
import csv
import json
import re
import runpy
import subprocess
import sys
from fractions import Fraction as F
from functools import lru_cache
from math import comb, factorial, gcd, isqrt, lcm, prod
from pathlib import Path

if not __debug__:
    raise SystemExit("Run without -O so that all checks execute.")

bounds = json.loads(Path(__file__).with_name("shared").joinpath("bounds.json").read_text("utf-8"))
norm = F(10937248049524429650639079311813681, 5120000000000000000000000000000000)
kappa0 = F("1.2828550359318288975508")
kappa = F("1.28285503593182889755")  # rounded down
pi_lo, pi_hi = F("3.14159265358979323846"), F("3.14159265358979323847")


def check_pi():
    """Enclose pi by Machin's identity and the alternating arctangent series."""
    def arctan(q):
        x = F(1, q)
        lo = sum((-1)**j * x**(2*j+1) / (2*j+1) for j in range(16))
        return lo, lo + x**33/33

    a0, a1 = arctan(5)
    b0, b1 = arctan(239)
    assert pi_lo < 16*a0 - 4*b1 < 16*a1 - 4*b0 < pi_hi


def log_small(x, terms=32):
    """Sum 2 atanh(z) on [1,2] with a geometric remainder."""
    assert 1 <= x <= 2 and terms > 0
    z = (F(x) - 1) / (x + 1)
    r = 2*terms + 1
    # Horner recurrence for 1/j + z^2 * num/den, with a single reduction.
    a, b = z.numerator**2, z.denominator**2
    num, den = 0, 1
    for j in range(r-2, 0, -2):
        num, den = b*den + j*a*num, j*b*den
    lower = 2*z*F(num, den)
    return lower, lower + 2 * z**r / (r * (1 - z*z))


log2 = log_small(F(2))


def log_interval(x):
    """Enclose log(x) on a decimal grid, with outward rounding."""
    x = F(x)
    assert x >= 1
    k = x.numerator.bit_length() - x.denominator.bit_length()
    if x < 2**k:
        k -= 1
    lo, hi = log_small(x / 2**k)
    scale = 10**20
    return (F((lo + k*log2[0])*scale // 1, scale),
            F(-((-(hi + k*log2[1])*scale) // 1), scale))


def coefficients(f):
    """Recover the coefficients of a known quadratic in descending order."""
    even = (f(1) + f(-1)) / 2
    return even - f(0), f(1) - even, f(0)


def check_chebyshev():
    check_pi()
    v0, v1 = log_interval(223)
    w0, w1 = log_interval(v0)[0], log_interval(v1)[1]
    p0, p1 = log_interval(lcm(*range(1, 223)))
    s = isqrt(223 * 10**40)
    s0, s1 = F(s, 10**20), F(s + 1, 10**20)
    assert s0*s0 <= 223 < s1*s1 and p1 < 223 and w1 < v0
    d0 = v0*(v0-w1)/(8*pi_hi) - (223-p0)/s0
    d1 = v1*(v1-w0)/(8*pi_lo) - (223-p1)/s1
    assert F("0.029968392493") < d0 <= d1 < F("0.029968392495")
    b0, b1 = 3*w0 - 8*pi_hi*d1/v0, 3*w1 - 8*pi_lo*d0/v1
    assert F("4.9238") < b0 <= b1 < F("4.924")
    assert b1 - 3*log_interval(log_interval(101)[0])[0] - 3 < 0
    assert F(35, 1000) == F("0.035") and F(37, 4) == F("9.25")


def check_library_gap():
    d = F(bounds["QuadraticCoefficient"])
    assert 0 < kappa < kappa0
    threshold = (2 / (3*kappa0))**2
    assert F("0.2700612758898217516111") < threshold < F(bounds["TailCoefficient"])
    assert 2*F("1.98514")*F("38.83625") > F("154.19")
    r = F("0.519674201678522810236260695")
    assert 0 < r*r <= d
    assert norm * (kappa - 2/(3*r)) > F("1.9698e-12")
    assert log_interval(F(275, 6))[0] > F("3.82501")
    assert log_interval(5894250000000)[1] < F("29.405")
    assert log_interval(156 * 10**9)[1] < F(55, 2)
    assert F("1.371")/(2*pi_lo) < F("0.218201427")

    def difference(z):
        s = F("58.814") + z
        h, t = F("3.82501") + (s-55)/62, (s-F("58.81"))/4
        upper = -F("153.569") + F("1e-9") + F("1.371")*F("0.532")
        upper += F("0.218201427") * ((s/2-h+1)**2 + 1 + 5*s/6)
        return F("1.960e-12") * 5894250000000 * (1+t)**2 - upper

    a, b, c = coefficients(difference)
    assert a > F("0.67") and abs(b) < F("0.00018") and c > F("0.034")
    assert c - 4*abs(b) > F("0.033")


def exp_negative(x):
    """Enclose exp(-x) via a positive Taylor sum for exp(x) and its tail."""
    x = F(x)
    assert 0 <= x <= 8
    # Evaluate the positive Taylor polynomial by the recurrence 1 + (x/k) * t.
    # Delaying reduction keeps the full bit-length check inexpensive.
    a, b = x.numerator, x.denominator
    num, den = 1, 1
    for k in range(64, 0, -1):
        den *= k*b
        num = den + a*num
    total = F(num, den)
    tail = F(a**64, den) * (x / 65) / (1 - x / 66)
    return 1 / (total + tail), 1 / total


# After each row the indicated real threshold changes the choice at k log 2.
# The second threshold is a domain endpoint, not equality of two bounds.
BIT_SWITCHES = (
    ("B_*", 931, F("645.605"), F("645.606")),
    ("B_{1/4}", 979, F(bounds["QuarterLimit"]), F(bounds["QuarterLimit"])),
    ("F", 1049, F("727.384"), F("727.385")),
    ("B_*", 26207, F("18165.966"), F("18165.967")),
    ("F", 43693, F("30285.927"), F("30285.928")),
)
LOG2_GRID = log_interval(2)


def simple_cutoff(k):
    """Return max(2, floor(0.13 k^2)) using integer arithmetic."""
    if k < 2:
        raise ValueError("The bit length of n > 1 must be at least 2")
    return max(2, 13*k*k//100)


def check_bit_switches():
    """Check the simple coefficient and the boundaries at multiples of log 2."""
    lo, hi = F("0.6931471805"), F("0.6931471806")
    assert lo < log2[0] < log2[1] < hi
    d = F(bounds["QuadraticCoefficient"])
    assert F("0.1297517539") < d*lo**2 < d*hi**2 < F("0.1297517540") < F(13, 100)
    # The Lean proof uses the weaker upper endpoint from Real.log_two_lt_d9.
    lean_upper = F("0.6931471808")
    assert hi < lean_upper and 100*d*lean_upper**2 < 13
    # Proposition 9.1 rounds both factors upward for a short exact check.
    assert d < F("0.2701") and lean_upper < F("0.6932")
    assert F("0.2701") * F("0.6932")**2 == F("0.129790137424") < F(13, 100)
    assert simple_cutoff(2) == simple_cutoff(3) == 2
    # For k ≥ 2 the induction k² + 2 ≤ 2·2^k gives k² < 4·2^(k−1).
    assert 4*13 < 100
    for k in range(2, 2049):
        assert k*k + 2 <= 2 * 2**k
        assert 13*k*k < 52 * 2**(k-1) < 100 * 2**(k-1)
        assert simple_cutoff(k) <= 2**(k-1)
        assert 100*(13*k*k//100) <= 13*k*k < 100*(13*k*k//100 + 1)
    labels, intervals, start = [], [], 2
    for label, k, a, b in BIT_SWITCHES:
        assert start <= k and k*hi < a <= b < (k+1)*lo
        intervals.append(rf"{start}\text{{--}}{k}")
        labels.append(label)
        start = k + 1
    intervals.append(rf"\ge {start}")
    labels.append("B_d")
    path = Path(__file__).with_name("shared") / "bit-selection.tex"
    assert path.read_text("ascii").splitlines() == [
        "k & " + " & ".join(intervals) + r"\\",
        "C_k & " + " & ".join(labels),
    ]
    assert 949*hi < F("658.109226509478") < F("658.109226509480") < 950*lo


def check_cutoff_switches():
    """Check signs and the derivative bounds in the comparison of F, B_* and B_d."""
    c, a, b, d, floor, limit, u, v, q = (F(bounds[k]) for k in (
        "GaussianCoefficient", "GaussianAmplitude", "GaussianScale", "QuadraticCoefficient",
        "FixedFloor", "FixedLimit", "FixedAmplitude", "FixedScale", "QuarterCoefficient",
    ))
    assert 0 < floor < q < d < c < limit
    assert 0 < limit - c < F("0.001239")
    assert exp_negative((7000/b)**2)[0] > F("0.66")
    assert exp_negative((8000/b)**2)[0] > F("0.58")
    assert 4 * u * (2*a/b**2) * 656/(656+v) * F("0.66") > F("0.00128")**2
    assert u/(8000+v) + 2*a*7000/b**2 * F("0.58") > F("0.00124")
    assert 2 * 8000**2 > b**2

    def gaussian(x):
        lo, hi = exp_negative((x/b)**2)
        return c - a*hi/x, c - a*lo/x

    def logarithmic(x):
        lo, hi = log_interval(1 + x/v)
        return limit - u*hi/x, limit - u*lo/x

    def diff(x):
        f, g = gaussian(x), logarithmic(x)
        return g[0] - f[1], g[1] - f[0]

    last_record = 3317044064679887385961981
    assert log_interval(last_record)[1] < 57 and logarithmic(57)[1] < floor
    (_, _, l1, r1), _, (_, _, l2, r2), (_, _, l3, r3), (_, _, l4, r4) = BIT_SWITCHES
    assert logarithmic(l1)[1] < q < logarithmic(r1)[0]
    assert gaussian(F("658.109226509478"))[1] < q < gaussian(F("658.109226509480"))[0]
    assert diff(l2)[0] > 0 > diff(r2)[1]
    assert diff(l3)[0] < 0 < diff(r3)[1]
    assert gaussian(l4)[1] < d < gaussian(r4)[0]
    for x, f, g in [(700, 123092, 123148), (1000, 256920, 256293)]:
        for interval, value in [(gaussian(x), f), (logarithmic(x), g)]:
            assert value < interval[0]*x*x <= interval[1]*x*x < value+1


def bracket(x):
    """Enclose g_*(x) before applying the floor on the quadratic coefficient."""
    u, v, limit = (F(bounds[key]) for key in ("FixedAmplitude", "FixedScale", "FixedLimit"))
    lo, hi = log_interval(1 + x/v)
    return limit - u*hi/x, limit - u*lo/x


def cutoff_box(formula, lo, hi):
    """Enclose one real cutoff on [lo, hi], rounding subtracted terms outwards."""
    assert 0 < lo <= hi
    if formula == "B_d":
        d = F(bounds["QuadraticCoefficient"])
        return max(2, d*lo**2), max(2, d*hi**2)
    if formula == "B_*":
        floor = F(bounds["FixedFloor"])
        return (max(2, lo**2 * max(floor, bracket(lo)[0])),
                max(2, hi**2 * max(floor, bracket(hi)[1])))
    q = F(bounds["QuarterCoefficient"])
    if formula == "B_{1/4}":
        assert hi <= F(bounds["QuarterLimit"])
        return max(2, q*lo**2), max(2, q*hi**2)
    assert formula == "F"
    c, a, b = (F(bounds[key]) for key in ("GaussianCoefficient", "GaussianAmplitude", "GaussianScale"))
    e_lo, e_hi = exp_negative((hi/b)**2)[0], exp_negative((lo/b)**2)[1]
    return (max(2, q*lo**2, c*lo**2 - a*hi*e_hi),
            max(2, q*hi**2, c*hi**2 - a*lo*e_lo))


def common_floor(low, high):
    assert 0 < low <= high and low//1 == high//1, "Interval does not certify a unique floor"
    return low//1


def quadratic_floor(k, coefficient):
    """Floor a positive rational multiple of (k log 2)^2, without decimal rounding."""
    assert k >= 2 and coefficient > 0
    # The argument is transcendental. Refinement therefore separates it from every integer.
    terms, interval = 32, log2
    while True:
        left, right = (coefficient * (k*x)**2 for x in interval)
        if left//1 == right//1:
            return common_floor(left, right)
        terms *= 2
        interval = log_small(F(2), terms)


def cutoff_for_bits(k):
    """Return the formula and exact U_k, with U_k <= V_k < n for odd k-bit n > 1."""
    if k < 2:
        raise ValueError("The bit length of n > 1 must be at least 2")
    for name, end, _, _ in BIT_SWITCHES:
        if k <= end:
            return name, common_floor(*cutoff_box(name, k*LOG2_GRID[0], k*LOG2_GRID[1]))
    return "B_d", quadratic_floor(k, F(bounds["QuadraticCoefficient"]))


def with_corollaries(k):
    """Include only the two paper corollaries in addition to the four main criteria."""
    if k <= 25890:
        return cutoff_for_bits(k)
    if k <= 432808:
        return "B_0.27", quadratic_floor(k, F("0.27"))
    return "B_ds", quadratic_floor(k, F(bounds["SincCoefficient"]))


def count_gap_primes(low, high):
    """Segmented sieve on (low, high]. The table needs at most 5,514,817 flags."""
    assert 1 <= low <= high
    root = isqrt(high)
    sieve = bytearray(b"\x01") * (root + 1)
    segment = bytearray(b"\x01") * (high - low)
    for p in range(2, root + 1):
        if not sieve[p]:
            continue
        if p*p <= root:
            sieve[p*p::p] = bytes((root - p*p)//p + 1)
        first = max(p*p, (low//p + 1)*p)
        if first <= high:
            segment[first-low-1::p] = bytes((high-first)//p + 1)
    return segment.count(1)


def check_corollary_switches():
    """Certify the choice at k log 2, before taking floors."""
    a = F("0.27")
    assert F(bounds["FixedFloor"]) < a < F(bounds["SincCoefficient"]) < F(bounds["QuadraticCoefficient"])
    lo, hi = F("17946.080"), F("17946.081")
    assert 25890*log2[1] < lo < hi < 25891*log2[0]
    assert bracket(lo)[1] < a < bracket(hi)[0]
    # The crossing lies in the second interval where B_* is least.
    assert BIT_SWITCHES[2][3] < lo < 25891*log2[1] < BIT_SWITCHES[3][2]
    x, y = (25891*t for t in LOG2_GRID)
    lower, upper = cutoff_box("B_*", x, y)
    assert F("3.951330") < lower-a*y*y <= upper-a*x*x < F("3.951331")
    assert 353970*log2[1] < int(bounds["LowLimit"]) < 353971*log2[0]
    assert 432808*log2[1] < int(bounds["ConditionalFiniteLimit"]) < 432809*log2[0]
    assert BIT_SWITCHES[-1][3] < 432809*log2[0]
    margin = F(bounds["QuadraticCoefficient"]) - F(bounds["SincCoefficient"])
    assert 0 < margin*(435518*log2[1])**2 < F("0.024")


def check_corollaries():
    """Compare the published integer cutoffs and count the prime bases actually saved."""
    check_corollary_switches()
    path = Path(__file__).with_name("shared") / "bit-corollaries.tex"
    rows = path.read_text("ascii").splitlines()
    sizes = (25891, 25892, 25893, 353970, 353971, 432808, 432809, 432817, 435518)
    assert len(rows) == len(sizes)
    for k, line in zip(sizes, rows):
        u = cutoff_for_bits(k)[1]
        w = with_corollaries(k)[1]
        assert 2 <= w <= u <= simple_cutoff(k)
        count = count_gap_primes(w, u)
        cells = tuple(int(s) for s in line.removesuffix(r"\\").split("&"))
        assert cells == (k, u, w, u-w, count), (k, cells, u, w, count)
        if k <= 25893:
            assert primes_in(w+1, u) == ([86971999, 86972021] if k == 25893 else [])
        print(f"{k} bits: U_k={u}, W_k={w}, difference={u-w}, primes saved={count}")
    # Just beyond the finite endpoint we compare the two global quadratic rules.
    first_floor, first_prime = None, None
    for k in range(432809, 435519):
        u = cutoff_for_bits(k)[1]
        w = with_corollaries(k)[1]
        assert u-w in (0, 1)
        if u > w:
            first_floor = first_floor or k
            if primes_in(u, u):
                first_prime = first_prime or k
    assert (first_floor, first_prime) == (432817, 435518)
    print("After 432808 bits: first smaller floor at 432817, first prime saved at 435518.")


def check_tail_steps():
    """Find the least nonnegative integer increment in each cumulative comparison."""
    path = Path(__file__).with_name("shared") / "cumulative-steps.tex"
    rows = path.read_text("ascii").splitlines()
    assert len(rows) == 9
    previous, covered = F(bounds["QuadraticCoefficient"]), 0
    sinc = F(bounds["SincCoefficient"])
    for j, line in enumerate(rows, 1):
        index, origin, decimal, printed = (x.strip() for x in line.removesuffix(r"\\").split("&"))
        match = re.fullmatch(r"(?:(\d+(?:\.\d+)?)\\cdot)?10\^\{(\d+)\}", origin)
        assert int(index) == j and match, line
        start = F(match[1] or 1)*10**int(match[2])
        assert start.denominator == 1 and covered < start
        start = int(start)
        coefficient = F(decimal)
        assert 0 < coefficient < previous and previous*start**2 > 2
        # Least m with m^2 >= x/y is 1 + isqrt((x-1)//y) for positive integers x,y.
        target = previous*start**2
        ratio = target/coefficient
        covered = 1 + isqrt((ratio.numerator-1)//ratio.denominator)
        h = covered-start
        assert h == int(printed) > 0
        assert coefficient*(covered-1)**2 < target <= coefficient*covered**2
        if j < 3:
            assert coefficient > sinc
        elif j == 3:
            assert coefficient < sinc < previous and h == 63
            assert coefficient*(start+31)**2 < sinc*start**2 <= coefficient*(start+32)**2
            print("With Corollary 9.1: skip the first two steps and take h=32 in step 3.")
        print(f"Step {j}: T={start}, a={decimal}, h={h}")
        previous = coefficient
    assert origin == bounds["TailLimit"] and decimal == bounds["TailCoefficient"]
    assert covered == 10**25+7198367


def bit_cutoffs(k):
    """Check the bit-length rule against all eligible formulas in a table row."""
    lo, hi = (k*x for x in LOG2_GRID)
    names = ["B_d", "F", "B_*"]
    limit = F(bounds["QuarterLimit"])
    if hi <= limit:
        names.append("B_{1/4}")
    else:
        assert lo > limit, "Refine log 2 before excluding the finite criterion"
    cuts = {name: cutoff_box(name, lo, hi) for name in names}
    best, ours = cutoff_for_bits(k)
    left, right = cuts[best]
    # Exact ties occur, e.g. F=B_{1/4} for 932 through 949 bits.
    assert all(right < low or (left, right) == (low, high) for low, high in cuts.values())
    assert ours == common_floor(min(x[0] for x in cuts.values()), min(x[1] for x in cuts.values()))
    if k == 128:
        assert F("88.72283911") < lo < hi < F("88.72283912")
        assert F("1410.6786") < left < right < F("1410.6787")
    return common_floor(2*lo**2, 2*hi**2), common_floor(lo**2, hi**2), best, ours


@lru_cache(maxsize=1)
def sequence_program():
    return runpy.run_path(str(Path(__file__).with_name("shared") / "sequence_checks.py"))


@lru_cache(maxsize=1)
def bit_program():
    return runpy.run_path(str(Path(__file__).with_name("shared") / "bit_criterion.py"))


WHEEL_START = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29)
WHEEL_RESIDUES = (1, 7, 11, 13, 17, 19, 23, 29)


def prime_flags(last):
    """Sieve of Eratosthenes through the inclusive endpoint."""
    sieve = bytearray(b"\x01") * (last + 1)
    sieve[:2] = b"\x00\x00"
    for p in range(2, isqrt(last) + 1):
        if sieve[p]:
            sieve[p*p::p] = bytes((last - p*p)//p + 1)
    return sieve


def wheel_limit(k):
    """Compute the integer cutoff without forming 13 times the square."""
    assert 2 <= k < 2**64
    q, r = divmod(k*k, 100)
    return max(2, 13*q + (13*r)//100)


def wheel_bases(limit):
    """Enumerate the small primes and then the reduced residue classes modulo 30."""
    for a in WHEEL_START:
        if a > limit:
            return
        yield a
    for block in range(30, limit, 30):
        for r in WHEEL_RESIDUES:
            if r > limit-block:
                return
            yield block+r


def check_wheel():
    """Check the sieve-free test in Section 9.5.3 against an independent sieve."""
    program = sequence_program()
    assert WHEEL_RESIDUES == tuple(r for r in range(30) if gcd(r, 30) == 1)
    assert WHEEL_START == tuple(primes_in(2, 29))
    assert 13*(2**64-1)**2 >= 2**128
    assert wheel_limit(2**32-1) == 2398076728465550213
    assert wheel_limit(2**64-1) == 44236707699722000245442545506965384069
    for k in (2, 5, 10, 64, 1024, 2**32-1, 2**64-1):
        assert wheel_limit(k) == simple_cutoff(k)
        q, r = divmod(k*k, 100)
        assert max(k*k, 13*q, 13*r, wheel_limit(k)+30) < 2**128
        assert wheel_limit(k) < 2**126
    # Include the cutoff itself, the last residue of a block and the start of the next.
    for limit in range(2, 301):
        assert list(wheel_bases(limit)) == [
            a for a in range(2, limit+1) if a in (2, 3, 5) or gcd(a, 30) == 1]
    for k in (11, 19, 20, 64, 127, 128, 1024):
        limit = wheel_limit(k)
        primes = bit_program()["bases"](k)
        bases = list(wheel_bases(limit))
        q, r = divmod(limit, 30)
        count = (sum(p <= limit for p in WHEEL_START) if q == 0 else
                 10 + 8*(q-1) + sum(x <= r for x in WHEEL_RESIDUES))
        assert len(bases) == count and bases == sorted(set(bases)) and bases[-1] <= limit
        assert set(primes) <= set(bases)
        if k in (19, 20):
            assert set(bases) - set(primes) == (set() if k == 19 else {49})
        if k == 128:
            assert (limit, len(primes), count) == (2129, 320, 570)
            assert bases[-1] == limit and 49 in bases
        print(f"{k} bits: V_k={limit}, primes={len(primes)}, wheel={count}")

    def verdict(n):
        if n < 2 or n % 2 == 0:
            return n == 2
        limit = wheel_limit(n.bit_length())
        assert limit < n
        s = program["v2"](n-1)
        m = n >> s
        assert m % 2 and (m << s) == n-1
        for a in wheel_bases(limit):
            x = pow(a, m, n)
            if x in (1, n-1):
                continue
            for _ in range(1, s):
                x = x*x % n
                if x == n-1:
                    break
            else:
                return False
        return True

    flags = prime_flags(2**20-1)
    for n, prime in enumerate(flags):
        assert verdict(n) == bool(prime), n
    for n in (3215031751, 2**64+1, 2**127-1):
        assert verdict(n) == (bit_program()["test_odd"](n)[0] is None)
    print(f"Sieve-free test: all {len(flags)} inputs below 2^20 ({sum(flags)} primes) "
          "and three larger examples agree.")


def check_small_odd_inputs(sieve, passes):
    """Cross-check the bit criterion, the Appendix C test and an independent sieve."""
    program = bit_program()
    run = program["test_odd"]
    assert run(3) == (None, 1, 0)
    assert run(2039) == (None, 6, 102)
    assert run(2047) == (3, 2, 36)
    # Drop one bound on k at a time. The implementation always uses the true length.
    assert 2**3 < 2047 == 23*89 and 2047 >= 2**4
    assert program["bases"](4) == (2,) and passes(2047, 2)
    assert 3 < 2**5 and 2**4 >= 3 and sieve[3]
    assert program["bases"](5) == (2, 3) and passes(3, 2) and not passes(3, 3)
    for invalid in (-3, 0, 1, 2, 4):
        try:
            run(invalid)
        except ValueError:
            continue
        raise AssertionError(f"Out-of-domain input accepted: {invalid}")
    stop = 10**6
    assert len(sieve) >= stop
    primes = composites = 0
    for k in range(2, (stop-1).bit_length()+1):
        simple = simple_cutoff(k)
        _, selected = cutoff_for_bits(k)
        assert selected <= simple < 2**(k-1)+1
        bases = [p for p in range(2, simple+1) if sieve[p]]
        assert program["cutoff"](k) == simple and program["bases"](k) == tuple(bases)
        for n in range(2**(k-1)+1, min(2**k, stop), 2):
            witness = next((p for p in bases if not passes(n, p)), None)
            found, used, products = run(n)
            assert found == witness, (n, found, witness)
            assert used == (len(bases) if witness is None else bases.index(witness)+1)
            assert 0 <= products <= used * (2*k-4), (n, used, products)
            if sieve[n]:
                assert witness is None, (n, witness)
                primes += 1
            else:
                assert witness is not None and witness <= selected, (n, witness, selected)
                composites += 1
    assert (primes, composites) == (78497, 421502)
    print(f"Odd inputs below {stop}: {primes} primes, {composites} composites")


def check_bit_counts():
    """Recompute the integer cutoffs first, then count primes with a single sieve."""
    check_bit_switches()
    for k in (2, 3, 4, 5, 931, 932, 949, 950, 1049, 1050, 26207, 26208, 43693, 43694):
        bit_cutoffs(k)
    bits = (82, 92, 128, 154, 192, 256, 512, 979, 980, 1024, 2048)
    data = [(k, *bit_cutoffs(k)) for k in bits]
    last = max(row[1] for row in data)
    sieve = prime_flags(last)

    def count(x):
        return sieve.count(1, 0, x + 1)

    path = Path(__file__).with_name("shared") / "bit-counts.tex"
    rows = path.read_text("ascii").splitlines()
    assert len(rows) == len(data)
    for line, (k, bach, lls, winner, ours) in zip(rows, data):
        simple = simple_cutoff(k)
        assert ours < simple < lls < bach < 2**(k-1)
        expected = [k, bach, count(bach), lls, count(lls), simple, count(simple),
                    rf"\({winner}\)", ours, count(ours)]
        cells = [s.strip() for s in line.removesuffix(r"\\").split("&")]
        assert cells == list(map(str, expected)), (line, expected)
        assert bit_program()["cutoff"](k) == simple
        assert len(bit_program()["bases"](k)) == count(simple)
        if k == 128:
            print(f"128 bits: Bach pi({bach})={count(bach)}, LLS pi({lls})={count(lls)}, "
                  f"simple pi({simple})={count(simple)}, {winner} pi({ours})={count(ours)}")
    check_small_odd_inputs(sieve, sequence_program()["mr_pass"])


def check_sequence_examples():
    """Check the appendix examples and match their values to both editions and the plot."""
    paper = Path(__file__).resolve().parent
    data = sequence_program()
    rows, triples = data["threshold_rows"], data["uniform_rows"]
    records = {9: 2}
    grouped = {}
    for k, (n, factors, witness) in enumerate(rows, 1):
        assert witness <= simple_cutoff(n.bit_length())
        assert bit_program()["test_odd"](n)[0] == witness
        assert records.setdefault(n, witness) == witness
        if len(factors) == 3:
            grouped.setdefault(n, []).append(k)
    with (paper / "figures/oeis_mr_records.csv").open(encoding="utf-8", newline="") as stream:
        plotted = [(int(row["n"]), int(row["witness"])) for row in csv.DictReader(stream)]
    assert list(records.items()) == plotted

    def numeric_rows(path, columns, prefix):
        for line in path.read_text(encoding="utf-8").splitlines():
            cells = line.split("&")
            if len(cells) == columns and re.match(prefix, cells[0].strip()):
                yield [int(x) for x in re.findall(r"\d+", line)]

    for lang in ("ja", "en"):
        sections = paper / lang / "sections"
        thresholds = list(numeric_rows(sections / "prior-work.tex", 5, r"\\\(\d"))
        assert len(thresholds) == len(rows)
        for k, (n, factors, witness) in enumerate(rows, 1):
            expected = [k, data["PRIMES"][k-1], n, witness]
            if len(factors) == 3:
                expected.append(1)  # common valuation t
            assert thresholds[k-1] == expected, (lang, k)
        initial = numeric_rows(sections / "definitions.tex", 4, r"\\\(\d")
        assert list(initial) == [[n, *primes, t, w] for n, primes, t, w in triples]
        table = paper / lang / "appendices/sequence-checks.tex"
        factors = numeric_rows(table, 3, r"\\\(M_")
        assert list(factors) == [[*ks, n, *rows[ks[0]-1][1], records[n]] for n, ks in grouped.items()]


def check_passing_counts():
    """Compare Monier's formula with all bases and check the generated subgroup."""
    program = sequence_program()
    passes, v2 = program["mr_pass"], program["v2"]
    # A composite rejecting base need not have any rejecting prime factor.
    assert 85-1 == 2**2 * 21 and 13*47 == 611
    assert all(pow(a, 42, 85) == 84 and passes(85, a) for a in (13, 47))
    assert tuple(pow(611, e, 85) for e in (21, 42)) == (16, 1)
    assert not passes(85, 611)

    def counts(n, primes):
        # Each prime occurs once in primes. The n in phi retains its multiplicity.
        d = (n - 1) >> v2(n - 1)
        r = len(primes)
        h = min(v2(p - 1) for p in primes)
        phi = (n // prod(primes)) * prod(p - 1 for p in primes)
        odd = prod(gcd(p - 1, d) for p in primes)
        return phi, (1 + sum(1 << (r * j) for j in range(h))) * odd

    primes = [p for p in range(3, 3000, 2) if program["prime_trial"](p)]
    # The maximum with two is active just at 9 and 15 among odd composites.
    assert [n for n in range(3, 22, 2) if n not in primes] == [9, 15, 21]
    assert [pow(2, j, 9) for j in (1, 2, 4)] == [2, 4, 7] and pow(2, 7, 15) == 8
    assert sum(F(14, 5)**j / factorial(j) for j in range(6)) > 15
    assert F(14, 5)**2 / 4 < 2 < F(3)**2 / 4
    e_upper = F(8, 3) + F(5, 4 * factorial(4))
    assert e_upper**3 < F(11, 4)**3 < 21
    samples = trials = 0
    for n in range(9, 3000, 2):
        factors = [p for p in primes if n % p == 0]
        if factors == [n]:
            continue
        phi, expected = counts(n, factors)
        found = sum(passes(n, a) for a in range(1, n))
        assert found == expected, (n, found, expected)
        assert 4 * found <= n - 1 and (4 * found > phi) == (n == 9)
        samples += 1
        trials += n - 1
    assert (samples, trials) == (1070, 1655108)
    print(f"Monier: {samples} odd composites below 3000, {trials} input-base pairs")

    checked = []
    for n, primes, t, _ in program["uniform_rows"]:
        p, q, r = sorted(primes)
        assert (p*q - 1) % (r - 1) == 0 and n < (p*q)**2 and (p*q)**3 < n**2
        phi, expected = counts(n, primes)
        assert 7 * 8**t * expected == (8**t + 6) * phi
        if n not in (8911, 29341, 410041):
            continue

        # Store only the two equal-sign classes and the passing residues.
        passing, positive, negative = set(), set(), set()
        for a in range(1, n):
            signs = [pow(a, (p-1)//2, p) for p in primes]
            if signs == [1, 1, 1]:
                positive.add(a)
            elif signs == [p - 1 for p in primes]:
                negative.add(a)
            if passes(n, a):
                passing.add(a)
        assert negative <= passing <= (positive | negative)
        b = min(negative)
        assert {(a*b) % n for a in positive} == negative
        size = len(positive) + len(negative)
        assert len(passing) == expected and 4 * size == phi
        assert (len(passing) == size) == (t == 1)
        checked.append((n, phi, len(passing), size))
        print(f"{n}: phi={phi}, passing={len(passing)}, generated={size}")
        if n == 29341:
            assert (phi, len(passing), size) == (25920, 4050, 6480)
            assert {2, 6} <= negative and 3 in positive - passing
            assert pow(2, 14670, n) == pow(6, 14670, n) == n - 1
            orders = [next(k for k in range(1, p) if pow(3, k, p) == 1) for p in primes]
            assert orders == [3, 18, 10]

    assert [row[0] for row in checked] == [8911, 29341, 410041]
    for name in ("README.md", "REPRODUCIBILITY.md"):
        guide = Path(__file__).with_name(name).read_text(encoding="utf-8")
        rows = [tuple(map(int, cells)) for cells in re.findall(
            r"(?m)^\| *(8911|29341|410041) *\| *(\d+) *\| *(\d+) *\| *(\d+) *\| *$", guide)]
        assert rows == checked, (name, rows, checked)


def band_table(part):
    """Parse a row index and the exact endpoints and margins printed in the paper."""
    path = Path(__file__).with_name("shared") / f"fixed-band-{part}.tex"
    return [tuple(map(F, re.findall(r"-?\d+(?:\.\d+)?", line)))
            for line in path.read_text("ascii").splitlines()]


def check_fixed_spectrum():
    """Check the normalized inner inequality on six closed cells for each kernel."""
    def plus(a, b):
        return a[0]+b[0], a[1]+b[1]

    def neg(a):
        return -a[1], -a[0]

    def times(a, b):
        corners = [x*y for x in a for y in b]
        return min(corners), max(corners)

    rows = band_table("spectrum")
    assert [row[0] for row in rows] == [25, 34]
    endpoints = [F(i, 32) for i in (0, 16, 24, 28, 30, 31, 32)]
    one = (F(1), F(1))
    for j, rl, rh, cl, ch, ul, uh, vl, vh, margin in rows:
        assert 0 < rl < rh <= F("0.48") and 0 < cl < ch <= F("0.084")
        assert ul < uh < 0 and vl < vh and -2*ch*ul <= F("0.23")
        assert F("0.084") + F("0.23")*F("0.52") <= F("0.52")**2
        c, u, v = (cl, ch), (ul, uh), (vl, vh)
        gaps = []
        for left, right in zip(endpoints, endpoints[1:]):
            w = (left-rh, right-rl)
            q = plus(u, times(v, w))
            h = plus(one, times(w, q))
            p = times(v, plus(h, one))
            r = times(times(u, q), plus(plus(h, h), one))
            lo, hi = times(c, plus(p, neg(r)))
            gaps.append(times(h, h)[0] - max(-lo, hi))
        assert min(gaps)*10**4//1 == margin > 0, (j, gaps)


def check_fixed_bands():
    """Start from the certified direct masses and gamma enclosures, with both signs."""
    # Linear interpolation of b on a cell of width 1/100, and rounding of its nodes.
    interpolation = F(1, 8*100**2*8) + F(1, 10**8)
    assert interpolation < F("0.0000016") and 3*interpolation < F("0.000005")
    rounding = F(16394915082, 10**20)
    weights = F(169104319879509791709185, 10**20)
    assert 7*rounding + F("0.000005")*weights < F("0.00846")
    assert F("0.01") + 3*F("0.002") == F("0.016")
    limits = {j: values for j, *values in band_table("limits")}
    targets = {25: (F("-46.1"), F(47)), 34: (F(-55), F("55.95"))}
    assert limits.keys() == targets.keys()
    cells = band_table("rows")
    assert [row[3] for row in cells] == [800, 811, 1401, 1409, 1423]
    for j, left, right, m, minus, plus, gap_m, gap_p, direct_m, direct_p in cells:
        assert minus < direct_m and plus < direct_p
        assert 0 < left < right and 0 < 2*(right-left) <= F("0.35742") < 8
        assert m <= left**2 * max(F(bounds["FixedFloor"]), bracket(left)[0])
        b_lo, b_hi, g_lo, g_hi, main = limits[j]
        assert 0 <= b_lo <= b_hi < 1 and g_lo <= g_hi < 0
        a, b = targets[j]
        assert -a <= b and a//2 + b//2 < 0
        # A negative multiplier requires the lower endpoint in both enclosures.
        for s, origin, gamma, mass, target, margin in (
            (-1, b_lo, g_lo, minus, a, gap_m), (1, b_hi, g_hi, plus, b, gap_p)
        ):
            score = 2*right*(1+s*origin) + 3*(main+s*gamma) - mass + F("0.016")
            assert (target-score)*10**6//1 == margin > 0, (j, m, s, target-score)
            if m == 811 and s == -1:
                assert score == F("-46.1000043631348")


def endpoint_evidence(x):
    """Give outward bounds at consecutive grid points as exact decimal strings."""
    scale = 10**14
    upper = -((-bracket(x)[1]*scale) // 1)
    lower = bracket(x + F(1, 1000))[0]*scale // 1
    assert 0 < upper < lower < scale
    return f"0.{upper:014d}", f"0.{lower:014d}"


def primes_in(a, b):
    """List the primes in the inclusive short interval [a, b] by trial division."""
    return [p for p in range(max(a, 2), b + 1) if all(p % i for i in range(2, isqrt(p) + 1))]


MASS_WEIGHTS = ((30903168208080, 34155641111219), (27730601319120, 37327796437847))
MASS_KERNEL = (24234177473363941889, 24227886313731784313)


def mass_gain():
    return 2*sum(F(row[j]*MASS_KERNEL[j], 10**35) for row in MASS_WEIGHTS for j in range(2))


def check_one_fifth():
    """Run the printed program and independently check both margins of every row."""
    shared = Path(__file__).resolve().parent / "shared"
    table = (shared / "one-fifth-table.tex").read_text(encoding="ascii")
    body = table.split(r"\midrule", 1)[1].split(r"\bottomrule", 1)[0]
    rows = [re.findall(r"\d+(?:/\d+)?", line) for line in body.strip().splitlines()]
    assert [(int(row[0]), int(row[1])) for row in rows] == [(18, 60), (60, 80), (80, 99)]
    alpha = F(559, 1250)
    assert F(1, 2) - alpha == F(33, 625) and alpha**2 < F(1, 5)
    expected = []
    for row in rows:
        a, u, b, d, left, right = map(F, row)
        assert 0 < left == alpha*a - b
        assert 0 < right == alpha*u - (u/2 - d)
        expected.append(f"({a}, {u}) {left} {right}")
    result = subprocess.check_output([sys.executable, "-B", shared / "one_fifth.py"])
    assert result.decode("ascii").splitlines() == expected


def check_node_estimates():
    """Recompute the rounding budget in A and the two-prime mass gain in B."""
    scale, bound = 10**20, F("0.41")
    prime_error = 36000*(F(4, scale) + bound/(8*3200**2))
    gamma_error = 3*(F(24, scale) + F(22, 10**9) + 26*(F(8, scale) + bound/(8*400**2)))
    rounding = F(51*10**10 + 5600, scale)
    assert prime_error + gamma_error + rounding < F("0.00021")
    assert log_interval(F(4, 3))[1] < F("0.3")

    gain = mass_gain()
    assert F("0.063056675498") <= gain < F("0.063056675499")
    assert primes_in(131232, 131251) == [131249, 131251]


def check_coefficient_intervals():
    """Validate the log endpoints and compare with the reported finite extensions."""
    file = Path(__file__).with_name("shared") / "coefficient-intervals.csv"
    with file.open(encoding="ascii", newline="") as stream:
        data = list(csv.DictReader(stream))
    with file.with_name("coefficient-checks.csv").open(encoding="ascii", newline="") as stream:
        evidence = list(csv.DictReader(stream))
    assert len(data) == len(evidence) == 111
    floor = F(bounds["FixedFloor"])
    assert 8**2 * floor > 2

    log0 = work0 = 8
    for k, row in enumerate(data, 160):
        c, log, work = (F(row[key]) for key in
                        ("coefficient", "log_limit", "reported_limit"))
        method = ("nested" if k < 250 else "location" if k == 250 else "five" if k == 251
                  else "four" if k < 269 else "cutoff")
        assert row["method"] == method and c == F(k, 1000) >= floor
        assert 1000*log % 1 == 0
        upper, lower = endpoint_evidence(log)
        proof = evidence[k - 160]
        assert all(proof[key] == value for key, value in row.items())
        assert (upper, lower) == (proof["g_upper"], proof["g_next_lower"])
        assert F(upper) < c < F(lower)
        record = proof["calculation"]
        assert record and record == record.strip()
        assert log0 < log and work0 <= work
        start = F(row["join_from"])
        assert 8 < start < work
        assert work > log + F(1, 1000)
        if k < 250:
            prime = int(record.split()[1].split("=")[1])
            assert primes_in(c*work**2 // 1 + 1, prime) == [prime]
            if k >= 163:
                x, y = map(int, record.split("grid=")[1].split()[0].split("/"))
                lo, hi = map(int, record.split("half-counts=")[1].split("/"))
                assert x >= y > 0 and lo < hi
        elif k == 250:
            assert start == F("724.589723896876")
            assert 4*131249 < 4*131251 < F("724.574")**2 < start**2
            rise = 2*(work - F("724.574"))
            assert rise == F("0.033554767860")
            assert 2*F("0.063056675498") - rise == F("0.092558583136") > F("0.092")
        elif k == 251:
            assert 147107 <= c*start**2 < c*work**2 < 147137
            assert primes_in(147107, 147137) == [147107, 147137]
        elif k < 269:
            width = 100000*(work-start)
            assert width.denominator == 1
            assert record == f"fixed bases through={c*start**2 // 1} width={width}/100000"
        elif k >= 269:
            assert 100*(work-start) == (37 if k == 269 else 81)
        log0, work0 = log, work
    assert bracket(F("66.401"))[1] < F("0.15999912")
    assert bracket(F("66.402"))[0] > F("0.16000019")
    assert bracket(F("129.003"))[1] < F("0.19999977")
    assert bracket(F("129.004"))[0] > F("0.20000014")
    assert len({F(r["reported_limit"]) for r in data}) == 107
    assert F(data[0]["log_limit"]) == F("66.401")
    assert F(data[40]["log_limit"]) == F("129.003")
    assert F(bounds["ConditionalFiniteLimit"]) < work0 == F("477722.81")
    quarter = F(data[90]["reported_limit"])
    assert quarter == F("724.590777383930")
    assert F(bounds["QuarterLimit"]) < 1024*log2[0] < 1024*log2[1] < 710 < quarter
    assert 1045*log2[1] < quarter < 1046*log2[0]


def exp_box(x, n):
    """Bound exp(x) by n terms and a geometric bound on the omitted terms."""
    x = F(x)
    assert n > 0 and 0 <= x <= F(n+1, 2)
    lo, term = F(0), F(1)
    for i in range(1, n+1):
        lo += term
        term *= x/i
    return lo, lo + 2*term


def tail_poly(rate, degree, t):
    """Polynomial part of the integral of u^degree exp(-rate*u) from t to infinity."""
    ans = 1/rate
    for j in range(1, degree+1):
        ans = (t**j + j*ans)/rate
    return ans


def quarter_deductions(a, b, ell, p, s, t):
    """Common conductor, reflection and Euler tail bounds for a <= r <= b."""
    assert 1 <= a <= b and log_interval(b*b)[1] <= ell
    for (num, den), cap in zip(((27, 25), (29, 50), (83, 100)), (p, s, t)):
        assert cap > 0 and (a*a)**num * cap**den >= 1
    z = F(21, 8) + ell
    c = F(27, 25)**5/120 * F(58721, 10**6)
    moments = (1244, 2856, 10382, 54699, 381081, 3295239)
    poly = sum(comb(5, j)*z**(5-j)*F(m, 1000) for j, m in enumerate(moments))

    def moment(j):
        return (2*t*ell**j + s*tail_poly(F(29, 50), j, ell)
                + F(3, 4)*t*tail_poly(F(83, 100), j, ell))

    tail = F(3, 8)*moment(0) + F(81, 200)*moment(1) + F(729, 5000)*moment(2)
    return c*p*((4*b + F("5.517"))*z**5 + poly) + 4*tail


def check_square_inputs():
    """Square recovery, principal mass, centered error, and first Gamma pole."""
    alpha, z = F(27, 25), F(567, 200)
    lo, hi = exp_box(z, 22)
    assert hi <= F("17.030401") and 1/lo < F("0.058721")
    assert F("0.0896") < z**5/(120*hi) <= z**5/(120*lo) < F("0.089611")
    primitive = sum(z**j/factorial(j) for j in range(6))
    assert (1 - primitive/lo)/(2*alpha) > F("0.0315762")
    assert F("0.973")*F("0.0315762") - 2*F("0.81")*F("0.089611")/15 > F("0.021")
    cutoff = F(283259032134555769153731, 62230388613376000000000)
    full = F(22958251200, 243087455521)
    assert 4*cutoff/F("17.030401") - full*exp_box(F(21, 16), 18)[1] > F("0.71819")
    assert F("1.837") < log_interval(2*pi_lo)[0] < log_interval(2*pi_hi)[1] < F("1.839")
    assert F("0.00236")*278 < 4*F("0.0896")*F("1.837")
    d = F("0.081")*alpha**5
    weighted = 3*F("0.203")*alpha**5 - 2*F("0.179") + 4*d
    plain = 3*F("0.502")*alpha**5 + 2*d
    assert weighted/20 + 21*plain/(20*F(465, 2)) < F("0.062")
    assert F("0.062") - 4*F("0.089611")*(F("0.8")-F("0.7")) < F("0.0283")
    assert 13 <= F(21, 8) + log_interval(268**2)[0]
    assert F(21, 8) + log_interval(278**2)[1] <= 14
    assert exp_box(7, 28)[1] < 1100 and 1/exp_box(F(377, 50), 28)[0] < F("0.00054")
    moment = tail_poly(F(29, 50), 5, 0) - F("0.00054")*tail_poly(F(29, 50), 5, 13)
    assert alpha**5*moment/(120*1100) > F("0.026")


def check_shift_signs():
    """Lower bounds on the coefficients of E(4+t), using outward exponential bounds."""
    alpha = F(51, 50)
    shifts = ((3, 2132755716), (F(14, 5), 1739182033), (F(1, 5), 122629815))
    for s, m in shifts:
        lo, hi = exp_box(alpha*s, 32)
        assert F(m, 10**8) <= lo <= hi <= F(m+1, 10**8)

    def poly(v):
        return ((3 + 3*alpha*v + alpha**2*v*v)/8,
                (3*alpha + 2*alpha**2*v)/8, alpha**2/8)

    def shift(j, s, m, upper=False):
        lo, hi = F(m, 10**8), F(m+1, 10**8)
        if upper:
            lo, hi = hi, lo
        return (poly(4+s)[j]/hi + poly(4-s)[j]*lo)/2

    for j, floor in enumerate(map(F, ("0.26561", "0.39624", "0.12693"))):
        coef = ((shift(j, *shifts[0]) - shift(j, *shifts[1], upper=True))/2
                + (poly(4)[j] - shift(j, *shifts[2], upper=True))/4)
        assert coef > floor


def lower_reflected_moments():
    """Sum over prime powers <= 2701, rounding each inverse power down to 10^-12."""
    totals = [F(0)]*5
    scale = 10**12
    for p in primes_in(2, 2701):
        m = p
        log_p = log_interval(p)[0]
        while m <= 2701:
            lo, hi = 0, scale
            limit = scale**50 // m**79
            while hi - lo > 1:
                mid = (lo + hi)//2
                if mid**50 <= limit:
                    lo = mid
                else:
                    hi = mid
            assert lo**50 <= limit < hi**50
            log_m = log_interval(m)[0]
            for j in range(5):
                totals[j] += log_p*F(lo, scale)*log_m**j
            m *= p
    return totals


def check_reflected_sum():
    """Check the polynomial and the use of the stated five finite moment bounds."""
    z, alpha, decay = F("14.21"), F(11, 10), F(79, 500000000)
    assert z <= F(21, 8) + log_interval(328**2)[0]
    high = F(21, 8) + log_interval(F(663, 2)**2)[1]
    assert alpha*high <= F("15.659") <= log_interval(1/decay)[0]
    assert (alpha*z)**5 * decay/120 >= F("0.001228")
    assert log_interval(2701)[1] <= 8
    coeff = (579389, 192278, 24616, 1445, 26)
    powers = [comb(5, j)*z**(5-j) for j in range(6)]
    poly = [a - b/50 for a, b in zip(powers+[F(0)], [F(0)]+powers)]
    assert poly[5] <= 0 and poly[6] <= 0
    poly[4] += 8*poly[5] + 64*poly[6]
    assert all(a >= b for a, b in zip(poly, coeff))
    moments = (1222, 2662, 8498, 35559, 176804)
    totals = lower_reflected_moments()
    assert all(x >= F(m, 1000) for x, m in zip(totals, moments))
    dot = sum(c*F(m, 1000) for c, m in zip(coeff, moments))
    assert dot == F("1485023.821") > 1485000
    assert 1485000*decay*3*alpha**5/120 > F("0.009446")


def check_quarter_certificates():
    """Replay the selected comparisons for uniform triples in the coefficient appendix."""
    check_square_inputs()
    check_shift_signs()
    check_reflected_sum()
    alpha = F(27, 25)
    table = Path(__file__).with_name("shared") / "quarter-comparisons.tex"
    rows = table.read_text("ascii").splitlines()
    lines = [row.strip() for row in rows if row.strip()[:1].isdigit()]
    endpoints = [(37, 42), (42, 42), (F(533, 2), F(533, 2)),
                 (266, 268), (268, 270), (270, 274), (274, 276), (276, 277), (277, 278)]
    assert len(lines) == len(endpoints)
    for i, row in enumerate(lines):
        a, b, ell, p, s, t, lower = map(F, row.removesuffix(r"\\").split("&"))
        assert (a, b) == endpoints[i] and lower > 0
        cost = quarter_deductions(a, b, ell/10**5, p/10**10, s/10**10, t/10**10)
        if i < 3:
            assert lower == (2, F("3.65"), F(1, 2000))[i]
            gap = (alpha**5*(F(3117, 400) - F("0.2302") - 351/(200*a))
                   - (F(3, 4) - alpha**5*F("0.48878"))*b - F("0.039")*alpha**2 - cost)
        else:
            eta, loss, gamma = ((F(4, 5), F("0.0283"), 0) if b <= 270
                                else (F(1, 3), F("0.062"), F("0.026")))
            gap = (F(3117, 400)*alpha**5 - F("0.03181")*b - cost + F(21, 250)
                   - 4*F("0.089611")*eta + F("0.00236") - loss + 3*gamma)
            assert lower == F((gap*10**5)//1, 10**5), (a, b, gap, lower)
        assert gap > lower, (a, b, gap, lower)


def check_sinc_corollary():
    d = F(bounds["SincCoefficient"])
    assert F(bounds["RefinedFiniteCoefficient"]) < d < F(bounds["QuadraticCoefficient"])
    r = F("0.519674201678272653504254108")
    assert 0 < r*r < d
    assert norm * (kappa - 2/(3*r)) > F("0.6506e-12")
    assert bounds["RefinedFiniteLimit"] == r"1.7\cdot10^{12}"
    assert log_interval(d * (17 * 10**11)**2)[0] > 55
    assert log_interval(55)[0] > 4 and log_interval(60)[0] > F("4.094")
    assert log_interval(106 * 10**11)[1] < 30
    assert log_interval(176 * 10**11)[1] < F("30.5")
    a = F("0.054551")
    assert F("1.371")/(8*pi_lo) < a
    assert 4*4 - F("4.924") > 11
    assert 4*F("4.094") - F("4.924") > F("11.45")
    # On [55,60] the polynomial minus the exponential tangent increases.
    assert a*(2*55-11) > F("6.89")/2
    assert a*60*(60-11)-F("153.568") == F("6.81194")
    assert F("6.81194") < F("6.89") == F("0.65e-12")*106*10**11

    def difference(z):
        s = 61 + z
        return F("11.44")*(1 + F(z, 4))**2 - a*s*(s-F("11.45")) + F("153.568")

    assert F("11.44") == F("0.65e-12")*176*10**11
    A, B, C = coefficients(difference)
    assert (A, B, C) == (F("0.660449"), -F("0.31061305"), F("0.12487495"))
    assert A > 0 and B*B - 4*A*C < 0


def check_finite_corollary():
    low, high = int(bounds["LowLimit"]), int(bounds["ConditionalFiniteLimit"])
    x0, x1 = F("0.27")*low**2, F("0.27")*high**2
    assert (x0, x1) == (F(406340450883, 25), 24300000000)
    assert 11 < x0 < x1 <= 10**19 and F("0.94") < 5
    assert log_interval(24)[1] < F("3.2")
    assert F("23.5")*(F("23.5") - 4*F("3.2") + F("4.9238"))/32 > 11
    assert 5 + (x1-x0)/1380000000 < 11
    assert lcm(*range(1, 12)) == 27720
    assert 10 < log_interval(27720)[0] <= log_interval(27720)[1] < 11
    assert F("23.51") < log_interval(x0)[0] < log_interval(x1)[1] < F("23.914")
    assert log_interval(90000)[1] < F(23, 2)
    assert F("0.51961524")**2 < F("0.27")
    assert 0 < norm < F("2.14")
    assert 0 < F("2.14")*(F(2, 3)-kappa*F("0.51961524")) < F("0.000162")
    assert F("0.27")*2*high/1380000000 <= F("0.000118")
    assert F("0.000162") > F("1.371")*F("0.000118")
    heights = map(F, ("3.36", "2.52", "1.21", "0.06"))
    widths = map(F, ("0.502", "1.002", "1.002", "2.252"))
    assert F(8, 3)*sum(h*w for h, w in zip(heights, widths)) == F("14.8248") < 15
    upper = F("1.285")*(61+F("2.47")*F("0.914")) + F("1.7")+15-F("153.846")
    loss = F("0.000162")*high+F("0.381")+F(156, 90000)+F("1.371")*5
    assert upper == -F("55.8600097") < -F("55.838") < -loss
    assert 979*log2[1] < F(bounds["QuarterLimit"]) < 980*log2[0]
    assert 432808*log2[1] < high < 432809*log2[0]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    options = parser.add_mutually_exclusive_group()
    options.add_argument("--bits", type=int, nargs="+", metavar="K",
                         help="report the cutoffs for the given bit lengths only")
    options.add_argument("--corollaries", type=int, nargs="*", metavar="K",
                         help="check the paper comparison or report U_k and W_k at given bit lengths")
    options.add_argument("--tail-steps", action="store_true",
                         help="check the nine cumulative bounds and their integer increments")
    options.add_argument("--wheel", action="store_true",
                         help="verify the sieve-free test using the reduced residues modulo 30")
    options.add_argument("--passing-counts", action="store_true",
                         help="check the counts of passing classes and the uniform triples only")
    options.add_argument("--all-floors", action="store_true",
                         help="check each floor before the final quadratic range")
    args = parser.parse_args()
    if args.wheel:
        check_wheel()
        sys.exit(0)
    if args.tail_steps:
        check_tail_steps()
        sys.exit(0)
    if args.corollaries is not None:
        check_cutoff_switches()
        check_bit_switches()
        if not args.corollaries:
            check_corollaries()
        else:
            if min(args.corollaries) < 2:
                parser.error("K must be at least 2")
            check_corollary_switches()
            for k in args.corollaries:
                formula, w = with_corollaries(k)
                u = cutoff_for_bits(k)[1]
                print(f"{k} bits: U_k={u}, {formula}, W_k={w}, difference={u-w}")
        sys.exit(0)
    if args.passing_counts:
        check_passing_counts()
        sys.exit(0)
    if args.bits or args.all_floors:
        check_cutoff_switches()
        check_bit_switches()
        if args.bits:
            if min(args.bits) < 2:
                parser.error("K must be at least 2")
            for k in args.bits:
                formula, cutoff = cutoff_for_bits(k)
                print(f"{k} bits: V_k={simple_cutoff(k)}, {formula}, U_k={cutoff}")
        else:
            last = BIT_SWITCHES[-1][1]
            for k in range(2, last+1):
                _, certified = cutoff_for_bits(k)
                # The smallest admissible odd n is 2^(k-1) + 1.
                minimum = (1 << (k-1)) + 1
                assert 13*k*k < 100*minimum, k
                assert certified <= simple_cutoff(k) < minimum, k
            print(f"OK: unique floors for all {last-1} lengths from 2 to {last} bits")
        sys.exit(0)
    for check in (check_chebyshev, check_cutoff_switches, check_bit_counts, check_sequence_examples,
                  check_passing_counts, check_fixed_spectrum, check_fixed_bands,
                  check_one_fifth, check_node_estimates,
                  check_coefficient_intervals, check_quarter_certificates, check_library_gap,
                  check_sinc_corollary, check_finite_corollary, check_corollaries,
                  check_tail_steps, check_wheel):
        check()
        print("OK", check.__name__)
