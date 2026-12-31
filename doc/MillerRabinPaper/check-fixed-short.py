"""Recompute the five exceptional-interval comparisons from the two staircases.

Run python -B doc/MillerRabinPaper/check-fixed-short.py with Python 3.9+.
Read committed height data and root brackets through maintain.py. The numerical
calculation uses the paper's differential equations, independently of the Lean
mesh and weight tables. It neither runs Lean nor proves the explicit formula.
"""

import ast
from fractions import Fraction as F
from math import factorial, isqrt
import re
from typing import NamedTuple

from maintain import MR, SHARED, declarations, read

if not __debug__:
    raise SystemExit("Run without -O so that all checks execute.")

S = 10**40


class Box(NamedTuple):
    """Closed interval [lo/S, hi/S]. All operations round outwards."""

    lo: int
    hi: int

    def __add__(self, other):
        return Box(self.lo + other.lo, self.hi + other.hi)

    def __neg__(self):
        return Box(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + (-other)

    def __mul__(self, other):
        if isinstance(other, int):
            a, b = self.lo * other, self.hi * other
            return Box(min(a, b), max(a, b))
        products = [x*y for x in self for y in other]
        return Box(min(products) // S, -(-max(products) // S))

    def __truediv__(self, other):
        if isinstance(other, int):
            assert other > 0
            return Box(self.lo // other, -(-self.hi // other))
        assert other.lo * other.hi > 0
        return self * Box(S*S // other.hi, -(-S*S // other.lo))

    def magnitude(self):
        return max(-self.lo, self.hi)

    def inside(self, lower, upper):
        return lower*S <= self.lo <= self.hi <= upper*S


def enclose(x):
    scaled = S * x
    return Box(scaled // 1, -((-scaled) // 1))


ZERO, ONE, ERROR = enclose(0), enclose(1), Box(-1, 1)
UNIT = Box(0, S)


def horner(coefficients, t):
    value = ZERO
    for a in reversed(coefficients):
        value = a + t*value
    return value


def table(part):
    text = read(SHARED / f"fixed-band-{part}.tex")
    return [list(map(F, re.findall(r"-?\d+(?:\.\d+)?", row))) for row in text.splitlines()]


def unpack_block(node):
    """Only interpret natural literals, addition, multiplication and shifts."""
    if isinstance(node, ast.Constant) and type(node.value) is int and node.value >= 0:
        return node.value
    if isinstance(node, ast.BinOp):
        x, y = unpack_block(node.left), unpack_block(node.right)
        if isinstance(node.op, ast.Add):
            return x + y
        if isinstance(node.op, ast.Mult):
            return x * y
        if isinstance(node.op, ast.Pow) and x == 2 and y <= 9600:
            return 1 << y
    raise ValueError("Unexpected packed height expression")


def unpack_row(source, key):
    """Recover the signed 96-bit heights, including repeated coarse entries."""
    raw = declarations(source, [key])[key]
    fields = [s.strip() for s in raw.split("⟨")[1].split("⟩")[0].split(",")]
    n, stride = map(int, fields[:2])
    assert fields[2] == key + "Packed" and n > 0 and stride > 0
    parts = [f"{key}Part{i}" for i in range((n+99)//100)]
    terms = declarations(source, parts + [fields[2]])
    formula = re.sub(r"\s+", "", terms[fields[2]].split(":=")[1])
    shifts = "+".join(f"{name}*2^{9600*i}" for i, name in enumerate(parts))
    assert formula in ("(" + shifts + ")", "-(" + shifts + ")")
    value = 0
    for i, name in enumerate(parts):
        expr = terms[name].split(":=")[1].strip().replace("^", "**")
        block = unpack_block(ast.parse(expr, mode="eval").body)
        assert 0 <= block < 1 << 9600
        value += block << (9600*i)
    if formula.startswith("-"):
        value = -value
    heights = []
    for _ in range(n):
        value, digit = divmod(value + 2**95, 2**96)
        heights.extend([digit - 2**95] * stride)
    energy = sum(x*x for x in heights)
    assert not value and heights == heights[::-1] and max(map(abs, heights)) <= int(fields[3])
    assert energy == int(fields[4]) and energy > 0
    return heights, energy, F(int(fields[7]), energy)


def read_row(j):
    """The two auxiliary kernels require the stronger peak and mass bounds."""
    source = read(MR / f"FixedShortLowRow{j}.lean")
    heights, energy, bound = unpack_row(source, f"lowRow{j}")
    assert len(heights) == 1600 and max(map(abs, heights)) <= 10**9
    assert sum(heights)**2 > 8*100*energy
    return heights, energy, bound


def spectral_data(j, heights, energy):
    """Certify a zero and normalize the expansion in squared frequency."""
    source = read(MR / f"FixedShortBandRoot{j}.lean")
    a, b = [F(int(x), 10**44) for x in re.findall(r"(\d+) / 10 \^ 44", source)]
    assert 0 < a < b < 1 and b-a == F(1, 10**44)
    coefficients = []
    for n in range(44):
        k = 2*n + 1
        moment = sum(h*((i+1)**k - i**k) for i, h in enumerate(heights[800:]))
        coefficients.append(F(2*(-1)**n*moment, 10**11 * 100**k * factorial(k)))

    def sine_polynomial(t):
        p = F(0)
        for coef in reversed(coefficients):
            p = coef + t*t*p
        return 10**11*t*p

    assert sine_polynomial(a) >= F(1, S) and sine_polynomial(b) <= -F(1, S)
    assert F(3200*10**9 * 8**89, factorial(89)) < F(1, S)
    # Integrate the cosine coefficient over [-8,8]. From degree 36 each
    # majorant is less than half its predecessor. The same bound propagates
    # through the divided differences since sum(2**(-1-i), i >= 0) = 1.
    assert F(16*10**9 * 8**72, 10**11 * factorial(73)) <= F(1, 10**38)
    rho = Box(enclose(a*a).lo, enclose(b*b).hi)
    p = slope = second = third = Box(-200, 200)
    for coef in reversed(coefficients[:36]):
        third = second + UNIT*third
        second = slope + rho*second
        slope = p + rho*slope
        p = enclose(coef) + rho*p
    assert p.lo <= 0 <= p.hi and slope.hi < 0
    c = enclose(F(energy, 10**24)) / (slope*slope)
    u, v = second / slope, third / slope
    d = -(c*u*2)
    assert c.inside(0, F("0.084")) and d.inside(0, F("0.23")) and c.lo > 0
    row, = [r for r in table("spectrum") if r[0] == j]
    for i, interval in enumerate((rho, c, u, v)):
        assert interval.inside(*row[2*i+1:2*i+3])
    return rho, c, d


def integrate(heights, energy, rho, c, d):
    """Compute K at the knots and the Taylor polynomials of b on each cell."""
    kernel = [enclose(F(sum(heights[i]*heights[i+k] for i in range(1600-k)), energy))
              for k in range(1601)]
    # The degree-20 remainder including two tau derivatives is below one tick.
    # For r >= 20 the majorants multiplied by r^2 still have ratio < 1/2.
    assert 2*3000 * F(2, 10000)**10 * 20**2 * S < factorial(20)

    def left_endpoint(coefficients):
        value = sum(coefficients, ZERO) + ERROR
        derivative = sum((a*n for n, a in enumerate(coefficients)), ZERO) + ERROR
        return [value, derivative]

    cells = []
    u, v = [ZERO, ZERO], [ZERO, ZERO]
    for i in range(1600, 0, -1):
        # tau runs from 0 to 1 while x decreases from i/100 to (i-1)/100.
        k = [kernel[i], kernel[i-1] - kernel[i]]
        for n in range(18):
            den = 10000*(n+1)*(n+2)
            u.append(((k[n] if n < 2 else ZERO) - rho*u[n]) / den)
            v.append((u[n] - rho*v[n]) / den)
        # c + d < 1, so a single tick also covers the tail of the combination.
        correction = [c*vi - d*ui for ui, vi in zip(u, v)]
        if i <= 1210:
            curvature = [a*(n*(n-1)) for n, a in enumerate(correction) if n >= 2]
            assert (horner(curvature, UNIT) + ERROR).magnitude()*10000*8 <= S
        else:
            for sign in (-1, 1):
                signed = [a*sign + (k[n] if n < 2 else ZERO) for n, a in enumerate(correction)]
                assert (horner(signed, UNIT) + ERROR).magnitude()*10**8 <= 4*S
        cells.append((k, correction))
        u, v = left_endpoint(u), left_endpoint(v)
    assert (rho*u[0] - ONE).magnitude() <= S and (rho*v[0] - u[0]).magnitude() <= 3*S
    return kernel, cells[::-1], u[0], v[0]


def small_log(a, b):
    """Log(a/b) by 2 atanh(w). For 0 <= w <= 1/3 the tail is at most 3 w^81."""
    assert b <= a <= 2*b
    w = enclose(F(a-b, a+b))
    square, term, value = w*w, w, ZERO
    for n in range(1, 81, 2):
        value += term / n
        term *= square
    return Box(2*value.lo, 2*value.hi + 3*term.hi)


LOG_TWO = small_log(2, 1)


def log_integer(n):
    k = n.bit_length() - 1
    return LOG_TWO*k + small_log(n, 1 << k)


def powers():
    """Count the tail terms as well as enclosing the weights in the direct sums."""
    cutoff, last = 179871, 9000000
    assert log_integer(cutoff).hi < 121*S//10 < log_integer(cutoff+1).lo
    assert log_integer(last).lo > 16*S
    prime = bytearray([1])*(last+1)
    prime[:2] = bytes(2)
    for p in range(2, isqrt(last)+1):
        if prime[p]:
            prime[p*p::p] = bytes((last-p*p)//p + 1)

    # Each prime power through exp(16) contributes log(p) <= 16 to psi.
    count = prime.count(1)
    for p in range(2, isqrt(last)+1):
        if prime[p]:
            x = p*p
            while x <= last:
                count += 1
                x *= p
    assert count*16 <= 16000000
    assert 400**2 <= cutoff and F(6*4*16000000, 10**8*400) < F("0.01")
    for p in range(2, cutoff+1):
        if not prime[p]:
            continue
        x, e, logp = p, 1, log_integer(p)
        while x <= cutoff:
            y = logp * (100*e)
            i = y.lo // S + 1
            assert 1 <= i <= 1210 and y.hi <= i*S
            root = isqrt(x*S*S)
            yield p, i, ONE*i - y, (logp*2) / Box(root, root+1)
            x *= p
            e += 1


def check_sums(j, cells, terms):
    """Evaluate both traces directly at every log(p^e), then check both floors."""
    rows = [row for row in table("rows") if row[0] == j]
    cutoffs = [int(row[3]) for row in rows]
    assert cutoffs == ([800, 811] if j == 25 else [1401, 1409, 1423])
    sums = {(m, s): ZERO for m in cutoffs for s in (-1, 1)}
    for p, i, t, weight in terms:
        k, b = cells[i-1]
        main, correction = horner(k, t), horner(b, t) + ERROR
        for s in (-1, 1):
            y = weight * (main + correction*s)
            fixed, other = y*3, -y
            free = Box(min(fixed.lo, other.lo), min(fixed.hi, other.hi))
            for m in cutoffs:
                sums[m, s] += fixed if p <= m else free
    for m, row in zip(cutoffs, rows):
        assert len(row) == 10 and m == row[3]
        for s, threshold, printed in zip((-1, 1), row[4:6], row[8:10]):
            value = sums[m, s]
            low, high = (x*10**6 // S for x in value)
            assert low == high and F(low, 10**6) == printed > threshold, (m, s, low, high)
            print(f"row {j}, m={m}, s={s:+d}: {low//10**6}.{low%10**6:06d}")


def exp_negative(x):
    """Reduce x/64 to [0,1/2], bound the alternating remainder and square."""
    assert 0 <= x <= 32 and S < 2**33 * factorial(33)
    t, y = -F(x)/64, F(1)
    for n in range(32, 0, -1):
        y = 1 + t*y/n
    value = enclose(y) + Box(-1, 0)
    for _ in range(6):
        value *= value
    return value


def gamma_baseline():
    """Digamma(1/4) - log(pi) via Euler--Maclaurin and Machin's formula."""
    n = 1024
    h = sum(F(1, k) for k in range(1, n+1)) - F(1, 2*n) + F(1, 12*n*n)
    gamma = Box(enclose(h - F(1, 120*n**4)).lo, enclose(h).hi) - log_integer(n)

    def atan_inverse(q):
        z = sum(F((-1)**k, (2*k+1)*q**(2*k+1)) for k in range(32))
        return Box(enclose(z).lo, enclose(z + F(1, 65*q**65)).hi)

    pi = atan_inverse(5)*16 - atan_inverse(239)*4
    logpi = LOG_TWO + Box(small_log(pi.lo, 2*S).lo, small_log(pi.hi, 2*S).hi)
    return -gamma - pi/2 - LOG_TWO*3 - logpi


def check_gamma(j, kernel, gamma_bound, x, y, rho, c, d):
    """Use x=U(0), y=V(0), the exact mesh drops and the Laplace recurrence."""
    baseline = gamma_baseline()
    origin = c*y - d*x
    correction = baseline*origin
    main = baseline
    drops = [a-b for a, b in zip(kernel, kernel[1:])]
    size = 1550
    assert sum(F(100**i, factorial(i)) for i in range(101)) > 2*S
    for i in range(size):
        rate = F(4*i+1, 2)
        q = exp_negative(rate/100)
        end = min(1600, int(10000/rate)+1)
        value = (ONE-q)*horner(drops[:end], q)
        if end < 1600:
            # |drop| <= 2, so the error after the factor (1-q) is at most 2 exp(-100).
            value += ERROR
        term = value*800 / (4*i+1)**2
        assert term.lo >= 0
        main += term
        if i < 12:
            def delta(source, residual):
                return (source + residual*4/(4*i+1)) / (enclose(rate**2) + rho)

            first = delta(term, rho*x - ONE)
            second = delta(first, rho*y - x)
            correction += c*second - d*first

    # From i=size onwards (1-q) times the drop polynomial is <= drop[0]+2q.
    # Convexity gives sum_{i >= size} (2i+1/2)^(-2) <= 1/(4*size-1).
    q = exp_negative(F(4*size+1, 200))
    tail = (drops[0] + q*2)*200 / (4*size-1)
    main += Box(0, tail.hi)
    limits, = [r for r in table("limits") if r[0] == j]
    _, xl, xh, gl, gh, upper = limits
    assert origin.inside(xl, xh) and correction.inside(gl, gh)
    assert main.hi <= gamma_bound*S <= upper*S and (main-baseline).hi <= S
    assert baseline.lo >= F("-5.38")*S and upper <= F("-4.38")
    # For r >= 24 the coefficients of Delta_r(K) and r^(-3) decrease with r.
    assert F("0.084")/24**4 + F("0.23")/24**2 <= F("0.001")
    assert F("0.084")*(6 + F(2, 24**2)) + 2*F("0.23") <= 2
    # Telescope the bound on 2/r^3 from r_12 = 49/2, leaving 1/(2 r_11^2).
    assert F("0.001") + F(2, 45**2) < F("0.002")


def main():
    assert len(table("rows")) == 5 and len(table("limits")) == len(table("spectrum")) == 2
    terms = list(powers())
    assert len(terms) == 16459
    for j in (25, 34):
        heights, energy, bound = read_row(j)
        rho, c, d = spectral_data(j, heights, energy)
        kernel, cells, x, y = integrate(heights, energy, rho, c, d)
        check_gamma(j, kernel, bound, x, y, rho, c, d)
        check_sums(j, cells, terms)
    print("OK: two spectra, gamma enclosures and ten direct sums over 16459 prime powers")


if __name__ == "__main__":
    main()
