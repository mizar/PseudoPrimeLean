"""Reproduce Proposition 9.1 for odd n > 1 with integer arithmetic (Python 3.9+)."""

import argparse
from functools import lru_cache
from math import gcd, isqrt


def cutoff(k):
    """Return max(2, floor(0.13 k^2)) by natural-number division."""
    if k < 2:
        raise ValueError("k must be at least 2")
    return max(2, 13 * k * k // 100)


@lru_cache(maxsize=1)
def bases(k):
    """List the primes through the inclusive cutoff, in increasing order."""
    stop = cutoff(k) + 1
    sieve = bytearray(b"\x01") * stop
    for p in range(2, isqrt(stop - 1) + 1):
        if sieve[p]:
            sieve[p*p::p] = bytes((stop - 1 - p*p) // p + 1)
    return tuple(p for p in range(2, stop) if sieve[p])


def test_odd(n):
    """Return (least prime witness or None, bases tried, modular products).

    The count includes squarings and excludes the sieve, decomposition and gcd.
    A None result certifies primality by Proposition 9.1 of the paper.
    """
    if n <= 1 or n % 2 == 0:
        raise ValueError("n must be odd and greater than 1")
    s = ((n - 1) & -(n - 1)).bit_length() - 1
    d = (n - 1) >> s
    tail = bin(d)[3:]  # Skip '0b' and the leading 1.
    products = 0
    primes = bases(n.bit_length())
    for used, a in enumerate(primes, 1):
        if gcd(n, a) > 1:
            return a, used, products
        x = a
        for digit in tail:
            x = x * x % n
            products += 1
            if digit == "1":
                x = x * a % n
                products += 1
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = x * x % n
            products += 1
            if x in (1, n - 1):
                break
        if x != n - 1:
            return a, used, products
    return None, len(primes), products


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("inputs", type=int, nargs="+", metavar="N", help="odd integer > 1")
    args = parser.parse_args()
    if any(n <= 1 or n % 2 == 0 for n in args.inputs):
        parser.error("each input must be odd and greater than 1")
    for n in args.inputs:
        witness, count, products = test_odd(n)
        result = "prime" if witness is None else f"composite, witness={witness}"
        print(f"{n}: {result}, cutoff={cutoff(n.bit_length())}, bases={count}, products={products}")
