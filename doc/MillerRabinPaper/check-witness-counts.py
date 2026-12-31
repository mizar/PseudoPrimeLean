"""Verify the least-prime-witness distribution in Section 10 (Python 3.9+).

The default check uses table arithmetic, individual examples and a sieve to
one million. With --archive it replays every entry of the public 2-SPRP file.
Completeness of that file and the published prime count are external inputs.
"""
import argparse
import hashlib
from collections import Counter
from math import isqrt
from pathlib import Path
import re
import runpy
from zipfile import ZipFile


PAPER = Path(__file__).resolve().parent
# Baillie, Fiori and Wagstaff give pi(2^64)-1 and the number of strong base-2 pseudoprimes.
PI64 = 425_656_284_035_217_743
BASE2 = 31_894_014
TOTAL = 2**63 - PI64
# https://miller-rabin.appspot.com/ lists the digest for 2-SPRP-2-to-64.zip.
ARCHIVE_SHA256 = "a8db0d43c9b04cb1f9d19fc9a87da779c420a6d88f6c2c7b87cde377a7e1f7fe"
# One byte per input in the order of the text member, with no header or separators.
WITNESS_SHA256 = "140b0a91f3457b46cd9be51531ffb31a69dfea28b1b200bbfe1c839a3affc146"


def table(primes):
    lines = (PAPER / "shared/witness-counts.tex").read_text("ascii").splitlines()
    assert len(lines) == len(primes) == 12
    counts = {}
    remaining = TOTAL
    extra_tests = 0
    for i, (p, line) in enumerate(zip(primes, lines), 1):
        index, base, rejected, passed = map(int, re.findall(r"\d+", line.replace(r"\,", "")))
        assert (index, base) == (i, p)
        remaining -= rejected
        assert remaining == passed >= 0, (p, remaining, passed)
        counts[p] = rejected
        extra_tests += remaining
    assert remaining == 0 and counts[2] == TOTAL - BASE2
    assert sum(i * counts[p] for i, p in enumerate(primes, 1)) == TOTAL + extra_tests
    assert extra_tests == 33_546_522
    print(f"Table: {TOTAL} odd composites, {BASE2} passing base 2, {extra_tests} extra tests")
    return counts


def small_check(passes):
    stop = 10**6
    sieve = bytearray(b"\x01") * stop
    for p in range(2, isqrt(stop - 1) + 1):
        if sieve[p]:
            sieve[p*p::p] = bytes((stop - 1 - p*p) // p + 1)
    exceptions = []
    rejected = 0
    for n in range(9, stop, 2):
        if sieve[n]:
            continue
        if passes(n, 2):
            assert not passes(n, 3)
            exceptions.append(n)
        else:
            rejected += 1
    assert rejected == 421456 and len(exceptions) == 46 and exceptions[0] == 2047
    print(f"Below {stop}: {rejected} first rejected by 2 and {len(exceptions)} by 3")
    return exceptions


def replay(path, passes, primes, counts, exceptions, records):
    digest = hashlib.sha256()
    with path.open("rb") as source:
        for block in iter(lambda: source.read(1 << 20), b""):
            digest.update(block)
    if digest.hexdigest() != ARCHIVE_SHA256:
        raise ValueError("The ZIP differs from the archive identified by the published SHA-256")
    previous = 1
    found = Counter()
    jumps = []
    small = []
    witnesses = bytearray()
    first = {}
    with ZipFile(path) as archive, archive.open("2-SPRP-2-to-64.txt") as stream:
        for row, line in enumerate(stream, 1):
            n = int(line)
            assert previous < n < 2**64 and n % 2 and n > primes[-1], (row, n)
            previous = n
            assert passes(n, 2), (row, n, 2)
            for p in primes[1:]:
                if not passes(n, p):
                    break
            else:
                raise AssertionError(f"No prime witness through 37 at row {row}, n={n}")
            witnesses.append(p)
            found[p] += 1
            first.setdefault(p, n)
            if not jumps or p > jumps[-1][1]:
                jumps.append((n, p))
            if n < 10**6:
                small.append(n)
            if row % 2_000_000 == 0:
                print(f"Checked {row} entries", flush=True)
    assert len(witnesses) == BASE2 and small == exceptions
    assert jumps == records and first[19] == 4498414682539051
    assert hashlib.sha256(witnesses).hexdigest() == WITNESS_SHA256
    found[2] = TOTAL - len(witnesses)
    assert all(found[p] == counts[p] for p in primes)
    print(f"ZIP: all {len(witnesses)} entries, witness digest, 12 rows and record jumps match")


def main():
    if not __debug__:
        raise SystemExit("Run without -O so that all checks execute.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive", type=Path, metavar="ZIP",
                        help="check every listed input of 2-SPRP-2-to-64.zip")
    args = parser.parse_args()
    appendix = runpy.run_path(str(PAPER / "shared/sequence_checks.py"))
    passes = appendix["mr_pass"]
    primes = appendix["PRIMES"][:12]
    counts = table(primes)
    thresholds = appendix["threshold_rows"]
    assert thresholds[10][0] < 2**64 < thresholds[11][0] and primes[-1] == 37
    records = list(dict.fromkeys((n, q) for n, _, q in thresholds if n < 2**64))
    assert records[-1] == (3825123056546413051, 37)
    assert appendix["first_prime_witness"](4498414682539051) == 19
    assert thresholds[7][0] < 4498414682539051 < thresholds[8][0]
    exceptions = small_check(passes)
    if args.archive:
        replay(args.archive, passes, primes, counts, exceptions, records)
    else:
        print("Aggregate and example checks only. Use --archive ZIP to replay the public list.")


if __name__ == "__main__":
    main()
