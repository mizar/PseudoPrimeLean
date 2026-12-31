"""Check the interval cover for the logarithmic Miller–Rabin cutoff.

Python 3.9+, standard library and Git. Read committed Lean declarations in
one batch. Recompute the integer scores from the staircase heights. Take the
tail and gamma budgets and the bounds within middle intervals as inputs.
Check the rational comparisons and coverage. See check-fixed-short.py for
the separate calculation with signed kernels in the five parity intervals.
"""

from fractions import Fraction as F
from functools import lru_cache
from io import BytesIO
from math import comb, isqrt
from operator import mul
import re
from runpy import run_path
import subprocess

from maintain import MR, PROJECT, ROOT, lean_revision

if not __debug__:
    raise SystemExit("Run without -O so that all checks execute.")

arithmetic = run_path(str(ROOT / "check-arithmetic.py"))
short = run_path(str(ROOT / "check-fixed-short.py"))
UNIT = 10**20
floor, limit, slope, scale = (F(arithmetic["bounds"][k]) for k in
                              ("FixedFloor", "FixedLimit", "FixedAmplitude", "FixedScale"))


def numeric_rows(name):
    """Parse the rational entries in a shared table of the two editions."""
    lines = (ROOT / "shared" / f"fixed-{name}.tex").read_text("ascii").splitlines()
    return [tuple(map(F, re.findall(r"-?\d+(?:\.\d+)?", line))) for line in lines]


def log_upper(x):
    return arithmetic["log_interval"](x)[1]


def input_names():
    """List exactly the committed numeric files used below."""
    directory = MR.relative_to(PROJECT).as_posix()
    tree = lean_revision() + ":" + directory
    files = subprocess.check_output(["git", "ls-tree", "--name-only", tree], cwd=PROJECT)
    extra = ("FirstCell SmoothTable TwoGaps ThreeGaps BandScores "
             "BandFour BandFourTail BandFourSecond BandFourSecondTail Transition "
             "ArcEarly FixedBridge ArcUpper ArcLate").split()
    names = ["FixedShort" + suffix for suffix in extra] + ["GaussianCompressedCutoff"]
    numbered = (r"FixedShort(Low\w+|MidRow0[012]|(?:Arc|Box)\d+"
                r"|Entry(?:Adjust|Span|Scores)[012])\.lean")
    names += [n[:-5] for n in files.decode().splitlines() if re.fullmatch(numbered, n)]
    return sorted(names)


def read_sources():
    """Read the numeric inputs at a single revision, ignoring local Lean edits."""
    names = input_names()
    tree = lean_revision() + ":" + MR.relative_to(PROJECT).as_posix()
    request = "".join(f"{tree}/{name}.lean\n" for name in names).encode()
    out = BytesIO(subprocess.check_output(["git", "cat-file", "--batch"],
                                          input=request, cwd=PROJECT))
    sources = {}
    for name in names:
        header = out.readline().split()
        assert header[1] == b"blob", name
        data = out.read(int(header[2])).decode("utf-8")
        key = name.removeprefix("FixedShort")
        sources[key] = data if re.fullmatch(r"(Low|Mid)Row\d+", key) else " ".join(data.split())
        assert out.read(1) == b"\n"
    assert not out.read()
    return sources


def small_composites():
    """Check every odd composite below 3000, with trial division for the labels."""
    def passes(n, a):
        d = n-1
        while d % 2 == 0:
            d //= 2
        y = pow(a, d, n)
        if y == 1:
            return True
        while d < n-1:
            if y == n-1:
                return True
            y, d = y*y % n, 2*d
        return False

    logs = arithmetic["log_interval"]
    assert logs(3000)[0] > 8 and floor*logs(2047)[0]**2 > 3
    odd = [n for n in range(3, 3000, 2) if any(n % d == 0 for d in range(3, isqrt(n)+1, 2))]
    assert len(odd) == 1070 and [n for n in odd if passes(n, 2)] == [2047]
    assert 2047 == 23*89 and pow(3, 1023, 2047) == 1565 and not passes(2047, 3)
    print("Below 3000: of 1070 odd composites, only 2047 passes base 2. Base 3 rejects it.")


def smooth_products(src):
    """Count products by an additive binary cost and selections with repetition."""
    rows = re.findall(r"SmoothWindow (\d+) (\d+) := by exact smooth_window "
                      r"(\d+) (\d+) (\d+) (\d+) ", src["SmoothTable"])
    assert len(rows) == 87
    rows = [tuple(map(int, row)) for row in rows]
    counts = [1] * 25
    for cost in (1, 2, 3, 3, 4, 4, 5, 5):
        for j in range(cost, len(counts)):
            counts[j] += counts[j-cost]
    assert counts[12] == 483 and (2*counts[12])**2 == 933156
    primes = bytearray([1]) * (2**16 + 1)
    for p in range(2, isqrt(len(primes)-1) + 1):
        if primes[p]:
            primes[p*p::p] = bytes(len(primes[p*p::p]))
    assert arithmetic["log2"][0] > F("0.69") and floor == F("0.16")
    end = 13
    for s, u, t, n, i, h in rows:
        assert end == s < u and h <= 24 and h + t*i + 1 <= s
        cap = min(2**t, max(96, 16*(69*s)**2 // 10**6))
        assert 19 <= cap < len(primes) and 1 <= n <= sum(primes[20:cap+1])
        count = counts[h] * comb(n+i-1, i)
        assert (2*count)**2 > 2**u, s
        end = u
    assert end == 949 and end * F("0.69") > F("645.606")
    print("Smooth products: 87 adjacent windows from 2^13 to 2^949 (exclusive).")


@lru_cache(None)
def g_lower(a):
    return limit - slope*log_upper(1 + a/scale)/a


def rat(value):
    return F(value.replace(" ", ""))


def check_log_cut(l, t):
    assert t <= arithmetic["log_interval"](l**2 * g_lower(l))[0], (l, t)


def check_cut(l, m):
    assert m <= max(floor, g_lower(l)) * l**2, (l, m)


def log_tick(n, d):
    """Reproduce the 24 integer terms of twice the atanh series (PrimeLog20)."""
    a, b = n-d, n+d
    term, total = UNIT*a//b, 0
    for k in range(1, 49, 2):
        total += 2*term//k
        term = term*a*a//(b*b)
    return total


@lru_cache(maxsize=1)
def split_records():
    """Check each FixedShortAllocation weight with separate 40-place intervals."""
    one, scale = short["ONE"], short["S"]
    log2 = log_tick(2, 1)
    previous, records = 0, []
    for p, end, left, weight in short["powers"]():
        if p != previous:
            assert p > previous
            previous, e = p, 1
            k = p.bit_length()-1
            lo = k*log2 + log_tick(p, 1 << k)
            hi = lo + 100*(k+1)
        else:
            e += 1
        i, offset = divmod(3200*e*lo, UNIT)
        assert 3200*e*hi <= (i+1)*UNIT and 0 <= i < 38720
        d = isqrt(UNIT**2 * p**e)
        a, b = (2*lo*UNIT)//(d+1), -((-2*hi*UNIT)//d)
        y = a * offset // UNIT
        x = a - y
        loss = -((-2*a*3200*e*(hi-lo))//UNIT)
        err = b-a+2+loss
        # end-left = 100 log(p^e). Check the integer weights against
        # the true position in the subcell, without using lo or hi.
        u = one*(32*end-i) - left*32
        assert u.inside(0, 1)
        dx = one*x - weight*(one-u)*UNIT
        dy = one*y - weight*u*UNIT
        assert dx.magnitude() + dy.magnitude() <= err*scale
        records.append((p, *divmod(i, 32), x, y, err))
    assert len(records) == 16459
    return records


def check_scores(src, prefix, scores, budgets):
    """Evaluate every directScore from the heights, independently of the gains."""
    rows = {j for j, r, m in scores}
    assert (len(rows), len(scores)) == ((36, 955) if prefix == "low" else (3, 127))
    records = split_records()
    for j in sorted(rows):
        key = f"{prefix}Row{j}"
        source, = [s for n, s in src.items() if n.startswith(prefix.title()+"Row")
                   and "def " + key + " : ShortRow" in s]
        heights, energy, _ = short["unpack_row"](source, key)
        assert len(heights) == (1600 if prefix == "low" else 2100)
        # Direct dot products avoid assuming the packed-square computation.
        lag = [sum(map(mul, heights, heights[k:])) for k in range(1211)]
        assert lag[0] == energy and max(map(abs, lag)) == energy
        total, positive = 0, {}
        for p, k, t, x, y, err in records:
            z = (32-t)*lag[k] + t*lag[k+1]
            zz = z + lag[k+1]-lag[k]
            total += x*z + y*zz - err*32*energy
            positive[p] = positive.get(p, 0) + x*max(z, 0) + y*max(zz, 0)
        # min(r z, -z) = r z - (r+1) max(z,0). Subtract the positive
        # part only for prime bases above m, including all their powers.
        remaining = sum(positive.values())
        terms = iter(positive.items())
        p, term = next(terms)
        for m, r in sorted((m, r) for i, r, m in scores if i == j):
            assert 0 <= m <= 179871
            while p is not None and p <= m:
                remaining -= term
                p, term = next(terms, (None, 0))
            assert scores[j, r, m] == r*total - (r+1)*remaining, (prefix, j, r, m)
            if (j, r) in budgets:
                assert budgets[j, r][1] == 32*energy*UNIT
    print(f"{prefix}: {len(scores)} integer scores from {len(rows)} rows "
          f"and {len(records)} checked prime-power weights.")


def extract_scores(src, mid=False):
    """Collect signed row corrections d, denominators w and direct scores x."""
    text = " ".join(src.values())
    budgets = {}
    if mid:
        entries = [(j, "3", d, w) for j, d, w in re.findall(
            r"EntryBudget midRow(\d+) \(?(-?\d+)\)? (\d+)", text)]
        prefix = "mid"
    else:
        entries = re.findall(r"RowBudget lowRow(\d+) (\d+) \(?(-?\d+)\)? (\d+)", text)
        entries += re.findall(r"directScore lowRow(\d+) (\d+) m : ℝ\) \+ (\d+)\) / (\d+)", text)
        prefix = "low"
        weights = dict(re.findall(r"lowRow(\d+)\.W = (\d+)", text))
    for j, r, d, w in entries:
        assert int(w) > 0
        if not mid:
            assert int(w) == 32 * int(weights[j]) * 10**20
        key = int(j), int(r)
        budgets.setdefault(key, (int(d), int(w)))
        assert budgets[key] == (int(d), int(w))
    scores = {}
    for j, r, m, x in re.findall(rf"directScore {prefix}Row(\d+) (\d+) (\d+) = (-?\d+)", text):
        key = int(j), int(r), int(m)
        scores.setdefault(key, int(x))
        assert scores[key] == int(x)
    check_scores(src, prefix, scores, budgets)

    def value(j, r, m):
        d, w = budgets[j, r]
        return F(scores[j, r, m] + d, w)
    return value


# A cell is (left, right, cutoff, row). The two tests need not share cells.
ENDPOINTS = r" \((\d+ / \d+)\) \((\d+ / \d+)\) "


def ordinary_cells(src):
    """Read the early cells, then the independent closed spans after 102.90993."""
    single, triple = [], []

    def pair(l, h, m, j, k):
        single.append((l, h, m, j))
        triple.append((l, h, m, k))

    start = src["FirstCell"].split("theorem fixedShort_first_cells ")[1]
    a, b = re.search(r"LowInterval ([\d.]+) ([\d.]+)", start).groups()
    ends = [a] + re.findall(r"LowInterval.join \(b := ([\d.]+)\)", start) + [b]
    cuts = re.findall(r"LowInterval.of_rows \(m := (\d+)\)", start)
    assert len(ends) == 4 and len(cuts) == 3
    for l, h, m in zip(ends, ends[1:], cuts):
        pair(F(l), F(h), int(m), 0, 0)
    for name in ("LowStart", "LowBeforeBand"):
        for block in src[name].split("private theorem cell_")[1:]:
            l, h = re.search(r"LowInterval ([\d.]+) ([\d.]+)", block).groups()
            m = re.search(r"of_rows \(m := (\d+)\)", block)[1]
            j, k = re.findall(r"low_(zero|one|25)_bound_[13]", block)
            idx = {"zero": 0, "one": 1, "25": 25}
            pair(F(l), F(h), int(m), idx[j], idx[k])
    pattern = r"\(?low_1_score_(\d+)\)? \(?low_(\d+)_score_\1\)?" + ENDPOINTS
    for name in ("LowAfterBand", "Low34Cells", "Low36Cells"):
        for m, k, l, h in re.findall(pattern, src[name]):
            pair(rat(l), rat(h), int(m), 1, int(k))
    assert len(single) == len(triple) == 105, len(single)
    pattern = (r"RowBudget\.(single|triple) \(low_(\d+)_budget_([13]) hrh\) "
               r"low_\2_\1_(\d+)" + ENDPOINTS)
    for name, text in src.items():
        if not name.endswith("Span"):
            continue
        for kind, j, r, m, l, h in re.findall(pattern, text):
            assert (kind == "single") == (r == "1")
            target = single if kind == "single" else triple
            target.append((rat(l), rat(h), int(m), int(j)))
    return sorted(single), sorted(triple)


def check_chain(cells, start, stop):
    """All endpoints are exact. Each right endpoint equals the next left one."""
    end = F(start)
    for l, h in sorted(cells):
        assert end == l < h, (end, l, h)
        end = h
    assert end == F(stop), end


def exceptional_cells(src, value):
    """In two bands the single and family tests use b=4. The triple stays at 3."""
    bands = []
    gaps = []
    log4 = 2*F("0.6931471806")
    assert log_upper(4) <= log4
    for name, j, count, m1, m4, k in (("TwoGaps", 25, 13, 800, 800, 27),
                                      ("ThreeGaps", 34, 10, 1286, 1401, 36)):
        pattern = r"private theorem (gap|step)_(\d+) .*?: UniformCell ([\d.]+) ([\d.]+)"
        steps = re.findall(pattern, src[name])
        assert len(steps) == count
        left, right = F(steps[0][2]), F(steps[-1][3])
        bands.append((left, right))
        check_chain([(F(l), F(h)) for _, _, l, h in steps], left, right)
        check_cut(left, m1)
        assert value(1, 1, m1) > (right + log4)/2
        family = [(left, right, m4)] if k == 36 else [(left, F(71), m4), (F(71), right, 809)]
        for l, h, m in family:
            check_cut(l, m)
            assert value(k, 4, m) > 8*h/3
        for kind, cutoff, a, b in steps:
            l, h, m = F(a), F(b), int(cutoff)
            check_cut(l, m)
            y = value(j, 3, m)
            if kind == "step":
                assert y > 2*h
            else:
                assert 2*l < y < 2*h
                gaps.append((j, l, h, m))
    assert gaps == [row[:4] for row in arithmetic["band_table"]("rows")]
    assert 2*F("70.6733") < value(25, 3, 811) < F("141.346602") < 2*F("70.67381")
    print("Two bands: 2 single and 3 family tests. Uniform triples: 18 ordinary steps "
          "and exactly the 5 parity intervals in the paper.")
    return bands


def check_low(src):
    value = extract_scores(src)
    bands = exceptional_cells(src, value)
    single, triple = ordinary_cells(src)
    assert len(single) == 105 + 31 and len(triple) == 105 + 685
    log3 = F("1.0986122888")
    assert log_upper(3) < log3
    minima = []
    for cells, r in ((single, 1), (triple, 3)):
        check_chain([(l, h) for l, h, _, _ in cells] + bands, "24.5", "645.606")
        assert cells[104][1] == cells[105][0] == F("102.90993")
        margins = []
        for l, h, m, j in cells:
            check_cut(l, m)
            cost = (h + log3)/2 if r == 1 else 2*h
            margins.append((value(j, r, m) - cost, l, h, m, j))
        delta, l, h, m, j = min(margins)
        k = delta*10**11 // 1
        assert 0 < k < delta*10**11 < k+1
        minima.append((r, len(cells), l, h, j, m, k, k+1))
        if r == 1:
            # The published table uses a rational upper bound for log 3.
            # The difference to the true margin is constant across the row.
            lo, hi = arithmetic["log_interval"](3)
            assert F("1.09861228866810") < lo <= hi < F("1.09861228866812")
            assert (value(j, r, m)*10**11 // 1, (h+log3)*10**11/2) == (15245502119559, 15245502114440)
            assert 5126 < (delta+(log3-hi)/2)*10**11 <= (delta+(log3-lo)/2)*10**11 < 5127
        else:
            assert (value(j, r, m)*10**11 // 1, 2*h*10**11) == (72980252001175, 72980252000000)
        print(f"r={r}: {len(cells)} cells, minimum at row {j}, m={m}, "
              f"margin in ({k}, {k+1}) x 10^-11.")
    assert minima == numeric_rows("low-minima")


def check_transition(src):
    assert g_lower(F("645.606")) > F("0.25000002")
    rows = re.findall(r"⟨\d+, \d+, (\d+), (\d+), (\d+), (\d+), \[",
                      src["GaussianCompressedCutoff"])
    assert len(rows) == 166
    cells = re.findall(r"compressed_step hn ho hc hg (\d+)" + ENDPOINTS, src["Transition"])
    assert [int(i) for i, _, _ in cells] == [40, 51, 55, 58, 59, 61, 63, 64, 65]
    joins, table = [], []
    for idx, a, b in cells:
        l, h = rat(a), rat(b)
        u, v, s, t = map(int, rows[int(idx)])
        lo = g_lower(l)
        hi = limit - slope*arithmetic["log_interval"](1 + l/scale)[0]/l
        c = F(s, 2*t)**2
        gap = (lo - c)*10**8 // 1
        assert h == F(u, v) and 0 < gap == (hi - c)*10**8 // 1
        table.append((int(idx), h, F(s, t), gap))
        joins.append((l, h))
    assert table == numeric_rows("transition-rows")
    check_chain(joins, "679.09025", "727.75")
    print("Transition: quarter bound at 645.606 and 9 cumulative Gaussian bounds.")


def psi_lower():
    """Prove the lower bound between jumps by checking every left limit."""
    limit = 10**6
    assert log_upper(179871) < F("12.1") and arithmetic["log_interval"](limit)[0] > F("13.8155")
    marked = bytearray(limit+1)
    events = []
    log2 = log_tick(2, 1)
    for p in range(2, limit+1):
        if marked[p]:
            continue
        if p*p <= limit:
            marked[p*p::p] = bytes([1])*((limit-p*p)//p+1)
        k = p.bit_length()-1
        lo = k*log2 + log_tick(p, 1 << k)
        q = p
        while q <= limit:
            events.append((q, lo))
            q *= p
    assert len(events) == 78734
    events.append((limit, 0))
    mass = previous = checks = 0
    for q, lo in sorted(events):
        assert previous < q
        if q > 179871:
            # mass <= 10^20 psi(q-). Squaring after taking the positive
            # part tests (q - psi(q-))/sqrt(q) < 179/250 = 0.716.
            assert (250*max(q*UNIT-mass, 0))**2 < 179**2*q*UNIT**2, q
            checks += 1
        mass += lo
        previous = q
    assert checks == 62276
    print("psi: 62275 left limits and the endpoint 10^6 give the lower bound -0.716.")


def check_middle(src, value):
    """Check all initial scores and recover every fixed and moving cutoff."""
    assert log_upper(420) < F("6.05")
    assert F("0.0462") + F("1.0462")/420 < F("0.049")
    assert F("13.8155") < arithmetic["log_interval"](10**6)[0]
    entry = []
    for j in range(3):
        cuts = re.findall(rf"h\.span entry_{j}_(\d+)" + ENDPOINTS, src[f"EntrySpan{j}"])
        for m, a, b in cuts:
            l, h = rat(a), rat(b)
            assert 2000 <= int(m) <= 179871
            check_cut(l, int(m))
            assert value(j, 3, int(m)) > 2*h
            entry.append((l, h))
    assert len(entry) == 122
    check_chain(entry, "727.75", "841.56644")
    table = [(entry[0][0], entry[-1][1], len(entry), 0)]

    # An individual fixed cut beyond the direct prefix has a log and sqrt enclosure.
    # A moving cell k uses t = k/100 to (k+1)/100, except at the four boundary cells.
    spans = r"MassSpan SignedMassAbove ([\d.]+) ([\d.]+)"
    cells = (r"private theorem cell(\d+) \(hrh : RiemannHypothesis\) : MassSpan SignedMassAbove "
             r"\(\((\d+ / \d+) : ℚ\) : ℝ\) \(\((\d+ / \d+) : ℚ\) : ℝ\)")
    window = r"cut_window (\d+) \d+" + 4*r" \((\d+(?: / \d+)?)\)"
    fixed, moving = [], {}
    for name, source in src.items():
        if not re.fullmatch(r"(Arc|Box)\d+", name):
            continue
        parts = re.findall(cells, source)
        if not parts:
            a, b = re.search(spans, source).groups()
            edge = r"\.arc_(?:grid|initial) \(a := ([\d.]+)\) \(b := ([\d.]+)\)"
            x, y = re.search(edge, source).groups()
            if name == "Box179931":
                assert F(a) == F("841.56644") and F(b) == F("841.8398")
                check_log_cut(F(a), F(x))
                table.append((F(a), F(b), 1, 0))
                assert x == y == "12.10033" and arithmetic["log_interval"](179931)[1] < F(x)
                assert F(x) < arithmetic["log_interval"](179932)[0]
            else:
                assert int(name[3:]) not in moving
                moving[int(name[3:])] = (F(a), F(b), F(x), F(y))
        elif name.startswith("Box"):
            bounds = re.findall(window, source)
            assert len(bounds) == len(parts)
            for (m, a, b), (n, lo, hi, c, d) in zip(parts, bounds):
                assert m == n and 0 <= rat(lo) <= rat(hi)
                assert rat(lo)**2 <= int(m) <= rat(hi)**2
                x, y = arithmetic["log_interval"](int(m))
                assert rat(c) <= x <= y <= rat(d)
                check_cut(rat(a), int(m))
                fixed.append((rat(a), rat(b)))
        else:
            for k, a, b in parts:
                assert int(k) not in moving
                moving[int(k)] = (rat(a), rat(b), F(k)/100, (F(k)+1)/100)

    check_chain(fixed, "1951.3281", "4264.93246")
    assert len(fixed) == 573 and len(moving) == 306
    table.append((min(fixed)[0], max(fixed)[1], len(fixed), 0))
    for first, last, l, h in ((1210, 1381, "841.8398", "1951.3281"),
                              (1539, 1608, "4264.6881", "6023.822"),
                              (1666, 1729, "7999.435", "11003.2907")):
        block = []
        for k in range(first, last+1):
            a, b, x, y = moving.pop(k)
            assert F(k, 100) <= x <= y <= F(k+1, 100)
            check_log_cut(a, x)
            check_log_cut(b, y)
            block.append((a, b))
        check_chain(block, l, h)
        table.append((F(l), F(h), 0, len(block)))
    assert not moving and sorted(table) == numeric_rows("middle-spans")
    print("Middle: 122 entry scores, 1 short fixed interval, 573 integer cuts "
          "and 306 moving intervals. All log-height endpoints checked.")


def check_high(src):
    def span(name):
        match = re.search(r"MassSpan SignedMassAbove ([\d.]+) ([\d.]+)", src[name])
        return tuple(map(F, match.groups()))

    names = "EntrySpan0 EntrySpan1 EntrySpan2 Box179931 ArcEarly FixedBridge".split()
    check_chain([span(name) for name in names], "727.75", "4264.93246")
    a, b = span("ArcUpper")
    assert a <= F("4264.93246") and 6000 <= b
    a, b = span("ArcLate")
    assert a <= 8000 and 11000 <= b

    # The tangent upper bound on log leaves a quadratic in L-a.
    alpha = F("0.519674")
    for a, c, q in ((6000, F("12.3"), F("6.984")), (11000, F(8), F("7.589"))):
        assert log_upper(1 + a/scale) < q

        def difference(t):
            L = a + t
            return limit*L**2 - slope*L*(q + F(t, a)) - (alpha*L - c)**2

        quadratic, linear, constant = arithmetic["coefficients"](difference)
        assert quadratic > F("0.00075") and linear > F("4.59") and constant > 135
    assert g_lower(16044) > F("0.269866")
    assert g_lower(59637) > F(arithmetic["bounds"]["QuadraticCoefficient"])
    print("Middle and high ranges: 8 spans, 2 affine comparisons, 2 constant cutoffs.")


if __name__ == "__main__":
    data = read_sources()
    small_composites()
    smooth_products(data)
    check_low(data)
    check_transition(data)
    psi_lower()
    check_middle(data, extract_scores(data, mid=True))
    check_high(data)
