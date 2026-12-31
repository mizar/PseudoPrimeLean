"""Generate paper inputs from shared data and committed Lean sources."""
import argparse
import csv
from fractions import Fraction
from functools import lru_cache
import hashlib
import json
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parent
PROJECT = ROOT.parents[1]
MR = PROJECT / "PseudoPrime/PrimeTestBounds/MillerRabin"
SHARED = ROOT / "shared"
SOLUTION = (
    ROOT.parents[1]
    / "ComparatorChallenges/PrimeMillerRabinWitness/PrimeMillerRabinWitnessSolution.lean"
)
CRITERION = SOLUTION.with_name("PrimeMillerRabinWitnessCriterion.lean")
CHEBYSHEV = PROJECT / "ComparatorChallenges/Chebyshev"
CONTENTS = SHARED / "contents.tex"
STATUS = ROOT / "translation-status.json"


@lru_cache(maxsize=1)
def lean_revision():
    """Resolve HEAD once so all quotations in one run refer to the same commit."""
    return subprocess.check_output(
        ["git", "rev-parse", "--verify", "HEAD^{commit}"], cwd=PROJECT, text=True
    ).strip()


def read(path):
    if path.is_relative_to(ROOT):
        return path.read_text(encoding="utf-8")
    name = path.relative_to(PROJECT).as_posix()
    data = subprocess.check_output(
        ["git", "cat-file", "blob", f"{lean_revision()}:{name}"], cwd=PROJECT,
    )
    return data.decode("utf-8").replace("\r\n", "\n")


def declarations(source, names):
    result = {}
    for name in names:
        match = re.search(
            rf"^(?:private )?(?:theorem|abbrev|(?:noncomputable )?def) "
            rf"{re.escape(name)}(?=[\s:(]).*?(?=\n\n|\Z)",
            source,
            re.MULTILINE | re.DOTALL,
        )
        if not match:
            raise ValueError(f"Missing Lean declaration: {name}")
        result[name] = match.group() + "\n"
    return result


def check_band_spectrum(j, energy, line):
    """Round the committed divided differences outwards, including the slope's sign."""
    name = "bandBox" + j
    block = declarations(read(MR / f"FixedShortBandBox{j}.lean"), [name])[name]
    pairs = re.findall(r"⟨(-?\d+), (-?\d+)⟩", block)
    rho, slope, second, third, inv = [
        (Fraction(int(a), 10**40), Fraction(int(b), 10**40)) for a, b in pairs
    ]
    if not inv[0] <= 1/slope[1] <= 1/slope[0] <= inv[1] < 0:
        raise ValueError(f"Unexpected reciprocal of slope on row {j}")
    root_source = read(MR / f"FixedShortBandRoot{j}.lean")
    a, b = [Fraction(int(x), 10**44) for x in re.findall(r"(\d+) / 10 \^ 44", root_source)]
    if not (b-a == Fraction(1, 10**44) and 0 < rho[0] <= a*a < b*b <= rho[1]):
        raise ValueError(f"Inconsistent spectral root for row {j}")
    c = [Fraction(energy, 10**24)*v*v for v in inv]
    u = [x*y for x in second for y in inv]
    v = [x*y for x in third for y in inv]
    expected = [int(j)]
    for interval in (rho, c, u, v):
        expected += [Fraction((min(interval)*1000)//1, 1000),
                     Fraction(-((-max(interval)*1000)//1), 1000)]
    if list(map(Fraction, re.findall(r"-?\d+(?:\.\d+)?", line)))[:-1] != expected:
        raise ValueError(f"Stale spectral enclosures for FixedShort row {j}")


def check_fixed_short_table():
    """Match the intervals, signed masses and outward rounding to the committed inputs."""
    intervals = re.findall(
        r"BandAux lowRow(\d+)\.mainTest ([\d.]+) ([\d.]+) (\d+) ",
        read(MR / "FixedShortThroughBands.lean"),
    )
    bounds = re.findall(
        r"(\d+) / 10000 ≤ bandMass lowRow(\d+) a (\(-1\)|1) (\d+)",
        read(MR / "FixedShortThroughBandMass.lean"),
    )
    if len(intervals) != 5 or len(bounds) != 10:
        raise ValueError("Expected five FixedShort intervals and ten signed bounds")
    table = read(SHARED / "fixed-band-rows.tex").splitlines()
    if len(table) != len(intervals):
        raise ValueError("Wrong number of band comparisons")
    for i, (row, left, right, cutoff) in enumerate(intervals):
        values = []
        for offset, sign in enumerate(("(-1)", "1")):
            numerator, index, s, m = bounds[2 * i + offset]
            if (index, s, m) != (row, sign, cutoff):
                raise ValueError(f"Inconsistent FixedShort data for cutoff {cutoff}")
            whole, fraction = divmod(int(numerator), 10000)
            values.append(f"{whole}.{fraction:04d}")
        fields = [row, f"[{left},{right}]", cutoff, *values]
        if table[i].split(" & ")[:5] != [rf"\({field}\)" for field in fields]:
            raise ValueError(f"Stale FixedShort interval or mass at {cutoff}")

    # bandScale converts the integer endpoints to reals. The fields W and G
    # are the energy and the upper bound for W times the main gamma contribution.
    if not re.search(r"def bandScale : ℤ :=\s*10 \^ 40\b", read(MR / "FixedShortBandJet.lean")):
        raise ValueError("Unexpected FixedShort interval scale")
    fields = re.findall(r"^  (\w+) : [ℕℤ]$", read(MR / "FixedShortRow.lean"), re.M)
    if fields[:8] != ["n", "s", "packed", "A", "W", "D", "m", "G"]:
        raise ValueError("Unexpected ShortRow layout")
    limits = read(SHARED / "fixed-band-limits.tex").splitlines()
    spectrum = read(SHARED / "fixed-band-spectrum.tex").splitlines()
    if len(limits) != 2 or len(spectrum) != 2:
        raise ValueError("Expected two band enclosures")
    for j, line, spectral_row in zip(("25", "34"), limits, spectrum):
        name = "bandLimits" + j
        block = declarations(read(MR / f"FixedShortBandLimits{j}.lean"), [name])[name]
        center_gamma = [Fraction(int(n)*10**int(e), 10**40)
                        for n, e in re.findall(r"(-?\d+) \* 10 \^ (\d+)", block)]
        row_name = "lowRow" + j
        source = read(MR / f"FixedShortLowRow{j}.lean")
        definition = declarations(source, [row_name])[row_name]
        values = definition.split("⟨")[1].split("⟩")[0].split(",")
        check_band_spectrum(j, int(values[4]), spectral_row)
        gamma = Fraction(int(values[7]), int(values[4]))
        upper = Fraction(-((-gamma*10**8)//1), 10**8)
        expected = [int(j), *center_gamma, upper]
        if len(expected) != 6 or list(map(Fraction, re.findall(r"-?\d+(?:\.\d+)?", line))) != expected:
            raise ValueError(f"Stale origin or gamma bound for FixedShort row {j}")
    for edition in ("ja", "en"):
        source = read(ROOT / edition / "sections/fixed-short.tex")
        for part in ("spectrum", "limits", "rows"):
            if source.count(r"\input{shared/fixed-band-" + part + "}") != 1:
                raise ValueError(f"Missing FixedShort {part} in {edition}")
        source = read(ROOT / edition / "sections/global-bounds.tex")
        if source.count(r"\input{shared/bit-counts}") != 1:
            raise ValueError(f"Missing prime-base counts in {edition}")


def check_one_fifth_table():
    """Read the cited three corrections from the committed list of local anchors."""
    source = read(MR / "LocalEvenAnchors.lean")
    definition = declarations(source, ["localEvenAnchors"])["localEvenAnchors"]
    anchors = {(int(b), Fraction(int(num), int(den))) for b, num, den in
               re.findall(r"\((\d+),\s*(\d+)\s*/\s*(\d+),\s*\d+\)", definition)}
    table = read(SHARED / "one-fifth-table.tex")
    body = table.split(r"\midrule", 1)[1].split(r"\bottomrule", 1)[0]
    rows = [re.findall(r"\d+(?:/\d+)?", line) for line in body.strip().splitlines()]
    if [row[2] for row in rows] != ["8", "16", "32"]:
        raise ValueError("Expected the three one-fifth anchors at 8, 16 and 32")
    if any((int(row[2]), Fraction(row[3])) not in anchors for row in rows):
        raise ValueError("The one-fifth table differs from localEvenAnchors")


def check_quarter_table():
    """Match all nine rows to the inputs used in the committed interval proofs."""
    table = read(SHARED / "quarter-comparisons.tex")
    rows = [list(map(Fraction, line.strip().removesuffix(r"\\").split("&")))
            for line in table.splitlines() if line.strip()[:1].isdigit()]
    if len(rows) != 9 or any(len(row) != 7 for row in rows):
        raise ValueError("Expected nine quarter-square rows with seven entries each")

    # The two left comparisons share a logarithm. The right endpoint has its own.
    names = ["log_square_42_upper", "quarter_psi08_gap_box", "quarter_psi08_gap_left",
             "quarter_psi08_gap_right"]
    log, box, left, right = declarations(read(MR / "QuarterPsi08Certificates.lean"), names).values()
    if ("Set.Icc 37 42" not in box or "quarterPsi08Gap 42" not in left
            or "quarterPsi08Gap (533 / 2)" not in right):
        raise ValueError("The endpoints of the early quarter-square proof changed")
    if [row[:2] for row in rows[:3]] != [[37, 42], [42, 42], [Fraction(533, 2)]*2]:
        raise ValueError("Stale early radii in the quarter-square table")
    log_bound = re.findall(r"≤ (\d+) / (\d+)", log.split(":= by")[0])
    early = []
    for proof in (box, left):
        powers = re.findall(r"have hp[012] : .*? ≤ (\d+) / (\d+) :=", proof)
        early.append(log_bound + powers)
    early.append(re.findall(r"let [lPST] : ℝ := (\d+) / (\d+)", right))
    for i, inputs in enumerate(early):
        values = [Fraction(int(p), int(q)) for p, q in inputs]
        paper = [x/scale for x, scale in zip(rows[i][2:6], (10**5, 10**10, 10**10, 10**10))]
        if values != paper:
            raise ValueError(f"Changed logarithm or power in quarter-square row {i+1}")

    # The six square-recovery proofs already use the integer scales of the printed table.
    low = read(MR / "QuarterUniform532.lean")
    high = read(MR / "QuarterUniform556.lean")
    for a, b, ell, p, s, t, _ in rows[3:]:
        name = f"square_radius_{a}_{b}"
        proof = declarations(low if b <= 270 else high, [name])[name]
        values = re.findall(r"\(([LPQV]) :=\s*\((\d+) / (\d+)\)\)", proof)
        expected = [("L", str(ell), "100000")] + [
            (key, str(x), "10000000000") for key, x in zip("PQV", (p, s, t))
        ]
        if values != expected:
            raise ValueError(f"Quarter-square table disagrees with {name}")


def chebyshev_excerpts():
    """Print both committed proofs, checking their statements against the challenge."""
    names = ("psi_sinc", "theta_sinc")
    solution = declarations(read(CHEBYSHEV / "ChebyshevSolution.lean"), names)
    criterion = declarations(read(CHEBYSHEV / "ChebyshevCriterion.lean"), names)
    for name in names:
        # These two proofs are direct terms, without a 'by' block.
        signature, marker, proof = solution[name].partition(":=")
        expected, delimiter, _ = criterion[name].partition(":=")
        if not (marker and delimiter and proof.strip()) or signature.split() != expected.split():
            raise ValueError(f"Chebyshev criterion and solution differ for {name}")
    return solution


def interval_table():
    """Typeset the 111 comparison rows in two columns, in coefficient order."""
    with (SHARED / "coefficient-intervals.csv").open(encoding="utf-8", newline="") as stream:
        data = list(csv.DictReader(stream))
    if [r["coefficient"] for r in data] != [f"0.{k}" for k in range(160, 271)]:
        raise ValueError("Expected one row for each coefficient from 0.160 to 0.270")
    columns = ("coefficient", "log_limit", "join_from", "reported_limit")
    methods = dict(zip(("nested", "location", "five", "four", "cutoff"), "ABCDE"))
    rows = []
    for row in data:
        fields = [row[key] for key in columns]
        if not all(re.fullmatch(r"\d+(?:\.\d+)?", s) for s in fields):
            raise ValueError(f"Invalid interval record: {row}")
        key = row["method"]
        fields[-1] += rf"\hyperlink{{calc:{key}}}{{\textsuperscript{{{methods[key]}}}}}"
        rows.append(" & ".join(fields))
    split = len(rows) // 2
    left = rows[:split] + [" & " * (len(columns) - 1)]
    lines = []
    for i, (first, second) in enumerate(zip(left, rows[split:]), 1):
        lines.append(first + " & " + second + r"\\%")
        if i % 5 == 0:
            lines.append(r"\addlinespace[1.5pt]%")
    return "\\newcommand{\\PaperCoefficientRows}{%\n" + "\n".join(lines) + "\n}\n"


def check_bit_lemmas(source, theorem, coefficient):
    """Check the two proof paths described in Appendix D.5 in the committed solution."""
    dependencies = {
        "log_le_of_lt_two_pow": ("0.6931471808", "Real.log_two_lt_d9"),
        "base_le_bit_cutoff": (coefficient, "log_le_of_lt_two_pow", "Nat.le_div_iff_mul_le"),
        "bit_square_bound": ("(k : ℤ) ^ 2 + 2 ≤ 2 * 2 ^ k",),
        "bit_bound_lt": ("bit_square_bound", "Nat.div_lt_iff_lt_mul"),
        "bit_cutoff_lt": ("bit_bound_lt",),
    }
    helpers = declarations(source, dependencies)
    for name, terms in dependencies.items():
        body = "".join(helpers[name].split())
        for term in terms:
            if "".join(term.split()) not in body:
                raise ValueError(f"Appendix D.5: {name} no longer uses {term}")
    for name in ("prime_millerRabin_027006127589021_criterion", "base_le_bit_cutoff",
                 "bit_cutoff_lt", "strongMillerRabin_of_prime_of_not_dvd"):
        if name not in theorem:
            raise ValueError(f"Proposition 9.1 no longer uses {name}")


def generated_files():
    check_fixed_short_table()
    check_one_fifth_table()
    check_quarter_table()
    bounds = json.loads(read(SHARED / "bounds.json"))
    declarations_to_print = bounds.pop("ComparatorTheorems")
    names = [
        "IsStrongMillerRabinProbablePrime",
        "strongMillerRabin_of_prime_of_not_dvd",
        *declarations_to_print,
    ]
    config = json.loads(read(CRITERION.with_suffix(".json")))
    if config["theorem_names"] != [f'{config["solution_module"].rsplit(".", 1)[0]}.{n}'
                                   for n in declarations_to_print]:
        raise ValueError("Paper criteria differ from the Comparator configuration")
    source = read(SOLUTION)
    solution = declarations(source, names)
    criterion = declarations(read(CRITERION), names)
    for name in names:
        solution_claim = solution[name].split(":= by", 1)[0]
        criterion_claim = criterion[name].split(":= by", 1)[0]
        if re.sub(r"\s+", "", solution_claim) != re.sub(r"\s+", "", criterion_claim):
            raise ValueError(f"Criterion and solution differ for {name}")
    bit = "prime_millerRabin_criterion_of_lt_two_pow"
    bit_claim = (
        f"theorem {bit} {{n k : ℕ}} (hk1 : 2 ^ (k - 1) < n) (hk : n < 2 ^ k) (ho : Odd n) : "
        "(∀ p : ℕ, p.Prime → p ≤ max 2 (k * k * 13 / 100) → IsStrongMillerRabinProbablePrime n p) ↔ "
        "n.Prime"
    )
    if "".join(solution[bit].split(":= by", 1)[0].split()) != "".join(bit_claim.split()):
        raise ValueError("Proposition 9.1 differs from the Lean bit-length criterion")
    for theorem, expected in (
        ("prime_millerRabin_027007_gaussian_criterion",
         ("GaussianCoefficient", "GaussianAmplitude", "GaussianScale")),
        ("prime_millerRabin_027006127589021_criterion", ("QuadraticCoefficient",)),
        ("prime_millerRabin_025_L67909025_criterion", ("QuarterLimit", "QuarterCoefficient")),
        ("prime_millerRabin_fixedShort_criterion", ("FixedFloor", "FixedLimit", "FixedAmplitude", "FixedScale")),
    ):
        statement = solution[theorem].split(":= by", 1)[0]
        compact_statement = re.sub(r"\s+", "", statement)
        for key in expected:
            if bounds[key] not in compact_statement:
                raise ValueError(f"{theorem} no longer agrees with {key}")
    check_bit_lemmas(source, solution[bit], bounds["QuadraticCoefficient"])
    solution.update(declarations(source, ["grh"]))
    solution.update(chebyshev_excerpts())
    forms = PROJECT / "PseudoPrime/AnalyticNumberTheory/GRH/EquivalentForms.lean"
    solution.update(declarations(read(forms), ["DirichletLZerosOnLine", "oaiTrivialZeros", "OAIGRH"]))
    fields = forms.parents[1] / "NumberField/EquivalentForms.lean"
    solution.update(declarations(read(fields.with_name("ERH.lean")), ["ExtendedRiemannHypothesis"]))
    solution.update(declarations(read(fields), [
        "AlpogeERH", "OAICriticalLine", "IsDedekindZeta", "OAIERH",
    ]))
    macros = "% Generated by maintain.py.\n" + "".join(
        "\\newcommand{\\MR" + key + "}{" + value + "}\n"
        for key, value in bounds.items()
    )
    generated = {
        SHARED / "generated-results.tex": macros,
        SHARED / "coefficient-rows.tex": interval_table(),
    }
    fixed = "prime_millerRabin_fixedShort_criterion"
    signature = criterion[fixed].split(":= by", 1)[0].rstrip()
    generated[SHARED / "generated" / f"{fixed}.statement.lean.txt"] = signature + "\n"
    for name, value in solution.items():
        generated[SHARED / "generated" / f"{name}.lean.txt"] = value
    return generated


def source_files(edition, path, seen):
    if path in seen:
        return
    seen.add(path)
    for name in re.findall(r"\\PaperInput\{((?:sections|appendices)/[^}]+)\}", read(path)):
        source = name if name.endswith(".tex") else name + ".tex"
        source_files(edition, ROOT / edition / source, seen)


def check_citations():
    """Check active manuscript sources before typesetting. The final pass checks the aux file."""
    entries = re.findall(r"\\bibitem(?:\[[^\]]+\])?\{([^}]+)\}", read(SHARED / "references.tex"))
    duplicates = sorted({key for key in entries if entries.count(key) > 1})
    if not entries or duplicates:
        raise ValueError(f"Expected unique bibliography keys, duplicates: {duplicates}")
    for edition in ("ja", "en"):
        body = ROOT / edition / f"MR_Paper_{edition.upper()}.tex"
        if r"\input{shared/references}" not in read(body):
            raise ValueError(f"Missing shared bibliography in {body}")
        sources = {body, ROOT / edition / "abstract.tex"}
        source_files(edition, CONTENTS, sources)
        cited = set()
        for path in sources:
            active = re.sub(r"(?m)(?<!\\)%.*$", "", read(path))
            for group in re.findall(r"\\cite(?:\[[^\]]+\])?\{([^}]+)\}", active):
                cited.update(key.strip() for key in group.split(","))
        missing = sorted(cited - set(entries))
        if missing:
            raise ValueError(f"{edition}: undefined citations: {missing}")
        print(f"{edition}: all {len(cited)} cited keys found in {len(entries)} references.")


def section_revision(edition, name):
    if name == "abstract":
        entries = [
            f"{edition}/MR_Paper_{edition.upper()}.tex",
            f"{edition}/abstract.tex",
            f"{edition}/fonts.tex",
            f"{edition}/names.tex",
        ]
    else:
        entries = [f"{edition}/{name}.tex"]
    files = set()
    for entry in entries:
        source_files(edition, ROOT / entry, files)
    return digest(files)


def digest(files):
    combined = hashlib.sha256()
    # pathlib orders paths differently on Windows and POSIX.
    def path_order(path):
        parts = path.relative_to(PROJECT).parts
        return tuple(part.casefold() for part in parts), parts

    for path in sorted(files, key=path_order):
        key = (path.relative_to(ROOT).as_posix() if path.is_relative_to(ROOT)
               else "project/" + path.relative_to(PROJECT).as_posix())
        combined.update(key.encode())
        combined.update(b"\0")
        combined.update(path.read_bytes() if path.suffix == ".pdf" else read(path).encode())
        combined.update(b"\0")
    return combined.hexdigest()


def revisions(generated):
    inputs = re.findall(r"\\PaperInput\{([^}]+)\}", read(CONTENTS))
    names = ["abstract", *inputs]
    shared_revision = digest([
        *SHARED.glob("*.tex"), *SHARED.glob("*.py"), *SHARED.glob("*.csv"), SHARED / "bounds.json",
        *ROOT.glob("figures/*.py"), *ROOT.glob("figures/*.csv"),
        *ROOT.glob("figures/*.pdf"), *ROOT.glob("figures/*.svg"),
        MR / "CoefficientRefinement.lean", MR / "CoefficientSteps.lean",
        MR / "GaussianCompressedCutoff.lean",
    ])
    lean_revision = hashlib.sha256(
        "".join(content for path, content in sorted(generated.items()) if path.suffix == ".txt").encode()
    ).hexdigest()
    result = {"shared": shared_revision, "comparator_excerpts": lean_revision, "sections": {}}
    for name in names:
        result["sections"][name] = {
            edition: section_revision(edition, name) for edition in ("ja", "en")
        }
    return result


def check_figures():
    """Redraw every published plot without replacing the distributed vector files."""
    from importlib import import_module
    import os
    import sys
    from tempfile import TemporaryDirectory

    figures = ROOT / "figures"
    directory = PROJECT / ".tmp"
    directory.mkdir(exist_ok=True)
    sys.path.insert(0, str(figures))
    stale = []
    with TemporaryDirectory(prefix="mr-figures-", dir=directory) as name:
        target = Path(name)
        os.environ.setdefault("MPLCONFIGDIR", str(target / "matplotlib"))
        for stem in ("gaussian_bounds", "oeis_mr_bounds", "low_mr_envelope", "coefficient_intervals"):
            import_module("plot_" + stem).main(target)
            for suffix in (".svg", ".pdf"):
                output = target / (stem + suffix)
                saved = figures / output.name
                if not saved.is_file():
                    stale.append(saved.name)
                    continue
                if suffix == ".svg":
                    same = saved.read_text(encoding="utf-8") == output.read_text(encoding="utf-8")
                else:
                    same = saved.read_bytes() == output.read_bytes()
                if not same:
                    stale.append(saved.name)
    if stale:
        raise SystemExit("Figure output differs: " + ", ".join(stale))
    print("All four pairs of PDF and SVG figures agree with the plotting scripts.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--generate", action="store_true")
    mode.add_argument("--check-generated", action="store_true",
                      help="check generated files without changing or certifying the human review record")
    mode.add_argument("--check-figures", action="store_true",
                      help="redraw the four figures under .tmp and compare both PDF and SVG")
    mode.add_argument("--check", action="store_true")
    mode.add_argument("--record-review", action="store_true")
    parser.add_argument("--section", action="append", default=[])
    args = parser.parse_args()
    if args.section and not args.record_review:
        parser.error("--section requires --record-review")
    if args.check_figures:
        check_figures()
        return
    files = generated_files()
    if args.generate:
        for path, source in files.items():
            if path.is_file() and read(path) == source:
                continue
            path.parent.mkdir(exist_ok=True)
            path.write_text(source, encoding="utf-8", newline="\n")
        return
    stale = [path.relative_to(ROOT) for path, source in files.items() if not path.is_file() or read(path) != source]
    if stale:
        parser.exit(1, "Run --generate for: " + ", ".join(map(str, stale)) + "\n")
    check_citations()
    if args.check_generated:
        print(f"All {len(files)} generated inputs agree with the source files.")
        return
    current = revisions(files)
    if args.record_review:
        if args.section:
            status = json.loads(read(STATUS))
            for name in args.section:
                if name in current["sections"]:
                    status["sections"][name] = current["sections"][name]
                elif name in ("shared", "comparator_excerpts"):
                    status[name] = current[name]
                else:
                    parser.error(f"Unknown review unit: {name}")
            current = status
        STATUS.write_text(json.dumps(current, indent=2) + "\n", encoding="utf-8")
        return
    previous = json.loads(read(STATUS))
    changes = [name for name in ("shared", "comparator_excerpts") if previous.get(name) != current[name]]
    previous_sections = previous.get("sections", {})
    for name, revision in current["sections"].items():
        recorded = previous_sections.get(name)
        changed_editions = [
            edition for edition, value in revision.items()
            if not isinstance(recorded, dict) or recorded.get(edition) != value
        ]
        if changed_editions:
            changes.append(f"{name} ({', '.join(changed_editions)})")
    if changes:
        parser.exit(1, "Paper inputs need review: " + ", ".join(changes) + "\n")
    print(f"Generated inputs and review baselines agree for {len(current['sections'])} units.")


if __name__ == "__main__":
    main()
