"""Check the files and stored verification reports identified by verification.json."""

import argparse
from hashlib import sha256
from io import BytesIO
import json
from pathlib import Path
import re
import subprocess
import sys


PAPER = Path(__file__).resolve().parent
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
AXIOM_REPORT = re.compile(r"(?m)^'([^'\n]+)' depends on axioms: \[([^\]]*)\]")
COMPARATOR_CONFIG = PAPER.parents[1] / (
    "ComparatorChallenges/PrimeMillerRabinWitness/PrimeMillerRabinWitnessCriterion.json"
)
PARANOID_KERNELS = {"Lean default", "Lean paranoid", "lean4lean", "nanoda", "con-leche", "con-ron"}
TEXT_SUFFIXES = {".csv", ".json", ".md", ".ps1", ".py", ".svg", ".tex", ".txt"}
TAIL_SOURCES = {f"PseudoPrime/PrimeTestBounds/MillerRabin/{file}.lean": file for file in (
    "RefinedFixedTail", "RefinedExplicitTail", "QuadraticHistoryStep", "RefinedQuadraticHistory"
)}


def file_bytes(root, name):
    path = (root / name).resolve()
    if not path.is_relative_to(root):
        raise ValueError(f"Path outside the recorded directory: {name}")
    return path.read_bytes()


def check_replay_sources(root, sources, label):
    for name, digest in sources.items():
        data = file_bytes(root, name).replace(b"\r\n", b"\n")
        if sha256(data).hexdigest() != digest:
            raise ValueError(f"{label} source differs: {name}")
    print(f"{label} sources: {len(sources)} files matched with LF line endings.")


def check_paper(publication):
    recorded = publication["file_sha256"]
    normalized = publication["text_sha256_lf_overrides"]
    if set(normalized) - recorded.keys():
        raise ValueError("Line-ending overrides refer to unrecorded files")
    line_endings = 0
    for name, digest in recorded.items():
        data = file_bytes(PAPER, name)
        if sha256(data).hexdigest() == digest:
            continue
        if Path(name).suffix in TEXT_SUFFIXES:
            if sha256(data.replace(b"\r\n", b"\n")).hexdigest() == normalized.get(name, digest):
                line_endings += 1
                continue
        raise ValueError(f"Publication file differs: {name}")
    print(f"Publication: {len(recorded)} files matched ({line_endings} with line endings normalized).")


def check_axioms(report, declarations, label):
    entries = AXIOM_REPORT.findall(report)
    if sorted(name for name, _ in entries) != sorted(declarations):
        raise ValueError(f"Unexpected declaration list in {label}")
    for name, axioms in entries:
        if {part.strip() for part in axioms.split(",")} != AXIOMS:
            raise ValueError(f"Unexpected axiom dependencies for {name} in {label}")
    return len(entries)


def check_criteria(publication, archived, config):
    """Compare the current six statements and retain the original five-name axiom audit."""
    bounds = json.loads(file_bytes(PAPER, "shared/bounds.json"))
    names = bounds["ComparatorTheorems"]
    namespace = "ComparatorChallenges.PrimeMillerRabinWitness."
    bit = "prime_millerRabin_criterion_of_lt_two_pow"
    if len(set(names)) != 6 or len(names) != 6 or bit not in names:
        raise ValueError("Expected six distinct criteria including Proposition 9.1")
    current = [namespace + name for name in names]
    if config is not None and current != config["theorem_names"]:
        raise ValueError("Paper criteria differ from the committed Comparator configuration")
    if archived != [name for name in current if name != namespace + bit]:
        raise ValueError("The archived audit must cover exactly the five earlier criteria")
    for name in names:
        path = f"shared/generated/{name}.lean.txt"
        if (path not in publication["file_sha256"]
                or not file_bytes(PAPER, path).decode("utf-8").startswith(f"theorem {name} ")):
            raise ValueError(f"Missing solution excerpt for {name}")
    for edition in ("ja", "en"):
        appendix = (PAPER / edition / "appendices/gaussian-lean-target.tex").read_text(encoding="utf-8")
        excerpts = re.findall(r"\\PaperLeanSnippet\{(prime_millerRabin_\w+)\}", appendix)
        scope = namespace.rstrip(".")
        commands = "\n".join(f"#print axioms {name}" for name in names)
        block = f"namespace {scope}\n{commands}\nend {scope}"
        if excerpts != names or block not in appendix or appendix.count("#print axioms ") != len(names):
            raise ValueError(f"Stale criteria or axiom commands in the {edition} appendix")
    print(f"Comparator: {len(current)} published criteria, {len(archived)} in the archived axiom audit.")


def check_bit_counts(revision, publication):
    """Cross-check the recorded example and finite sweeps against the shared inputs."""
    counts = revision["prime_base_counts"]
    examples = revision["sequence_examples"]
    if (counts["table"] != "shared/bit-counts.tex"
            or counts["selection"] != "shared/bit-selection.tex"
            or examples["program"] != "shared/sequence_checks.py"
            or examples["program"] not in publication["file_sha256"]
            or (examples["threshold_rows"], examples["uniform_rows"]) != (13, 10)):
        raise ValueError("Inconsistent inputs for the prime-base examples")
    raw = file_bytes(PAPER, counts["table"]).decode("utf-8")
    rows = [line.removesuffix(r"\\").split("&") for line in raw.splitlines()]
    row = next((cells for cells in rows if cells[0].strip() == "128"), [])
    if len(row) != 10 or row[7].strip() != r"\(B_*\)":
        raise ValueError("Unexpected formula for the 128-bit example")
    pairs = {label: list(map(int, row[i:i+2])) for label, i in
             (("Bach", 1), ("LLS", 3), ("simple", 5), ("B_*", 8))}
    if (counts["at_128_bits"] != pairs or pairs["simple"][0] != max(2, 13*128**2//100)
            or counts["sieve_limit"] != max(int(cells[1]) for cells in rows)):
        raise ValueError("Recorded cutoffs or prime counts differ from the table")
    if (counts["floor_check"]["bit_lengths"] != [2, 43693]
            or counts["floor_check"]["cases"] != 43692
            or counts["odd_inputs"] != {"first": 3, "last": 999999, "primes": 78497, "composites": 421502}):
        raise ValueError("Unexpected range for the cutoff checks")


def check_distribution(record, publication):
    """Match the archived census totals to the printed integer rows and replay program."""
    table = record["table"]
    program = record["program"]
    if (table != "shared/witness-counts.tex" or program != "check-witness-counts.py"
            or not {program, table, "shared/bit_criterion.py"} <= publication["file_sha256"].keys()):
        raise ValueError("Missing witness distribution inputs")
    source = file_bytes(PAPER, program).decode("utf-8")
    for key in ("archive_sha256", "witness_sha256"):
        digest = record[key]
        declaration = rf'(?m)^{key.upper()}[ \t]*=[ \t]*"([0-9a-f]{{64}})"[ \t]*\r?$'
        if re.findall(declaration, source) != [digest]:
            raise ValueError(f"Unexpected digest for {key}")
    rows = file_bytes(PAPER, table).decode("ascii").splitlines()
    primes = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]
    if len(rows) != len(primes) or record["odd_composites"] != str(2**63 - 425656284035217743):
        raise ValueError("Inconsistent size of the 64-bit population or table")
    remaining, extra = int(record["odd_composites"]), 0
    for i, (line, p) in enumerate(zip(rows, primes), 1):
        k, base, count, passed = map(int, re.findall(r"\d+", line.replace(r"\,", "")))
        remaining -= count
        extra += remaining
        if (k, base, remaining) != (i, p, passed) or (i == 1 and passed != record["listed"]):
            raise ValueError(f"Inconsistent witness distribution at base {p}")
    if remaining or extra != record["extra_tests"] or record["listed"] != 31894014:
        raise ValueError("Inconsistent aggregate test counts")
    if (record["below_one_million"] != {"first_reject_2": 421456, "first_reject_3": 46}
            or record["first_19"] != "4498414682539051"
            or record["only_37"] != "3825123056546413051"):
        raise ValueError("Inconsistent sieve totals or witness examples")


def check_revision(record):
    """Keep the current paper checks separate from the archived verification runs."""
    revision = record["revision_audit"]
    publication = record["publication"]
    bib = (PAPER / "shared/references.tex").read_text(encoding="utf-8")
    keys = re.findall(r"\\bibitem(?:\[[^\]]+\])?\{([^}]+)\}", bib)
    if not keys or len(keys) != len(set(keys)):
        raise ValueError("Empty bibliography or duplicate citation keys")
    comparisons = {"fixed-band-spectrum": 2, "fixed-band-limits": 2,
                   "fixed-band-rows": 5, "bit-selection": 2, "bit-counts": 11}
    if "fixed_range_comparisons" in revision:
        comparisons = {"fixed-low-minima": 2, **comparisons,
                       "fixed-transition-rows": 9, "fixed-middle-spans": 6}
        ranges = revision["fixed_range_comparisons"]
        expected = {"shared/fixed-low-minima.tex", "shared/fixed-transition-rows.tex",
                    "shared/fixed-middle-spans.tex"}
        if (set(ranges["tables"]) != expected or ranges["program"] != "check-fixed-ranges.py"
                or ranges["program"] not in publication["file_sha256"]
                or not ranges["additional_source_sha256_lf"]):
            raise ValueError("Missing inputs for the fixed-range comparisons")
        scores = ranges["direct_scores"]
        if scores != {"low": 955, "middle": 127, "staircases": 39, "prime_powers": 16459}:
            raise ValueError("Unexpected scope for the integer prime-power sums")
        base = set(revision["lean_sources"]["file_sha256_lf"])
        base.update(revision.get("quarter_comparisons", {}).get("additional_source_sha256_lf", {}))
        shared = set(ranges["shared_inputs"])
        extra = set(ranges["additional_source_sha256_lf"])
        inputs = shared | extra
        if (not shared <= base or extra & base or len(inputs) != ranges["input_files"]
                or sum(ranges["middle_cells"].values()) != 1002):
            raise ValueError("Inconsistent sources or interval counts for the logarithmic cutoff")
        for row in ("LowRow00", "LowRow25", "LowRow27", "LowRow34", "LowRow36", "LowRow78",
                    "MidRow00", "MidRow01", "MidRow02"):
            name = f"PseudoPrime/PrimeTestBounds/MillerRabin/FixedShort{row}.lean"
            if name not in inputs:
                raise ValueError(f"Missing committed heights for the integer sums: {name}")
    if "witness_distribution" in revision:
        check_distribution(revision["witness_distribution"], publication)
        comparisons["witness-counts"] = 12
    if "cutoff_comparisons" in revision:
        extra = revision["cutoff_comparisons"]
        comparisons.update({"bit-corollaries": 9, "cumulative-steps": 9})
        for name, key in (("bit-corollaries", "saved_bases"), ("cumulative-steps", "increments")):
            data = file_bytes(PAPER, f"shared/{name}.tex").decode("ascii")
            results = [int(line.removesuffix(r"\\").split("&")[-1]) for line in data.splitlines()]
            if results != extra[key]:
                raise ValueError(f"Inconsistent last column for {name}")
        if extra["first_change"] != {"cutoff": 25891, "prime_count": 25893} or (
                extra["after_finite_range"] != {"cutoff": 432817, "prime_count": 435518}):
            raise ValueError("Inconsistent bit lengths in the corollary comparison")
        if extra["with_sinc"] != {"skipped_steps": [1, 2], "third_increment": 32}:
            raise ValueError("Inconsistent change to the cumulative bound with Corollary 9.1")
        wheel = extra["sieve_free"]
        if (wheel["at_128_bits"] != {"cutoff": 2129, "primes": 320, "candidates": 570}
                or wheel["inputs"] != [0, 2**20-1] or wheel["primes"] != 82025):
            raise ValueError("Inconsistent check of the sieve-free test")
        for path in TAIL_SOURCES:
            if path not in revision["lean_sources"]["file_sha256_lf"] or path not in bib:
                raise ValueError(f"Missing source for the cumulative bound: {path}")
    for name, row_count in comparisons.items():
        path = f"shared/{name}.tex"
        if path not in publication["file_sha256"] or len(file_bytes(PAPER, path).splitlines()) != row_count:
            raise ValueError(f"Missing or incomplete comparison table: {path}")
    check_bit_counts(revision, publication)
    for edition in ("ja", "en"):
        pdf = revision["pdf_checks"][edition]
        if (pdf["pages"] != publication["edition_pages"][edition]
                or pdf["links"] != publication["project_source_links_per_edition"][edition]
                or pdf["table_links"] != 111 or pdf["citations"] != len(keys)):
            raise ValueError(f"Inconsistent PDF audit for {edition}")
        if (pdf["bit_criterion_subsection"] != "D.5"
                or not 1 <= pdf["bit_criterion"] < pdf["bit_criterion_lean"]
                <= pdf["prime_pass_lean"] <= pdf["pages"]):
            raise ValueError(f"Inconsistent page for the bit-length criterion in {edition}")
        positions = pdf["comparison_pages"]
        if (positions.keys() != comparisons.keys()
                or not 1 <= positions["fixed-band-spectrum"] <= positions["fixed-band-limits"]
                <= positions["fixed-band-rows"] < positions["bit-selection"]
                <= positions["bit-counts"] <= pdf["pages"]):
            raise ValueError(f"Inconsistent comparison table pages for {edition}")
        if "fixed_range_comparisons" in revision and not (
                1 <= positions["fixed-low-minima"] <= positions["fixed-band-spectrum"]
                and positions["fixed-band-rows"] <= positions["fixed-transition-rows"]
                <= positions["fixed-middle-spans"] < positions["bit-selection"]):
            raise ValueError(f"Inconsistent fixed-range table pages for {edition}")
        if "witness_distribution" in revision and not (
                positions["bit-counts"] < positions["witness-counts"] <= pdf["pages"]):
            raise ValueError(f"Inconsistent witness table page for {edition}")
        if "cutoff_comparisons" in revision and not (
                positions["bit-counts"] <= positions["bit-corollaries"]
                <= pdf["base_enumeration"] < positions["cumulative-steps"] < positions["witness-counts"]):
            raise ValueError(f"Inconsistent cutoff comparison pages for {edition}")
        if "quarter_comparisons" in revision and pdf.get("quarter_rows") != 9:
            raise ValueError(f"Missing quarter-square interval checks for {edition}")
        if "one_fifth_comparisons" in revision:
            if (pdf.get("one_fifth_rows") != 3 or
                    not 1 <= pdf["one_fifth_table"] <= pdf["one_fifth_code"] <= pdf["pages"]):
                raise ValueError(f"Inconsistent one-fifth calculation for {edition}")
    sources = revision["lean_sources"]["file_sha256_lf"]
    fixed = revision["fixed_short_comparisons"]
    expected_tables = {f"shared/{name}.tex" for name in comparisons if name.startswith("fixed-band-")}
    if (set(fixed["tables"]) != expected_tables
            or fixed["recalculation"] != "check-fixed-short.py"
            or fixed["recalculation"] not in publication["file_sha256"]
            or fixed["direct_prime_powers"] != 16459):
        raise ValueError("Missing input for the fixed-correction calculation")
    for row in (25, 34):
        for kind in ("LowRow", "BandRoot"):
            name = f"PseudoPrime/PrimeTestBounds/MillerRabin/FixedShort{kind}{row}.lean"
            if name not in sources:
                raise ValueError(f"Missing committed data for the direct sums: {name}")
    if "one_fifth_comparisons" in revision:
        fifth = revision["one_fifth_comparisons"]
        if (fifth["anchors"] not in sources or
                any(fifth[key] not in publication["file_sha256"] for key in ("program", "table"))):
            raise ValueError("Missing input for the one-fifth calculation")
    if len([name for name in sources if name.endswith(".lean")]) != revision["lean_sources"]["cited_files"]:
        raise ValueError("Inconsistent number of cited Lean sources")


def check_tail_sources(files):
    """Compare the printed inputs with the statements and history in the committed sources."""
    history = files["RefinedQuadraticHistory"]
    step = files["QuadraticHistoryStep"]
    if "min (B L) (max (B T) (C * L ^ 2))" not in step:
        raise ValueError("Unexpected rule for the cumulative maximum")
    data = file_bytes(PAPER, "shared/cumulative-steps.tex").decode("ascii").splitlines()
    for i, line in enumerate(data, 1):
        index, start, a, h = (x.strip() for x in line.removesuffix(r"\\").split("&"))
        start = start.replace(r"\cdot", " * ").replace("^{", " ^ ").replace("}", "")
        pair = f"({start}, {a})" if i <= 7 else f"({start}) {a} L"
        if int(index) != i or pair not in history:
            raise ValueError(f"Cumulative row {i} differs from the committed history")
        if i < 9:
            source, name = files["RefinedExplicitTail"], "refined_tail_" + a.removeprefix("0.")
        else:
            source, name = files["RefinedFixedTail"], "refined_tail_witness_strict"
        statement = source.partition("theorem " + name + " ")[2].partition(":= by")[0]
        needed = ("GeneralizedRiemannHypothesis", "(hn : 1 < n)", "(ho : Odd n)", "(hc : ¬n.Prime)",
                  f"(hL : {start} ≤ Real.log n)", "p.Prime", f"(p : ℝ) < {a} * Real.log n ^ 2",
                  "¬PrimeTest.StrongMillerRabinPass n (p : ZMod n)")
        if not all(item in statement for item in needed):
            raise ValueError(f"Missing witness statement for cumulative row {i}")
    sharp = history.partition("theorem cumulative_refined_tail_sharp ")[2].partition(":=")[0]
    if (f"(hU : {start} + {h} ≤ L)" not in sharp
            or f"(cumulativeLeastPrime N : ℝ) ≤ {a} * L ^ 2" not in sharp):
        raise ValueError("The last threshold differs from the committed cumulative bound")
    print(f"Cumulative bound: {len(data)} pairs and the final threshold matched committed sources.")


def committed_config(record):
    """Compare Git blobs at a single revision without reading or building a dirty Lean tree."""
    project = PAPER.parents[1]
    config = COMPARATOR_CONFIG.relative_to(project).as_posix()
    audit = record.get("revision_audit", {})
    sources = dict(audit.get("lean_sources", {}).get("file_sha256_lf", {}))
    quarter = audit.get("quarter_comparisons", {})
    sources.update(quarter.get("additional_source_sha256_lf", {}))
    ranges = audit.get("fixed_range_comparisons", {})
    extra = ranges.get("additional_source_sha256_lf", {})
    if sources.keys() & extra.keys():
        raise ValueError("A fixed-range source was counted twice")
    sources.update(extra)
    if not set(quarter.get("declaration_files", {}).values()).issubset(sources):
        raise ValueError("Missing source hash for the quarter-square comparisons")
    names = sorted(set(sources) | {config})
    revision = subprocess.check_output(
        ["git", "rev-parse", "--verify", "HEAD^{commit}"], cwd=project, text=True
    ).strip()
    if any("\n" in name or "\r" in name for name in names):
        raise ValueError("Invalid source path in verification record")
    batch = "".join(f"{revision}:{n}\n" for n in names).encode("utf-8")
    output = BytesIO(subprocess.check_output(["git", "cat-file", "--batch"], cwd=project, input=batch))
    tails = {}
    for name in names:
        header = output.readline().split()
        if len(header) != 3 or header[1] != b"blob":
            raise ValueError(f"Missing committed file: {name}")
        data = output.read(int(header[2])).replace(b"\r\n", b"\n")
        if output.read(1) != b"\n":
            raise ValueError(f"Truncated Git object: {name}")
        if name in sources and sha256(data).hexdigest() != sources[name]:
            raise ValueError(f"Committed source differs from the paper snapshot: {name}")
        if name == config:
            settings = json.loads(data.decode("utf-8-sig"))
        if name in TAIL_SOURCES:
            tails[TAIL_SOURCES[name]] = " ".join(data.decode("utf-8").split())
    if "cutoff_comparisons" in audit:
        check_tail_sources(tails)
    if sources:
        print(f"Committed inputs: {len(sources)} matched the archived hashes.")
    return settings


def check_comparator_preparation(report, config):
    stages = report["report"]
    actual = stages["config"]
    if report["sandboxed"] is not True:
        raise ValueError("The Comparator report does not record sandboxed execution")
    for key in ("challenge_module", "solution_module", "theorem_names"):
        if actual[key] != config[key]:
            raise ValueError(f"Unexpected Comparator configuration: {key}")
    if (actual.get("definition_names") or []) != (config.get("definition_names") or []):
        raise ValueError("Unexpected Comparator configuration: definition_names")
    if set(config["permitted_axioms"]) != AXIOMS or set(actual["permitted_axioms"]) != AXIOMS:
        raise ValueError("Unexpected Comparator configuration: permitted_axioms")
    for stage in (
        "resolve_dependencies", "build_challenge", "build_solution", "export_challenge", "export_solution",
    ):
        if stages[stage]["judgement"] != "success":
            raise ValueError(f"Unsuccessful Comparator stage: {stage}")
    return stages


def check_accepted_comparator(report, config):
    stages = check_comparator_preparation(report, config)
    for stage in ("compare_statements", "check_axioms"):
        if stages[stage]["judgement"] != "success":
            raise ValueError(f"Unsuccessful Comparator stage: {stage}")
    kernels = stages["kernel_reports"]
    if kernels.keys() != PARANOID_KERNELS or any(item["judgement"] != "success" for item in kernels.values()):
        raise ValueError("Missing or unsuccessful Comparator kernel results")
    if report["judgement"] != "accepted":
        raise ValueError("The Comparator did not accept the solution")


def check_comparator_smoke(smoke):
    config = json.loads(smoke["inputs"]["comparator.json"])
    check_accepted_comparator(smoke["report"], config)
    mismatch = smoke["statement_mismatch"]
    rejected = mismatch["report"]
    stages = check_comparator_preparation(rejected, config)
    if (
        mismatch["exit_code"] != 1
        or rejected["judgement"] != "failure"
        or stages["compare_statements"]["judgement"] != "failure"
        or stages["check_axioms"]["judgement"] != "skipped"
        or stages["kernel_reports"].keys() != PARANOID_KERNELS
        or any(item["judgement"] != "skipped" for item in stages["kernel_reports"].values())
        or mismatch["solution_input"] == smoke["inputs"]["Probe/Solution.lean"]
    ):
        raise ValueError("The mismatched Comparator case was not rejected during statement comparison")
    print(
        f"Stored Comparator smoke tests: {len(PARANOID_KERNELS)} passing checkers for the test statement; "
        "a mismatched statement was rejected."
    )


def check_generated_sources(root, replay):
    root = root.resolve()
    groups = replay["generated_source_groups"]
    for name, expected in groups.items():
        directory = (root / name).resolve()
        if not directory.is_relative_to(root):
            raise ValueError(f"Generated source directory outside the replay: {name}")
        files = sorted(directory.glob("*.lean"), key=lambda path: path.name)
        if len(files) != expected["modules"]:
            raise ValueError(f"Expected {expected['modules']} generated sources in {name}; found {len(files)}")
        digest = sha256()
        for path in files:
            source = file_bytes(directory, path.name).replace(b"\r\n", b"\n")
            digest.update(path.name.encode("ascii") + b"\0" + sha256(source).digest())
        if digest.hexdigest() != expected["aggregate_sha256"]:
            raise ValueError(f"Generated source differs in {name}")
        print(f"Generated sources in {name}: {len(files)} modules matched.")

    entry_point = "Finite027CriterionReplay.lean"
    source = file_bytes(root, entry_point).replace(b"\r\n", b"\n")
    if sha256(source).hexdigest() != replay["available_source_files"][entry_point]:
        raise ValueError(f"Replay entry point differs: {entry_point}")
    print("Replay entry point matched.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--manifest", type=Path, default=PAPER / "verification.json")
    source_options = parser.add_mutually_exclusive_group()
    source_options.add_argument("--paper-only", action="store_true", help="check the paper record without anchor inputs")
    source_options.add_argument("--work-source-dir", type=Path, help="check the anchor inputs extracted from PseudoPrimeWork")
    parser.add_argument("--grid-source-dir", type=Path, help="check the grid inputs extracted from PseudoPrimeWork")
    source_options.add_argument("--interval-source-dir", type=Path,
                                help="also compare selected source files from the 111-coefficient study")
    parser.add_argument("--replay-dir", type=Path, help="also check the generated Lean sources in this replay directory")
    parser.add_argument("--comparator-report", type=Path, help="also check the JSON report for all six paper criteria")
    args = parser.parse_args()
    record = json.loads(args.manifest.read_text(encoding="utf-8"))
    if record["schema_version"] != 1:
        raise ValueError("Unsupported verification record version")

    check_paper(record["publication"])
    if "revision_audit" in record:
        check_revision(record)
    if args.interval_source_dir is not None:
        sources = record["revision_audit"]["intervals"]["selected_sources_sha256_lf"]
        check_replay_sources(args.interval_source_dir.resolve(), sources, "Interval study")
    config = None
    if not args.paper_only or args.comparator_report is not None:
        config = committed_config(record)
    audited = 0
    for key, count in (
        ("comparator_incremental_build", 5),
        ("additional_library_axiom_audit", 14),
        ("grh_formulation_audit", 7),
        ("number_field_audit", 4),
    ):
        audit = record[key]
        declarations = re.findall(r"(?m)^#print axioms (\S+)$", audit["axiom_input"])
        if len(set(declarations)) != count or len(declarations) != count:
            raise ValueError(f"Expected {count} distinct audit declarations in {key}")
        if key == "comparator_incremental_build":
            check_criteria(record["publication"], declarations, config)
        if namespace := audit.get("namespace"):
            declarations = [f"{namespace}.{declaration}" for declaration in declarations]
        audited += check_axioms(audit["axiom_log"], declarations, key)

    replay = record["finite027_replay_checkpoint"]
    namespace = "PseudoPrime.PrimeTestBounds.MillerRabin."
    finite_declarations = [
        namespace + "prime_millerRabin_027_L300000_replay",
        namespace + "strict_witness_027_L300000_replay",
    ]
    audited += check_axioms(replay["final_composition_log"], finite_declarations, "finite replay checkpoint")
    if set(replay["prefix_axioms"]) != AXIOMS:
        raise ValueError("Unexpected axiom dependencies in the prefix record")
    if tail := replay.get("regenerated_tail"):
        if (tail["checked_blocks"], tail["checked_joins"]) != (741, 51):
            raise ValueError("Unexpected coverage in the regenerated tail record")
        audited += check_axioms(tail["final_join_log"], [
            namespace + "psi027_join_16562487296_24300000000",
        ], "regenerated tail")
        for key, expected in (("input_joins", 15), ("outputs", 5)):
            hashes = tail["final_join_receipt"][key]
            if len(hashes) != expected or any(not re.fullmatch(r"[0-9a-f]{64}", item) for item in hashes.values()):
                raise ValueError(f"Incomplete regenerated tail hashes: {key}")
        print("Stored regenerated tail report: 741 blocks, 51 joins, and final join dependencies.")
        if resumed := tail.get("resumed_forward_run"):
            for kind in ("blocks", "joins"):
                checked = resumed[f"checked_{kind}"]
                reused = resumed[f"reused_{kind}"]
                if not (checked >= 0 and reused >= 0 and checked + reused == tail[f"checked_{kind}"]):
                    raise ValueError(f"Unexpected checked and reused {kind} in the resumed run")
            if resumed["join_metrics_count"] != tail["checked_joins"]:
                raise ValueError("Incomplete resumed-run join measurements")
    if composition := replay.get("full_regenerated_composition"):
        if composition["anchor_modules"] != replay["generated_source_groups"]["anchor"]["modules"]:
            raise ValueError("Unexpected regenerated anchor module count")
        receipt = composition["composition_receipt"]
        source = "Finite027CriterionReplay.lean"
        if receipt["artifacts"][source] != replay["available_source_files"][source]:
            raise ValueError("Regenerated composition uses an unexpected entry point")
        tail_outputs = replay["regenerated_tail"]["final_join_receipt"]["outputs"]
        for name, expected in tail_outputs.items():
            if not name.endswith(".log") and receipt["inputs"][f"ready-tail-joins/{name}"] != expected:
                raise ValueError(f"Regenerated composition uses an unexpected tail input: {name}")
        audited += check_axioms(composition["anchor_log"], [namespace + "finite027_psi_anchor"], "regenerated anchor")
        audited += check_axioms(composition["composition_log"], finite_declarations, "regenerated finite composition")
        print("Stored regenerated composition: anchor and both final declarations checked.")
    print(f"Stored axiom reports: {audited} declarations matched, plus the replay prefix summary.")
    if "wsl_comparator_smoke" in record:
        check_comparator_smoke(record["wsl_comparator_smoke"])
    if args.comparator_report is not None:
        report = json.loads(args.comparator_report.read_text(encoding="utf-8"))
        check_accepted_comparator(report, config)
        print(f"Comparator report: {len(config['theorem_names'])} paper criteria, {len(PARANOID_KERNELS)} passing checkers.")

    if args.work_source_dir is not None:
        check_replay_sources(args.work_source_dir.resolve(), replay["available_source_files"], "Replay")

    if args.grid_source_dir is not None:
        check_replay_sources(args.grid_source_dir.resolve(), replay["grid_source_files"], "Grid preparation")

    if args.replay_dir is not None:
        check_generated_sources(args.replay_dir, replay)


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, KeyError, TypeError, subprocess.CalledProcessError) as error:
        sys.exit(f"Verification failed: {error}")
