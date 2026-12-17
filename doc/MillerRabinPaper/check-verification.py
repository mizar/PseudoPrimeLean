"""Check the files and stored verification reports identified by verification.json."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
import sys


PAPER = Path(__file__).resolve().parent
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
AXIOM_REPORT = re.compile(r"(?m)^'([^'\n]+)' depends on axioms: \[([^\]]*)\]")
COMPARATOR_CONFIG = PAPER.parents[1] / (
    "ComparatorChallenges/PrimeMillerRabinWitness/PrimeMillerRabinWitnessCriterion.json"
)
PARANOID_KERNELS = {"Lean default", "Lean paranoid", "lean4lean", "nanoda", "con-leche", "con-ron"}
TEXT_SUFFIXES = {".csv", ".json", ".md", ".ps1", ".py", ".svg", ".tex", ".txt"}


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
    parser.add_argument("--replay-dir", type=Path, help="also check the generated Lean sources in this replay directory")
    parser.add_argument("--comparator-report", type=Path, help="also check the JSON report for the five paper criteria")
    args = parser.parse_args()
    record = json.loads(args.manifest.read_text(encoding="utf-8"))
    if record["schema_version"] != 1:
        raise ValueError("Unsupported verification record version")

    check_paper(record["publication"])
    config = None
    if not args.paper_only or args.comparator_report is not None:
        config = json.loads(COMPARATOR_CONFIG.read_text(encoding="utf-8"))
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
        if key == "comparator_incremental_build" and config is not None and declarations != config["theorem_names"]:
            raise ValueError("Audited criteria differ from the Comparator configuration")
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
    except (OSError, ValueError, KeyError, TypeError) as error:
        sys.exit(f"Verification failed: {error}")
