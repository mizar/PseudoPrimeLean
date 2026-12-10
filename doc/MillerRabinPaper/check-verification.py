"""Check the files and axiom reports identified by verification.json."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
import sys


PAPER = Path(__file__).resolve().parent
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
AXIOM_REPORT = re.compile(r"(?m)^'([^'\n]+)' depends on axioms: \[([^\]]*)\]")
TEXT_SUFFIXES = {".csv", ".json", ".md", ".ps1", ".py", ".svg", ".tex", ".txt"}


def file_bytes(root, name):
    path = (root / name).resolve()
    if not path.is_relative_to(root):
        raise ValueError(f"Path outside the recorded directory: {name}")
    return path.read_bytes()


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
    parser.add_argument("--paper-only", action="store_true", help="skip the sibling PseudoPrimeWork source tree")
    parser.add_argument("--replay-dir", type=Path, help="also check the generated Lean sources in this replay directory")
    args = parser.parse_args()
    record = json.loads(args.manifest.read_text(encoding="utf-8"))
    if record["schema_version"] != 1:
        raise ValueError("Unsupported verification record version")

    check_paper(record["publication"])
    audited = 0
    for key, count in (
        ("comparator_incremental_build", 4),
        ("additional_library_axiom_audit", 8),
        ("grh_formulation_audit", 6),
    ):
        audit = record[key]
        declarations = re.findall(r"(?m)^#print axioms (\S+)$", audit["axiom_input"])
        if len(set(declarations)) != count or len(declarations) != count:
            raise ValueError(f"Expected {count} distinct audit declarations in {key}")
        if namespace := audit.get("namespace"):
            declarations = [f"{namespace}.{declaration}" for declaration in declarations]
        audited += check_axioms(audit["axiom_log"], declarations, key)

    replay = record["finite027_replay_checkpoint"]
    namespace = "PseudoPrime.PrimeTestBounds.MillerRabin."
    audited += check_axioms(replay["final_composition_log"], [
        namespace + "prime_millerRabin_027_L300000_replay",
        namespace + "strict_witness_027_L300000_replay",
    ], "finite replay checkpoint")
    if set(replay["prefix_axioms"]) != AXIOMS:
        raise ValueError("Unexpected axiom dependencies in the prefix record")
    print(f"Stored axiom reports: {audited} declarations matched, plus the replay prefix summary.")

    if not args.paper_only:
        workspace = PAPER.parents[2]
        root = (workspace / replay["worktree_source_root"]).resolve()
        if not root.is_relative_to(workspace):
            raise ValueError("Replay source directory is outside the workspace")
        sources = replay["available_source_files"]
        for name, digest in sources.items():
            data = file_bytes(root, name).replace(b"\r\n", b"\n")
            if sha256(data).hexdigest() != digest:
                raise ValueError(f"Replay source differs: {name}")
        print(f"Replay sources: {len(sources)} files matched with LF line endings.")

    if args.replay_dir is not None:
        check_generated_sources(args.replay_dir, replay)


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, KeyError, TypeError) as error:
        sys.exit(f"Verification failed: {error}")
