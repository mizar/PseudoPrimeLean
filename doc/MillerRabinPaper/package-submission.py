"""Build reproducible submission ZIPs from the checked-out Miller–Rabin paper.

Use Python 3.9+ and Git. See SUBMISSION.md for contents and verification.
"""

import argparse
from hashlib import sha256
from io import BytesIO
from pathlib import Path
import re
import subprocess
import tempfile
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo


PAPER = Path(__file__).resolve().parent
DEFAULT = PAPER.parents[1] / ".tmp" / "mr-paper-submission"
FIGURES = ("gaussian_bounds", "oeis_mr_bounds", "low_mr_envelope", "coefficient_intervals")
LISTINGS = {"shared/one_fifth.py", "shared/sequence_checks.py"}
TABLES = (
    "bit-selection", "bit-counts", "bit-corollaries", "cumulative-steps",
    "fixed-band-limits", "fixed-band-rows", "fixed-band-spectrum", "fixed-low-minima",
    "fixed-middle-spans", "fixed-transition-rows", "one-fifth-table", "quarter-comparisons",
    "witness-counts",
)
PROGRAMS = {
    "check-arithmetic.py", "check-witness-counts.py", "check-fixed-ranges.py",
    "check-fixed-short.py", "maintain.py", "shared/bit_criterion.py",
    "shared/Legacy141_Dual_Certificate.py", *LISTINGS,
}
DATA = {
    "shared/bounds.json", "shared/coefficient-checks.csv", "shared/coefficient-intervals.csv",
    "figures/oeis_mr_records.csv",
}
EXCERPT = re.compile(r"shared/generated/[\w.]+\.lean\.txt", re.ASCII)


def git_names(root, *args):
    data = subprocess.check_output(["git", "ls-files", "-z", *args, "--", "."], cwd=root)
    return {name.decode("utf-8") for name in data.split(b"\0") if name}


class Inputs:
    """Read the worktree bytes of named files only. Never walk a directory tree."""

    def __init__(self, root, preview=False):
        self.root = root.resolve()
        self.tracked = git_names(root, "--cached")
        self.ignored = git_names(root, "--cached", "--ignored", "--exclude-standard")
        self.drafts = git_names(root, "--others", "--exclude-standard") if preview else set()
        self.untracked = set()
        self.files = {}

    def read(self, name):
        if name in self.files:
            return self.files[name]
        if not all(re.fullmatch(r"[A-Za-z0-9_][A-Za-z0-9_.-]*", part) for part in name.split("/")):
            raise ValueError(f"Unsafe input name: {name}")
        if name in self.ignored:
            raise ValueError(f"Required input is ignored by Git: {name}")
        if name not in self.tracked:
            if not (EXCERPT.fullmatch(name) and name in self.drafts):
                raise ValueError(f"Missing or untracked input: {name}")
            self.untracked.add(name)
        path = self.root / name
        if path.resolve(strict=True) != path or not path.is_file() or path.is_symlink():
            raise ValueError(f"Expected an ordinary file under {self.root}: {name}")
        self.files[name] = path.read_bytes()
        return self.files[name]


# These are the input conventions of shared/preamble.tex, not a general TeX parser.
INPUT = re.compile(
    r"\\(input|PaperInput|PaperLeanSnippet|includegraphics|VerbatimInput)\s*"
    r"(?:\[[^]]*\]\s*)?\{([^{}]+)\}"
)


def dependencies(source, lang):
    # Ignore comments, including commented-out inputs. Retain escaped percent signs.
    source = re.sub(r"(?<!\\)%[^\n]*", "", source)
    for macro, arg in INPUT.findall(source):
        if macro == "PaperLeanSnippet":
            name = f"shared/generated/{arg}.lean.txt"
            if not EXCERPT.fullmatch(name):
                raise ValueError(f"Invalid typeset excerpt: {arg}")
        elif macro == "includegraphics":
            name = arg
            if name not in {f"figures/{fig}.pdf" for fig in FIGURES}:
                raise ValueError(f"Unlisted figure: {name}")
        elif macro == "VerbatimInput":
            name = arg
            if name not in LISTINGS:
                raise ValueError(f"Unlisted program in the paper: {name}")
        else:
            if arg == r"\PaperLanguageDir/#1.tex":  # definition of \PaperInput
                continue
            if macro == "PaperInput":
                name = f"{lang}/{arg}"
            else:
                name = {r"\PaperFontFile": f"{lang}/fonts.tex",
                        r"\PaperNamesFile": f"{lang}/names.tex"}.get(arg, arg)
                name = name.replace(r"\PaperLanguageDir/", f"{lang}/")
            if not name.endswith(".tex"):
                name += ".tex"
            if not name.startswith((lang + "/", "shared/")):
                raise ValueError(f"Input outside this edition: {name}")
        yield name


def manuscript(inputs, lang):
    edition = lang.upper()
    main = f"{lang}/MR_Paper_{edition}.tex"
    pending = [main]
    files = {}
    while pending:
        name = pending.pop()
        if name in files:
            continue
        files[name] = inputs.read(name)
        if name.endswith(".tex"):
            pending.extend(dependencies(files[name].decode("utf-8-sig"), lang))
    if not LISTINGS.issubset(files) or not all(f"figures/{fig}.pdf" in files for fig in FIGURES):
        raise ValueError(f"Check the figure and program references in {main}")
    if not any(EXCERPT.fullmatch(name) for name in files):
        raise ValueError(f"No printed excerpts found in {main}")
    files["build.ps1"] = inputs.read("build.ps1")
    files["BUILD.txt"] = f"""Miller-Rabin paper, {edition} edition

Extract this ZIP into its own empty directory. Run from that directory.
Keep the relative paths of {lang}/, shared/ and figures/ intact.

    pwsh -File ./build.ps1 -Language {edition} -OutputDirectory ./build

Alternatively run the following command until the contents, statement
index and references stabilize.

    lualatex -interaction=nonstopmode -halt-on-error {main}

Use LuaLaTeX with minted and latexminted, Latin Modern, FreeMono and
FreeSerif (tested with TeX Live 2026). The Japanese edition also uses
LuaTeX-ja and Noto CJK or Harano Aji. The text excerpts and Python
listings are typeset directly. No Lean or Git checkout is required.
""".encode("utf-8")
    return files


def table_rows(inputs, name, predicate, expected):
    """Keep only lines consumed by check-arithmetic.py, in their original paths."""
    lines = inputs.read(name).decode("utf-8-sig").splitlines(keepends=True)
    selected = [line for line in lines if predicate(line)]
    if len(selected) != expected:
        raise ValueError(f"{name}: expected {expected} table rows, found {len(selected)}")
    return "".join(selected).encode("utf-8")


def supplement(inputs):
    names = PROGRAMS | DATA | {f"shared/{table}.tex" for table in TABLES}
    names.update(f"figures/plot_{fig}.py" for fig in FIGURES)
    files = {name: inputs.read(name) for name in sorted(names)}

    # The checker compares both editions and both guides with independent counts.
    for lang in ("en", "ja"):
        for path, columns, prefix, count in (
                ("sections/prior-work", 5, r"\\\(\d", 13),
                ("sections/definitions", 4, r"\\\(\d", 10),
                ("appendices/sequence-checks", 3, r"\\\(M_", 4)):
            name = f"{lang}/{path}.tex"
            files[name] = table_rows(inputs, name, lambda line: (
                len(line.split("&")) == columns and re.match(prefix, line.lstrip())
            ), count)
    guide_row = re.compile(r"^\| *(8911|29341|410041) *\| *(?:\d+ *\| *){3}$")
    for name in ("README.md", "REPRODUCIBILITY.md"):
        files[name] = (
            b"Passing bases from the paper. See RUN.txt for instructions.\n\n"
            b"| Input | Units | Passing classes | Order of generated subgroup |\n"
            b"| ---: | ---: | ---: | ---: |\n"
            + table_rows(inputs, name, lambda line: guide_row.match(line.rstrip()), 3)
        )
    files["RUN.txt"] = RUN.encode("utf-8")
    return files


RUN = """Numerical supplement to the Miller-Rabin paper

Extract into an empty directory, separately from the manuscript and any
Git checkout. Run these commands in the directory containing RUN.txt.
Use Python 3.9 or later with assertions enabled. No Lean files are included.

Examples and checks with the Python standard library

    python -B shared/bit_criterion.py 2039 2047
    python -B shared/sequence_checks.py
    python -B shared/one_fifth.py
    python -B shared/Legacy141_Dual_Certificate.py
    python -B check-arithmetic.py
    python -B check-arithmetic.py --bits 979 980
    python -B check-arithmetic.py --passing-counts
    python -B check-arithmetic.py --corollaries
    python -B check-arithmetic.py --wheel
    python -B check-arithmetic.py --tail-steps
    python -B check-arithmetic.py --all-floors
    python -B check-witness-counts.py

The bit-length example accepts 2039 and rejects 2047 at base 3.
The files under en/ and ja/ and the two Markdown files are table extracts
for check-arithmetic.py. The complete texts are in the public repository.

Plots require NumPy and Matplotlib. Each command writes PDF and SVG to figures/.

    python -B figures/plot_gaussian_bounds.py
    python -B figures/plot_oeis_mr_bounds.py
    python -B figures/plot_low_mr_envelope.py
    python -B figures/plot_coefficient_intervals.py

Optional external table

The default witness check uses the published counts, examples and a smaller
sieve. For a full replay, obtain 2-SPRP-2-to-64.zip separately from the Links
section of https://miller-rabin.appspot.com/ and pass the local path.
The program checks the published SHA-256 digest before reading the data.

    python -B check-witness-counts.py --archive 2-SPRP-2-to-64.zip

Checks that require the public repository

https://github.com/mizar/PseudoPrimeLean
https://github.com/mizar/PseudoPrimeLean/tree/master/doc/MillerRabinPaper

Run the following commands at the root of a separate matching checkout.
Use the repository copies of the scripts. The two check-fixed programs and
their maintain.py helper are included here for inspection. They read committed
input data through Git. The numerical checks do not invoke Lean.

    python -B doc/MillerRabinPaper/check-fixed-ranges.py
    python -B doc/MillerRabinPaper/check-fixed-short.py

For verification.json, check-verification.py, verify-lean.ps1 and the
instructions for the formal proofs, see the repository's README.md and
REPRODUCIBILITY.md in doc/MillerRabinPaper. The latter also describes the
additional research files required by replay-intervals.py. Those files and
external datasets are outside this supplement.

License: https://github.com/mizar/PseudoPrimeLean/blob/master/LICENSE
"""


def zipped(files):
    stream = BytesIO()
    with ZipFile(stream, "w") as archive:
        for name in sorted(files):
            entry = ZipInfo(name, date_time=(1980, 1, 1, 0, 0, 0))
            entry.create_system = 3
            entry.external_attr = 0o100644 << 16
            archive.writestr(entry, files[name], compress_type=ZIP_DEFLATED, compresslevel=9)
    return stream.getvalue()


def bundles(inputs, targets):
    result = {}
    for target in targets:
        if target == "code":
            name = "MR_Paper_code.zip"
            files = supplement(inputs)
        else:
            name = f"MR_Paper_{target.upper()}_source.zip"
            files = manuscript(inputs, target)
        print(f"{name}  {len(files)} files")
        result[name] = zipped(files)
    return result


def publish(archives, output, check):
    directory = output.resolve()
    if directory.is_relative_to(PAPER) or any(
            part.lower() in (".git", ".lake") for part in directory.parts):
        raise ValueError(f"Choose an output directory outside the paper and build trees: {output}")
    if not check:
        directory.mkdir(parents=True, exist_ok=True)
    for name, data in archives.items():
        target = directory / name
        if target.is_symlink() or (target.exists() and not target.is_file()):
            raise ValueError(f"Expected a regular file: {target}")
        if check:
            if target.read_bytes() != data:
                raise ValueError(f"Does not match current inputs: {target}")
        else:
            # Same-volume rename. No private temporary directory is needed.
            staging = tempfile.NamedTemporaryFile(dir=directory, suffix=".part", delete=False)
            temp = Path(staging.name)
            try:
                with staging:
                    staging.write(data)
                temp.replace(target)
            finally:
                temp.unlink(missing_ok=True)
        print(f"{sha256(data).hexdigest()}  {target}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--only", choices=("en", "ja", "code"), help="build just one ZIP")
    parser.add_argument("--output-dir", type=Path, help="default: .tmp/mr-paper-submission")
    parser.add_argument("--check", action="store_true", help="check existing ZIPs without writing")
    parser.add_argument("--preview", action="store_true",
                        help="also allow cited, unignored, untracked .lean.txt excerpts in drafts")
    args = parser.parse_args()
    output = args.output_dir or DEFAULT
    if args.preview:
        output = output / "preview"
    try:
        inputs = Inputs(PAPER, args.preview)
        archives = bundles(inputs, [args.only] if args.only else ("en", "ja", "code"))
        for name in sorted(inputs.untracked):
            print(f"PREVIEW ONLY - not tracked by Git: {name}")
        publish(archives, output, args.check)
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        parser.exit(1, f"Cannot package submission: {error}\n")


if __name__ == "__main__":
    main()
