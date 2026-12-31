"""Check the typeset papers against their TeX, figure labels and coefficient data.

Run with Python 3.9+ and Poppler's pdfinfo, pdftotext and pdftohtml on PATH.
The default checks the distributed PDFs. Pass --build-root DIR to inspect the
ja/ and en/ subdirectories of a bilingual build before copying either file.
"""
import argparse
import ast
import csv
import json
from pathlib import Path
import re
import subprocess
import textwrap
import unicodedata
from xml.etree import ElementTree

PAPER = Path(__file__).resolve().parent
FIGURES = ("gaussian_bounds", "oeis_mr_bounds", "low_mr_envelope", "coefficient_intervals")
METHODS = dict(zip(("nested", "location", "five", "four", "cutoff"), "ABCDE"))
FIELDS = ("coefficient", "log_limit", "join_from", "reported_limit")


def poppler(*args):
    return subprocess.check_output(args).decode("utf-8")


def compact(text):
    return re.sub(r"\s+", "", unicodedata.normalize("NFKC", text))


def pdf_text(path):
    # Content-stream order keeps the text inside an embedded plot together.
    return poppler("pdftotext", "-enc", "UTF-8", "-raw", path, "-")


def check_rows(pdf, pages, destinations):
    targets = {key: int(page) for page, key in re.findall(
        r'(?m)^\s*(\d+)\s+.*?"calc:([a-z]+)"', destinations
    )}
    if targets.keys() != METHODS.keys():
        raise ValueError(f"{pdf.name} is missing a calculation target")
    with (PAPER / "shared/coefficient-intervals.csv").open(encoding="ascii", newline="") as source:
        rows = list(csv.DictReader(source))
    expected = {"".join(row[k] for k in FIELDS): row["method"] for row in rows}
    if len(rows) != 111 or len(expected) != len(rows):
        raise ValueError("Expected 111 distinct coefficient rows")
    first = next(iter(expected))
    candidates = [i for i, page in enumerate(pages, start=1) if first in page]
    if len(candidates) != 1:
        raise ValueError(f"{pdf.name} has no unique coefficient table")
    number = str(candidates[0])
    xml = poppler("pdftohtml", "-xml", "-hidden", "-i", "-q", "-stdout",
                  "-f", number, "-l", number, pdf)
    # Poppler can split or combine adjacent numbers. Match the four fields
    # immediately before each superscript, then check that specific link.
    preceding = ""
    for block in ElementTree.fromstring(xml).iter("text"):
        link = block.find("a")
        if link is not None and link.text in METHODS.values():
            matches = [key for key in expected if preceding.endswith(key)]
            if len(matches) != 1:
                raise ValueError(f"{pdf.name} has unexpected table data near {preceding[-50:]}")
            key = matches[0]
            method = expected.pop(key)
            target = link.get("href", "").rpartition("#")[-1]
            if link.text != METHODS[method] or target != str(targets[method]):
                raise ValueError(f"{pdf.name} has a wrong method or link at {key[:5]}")
            preceding = ""
        preceding += compact("".join(block.itertext()))
    if expected:
        raise ValueError(f"{pdf.name} has no link at {next(iter(expected))[:5]}")
    return number


def check_one_fifth(pdf, pages, destinations):
    """The three rows and the executable example must occur once, within the proof."""
    shared = PAPER / "shared"
    table = (shared / "one-fifth-table.tex").read_text(encoding="ascii")
    body = table.split(r"\midrule", 1)[1].split(r"\bottomrule", 1)[0]
    rows = [re.sub(r"[\\()&\s]", "", line) for line in body.strip().splitlines()]
    code = (shared / "one_fifth.py").read_text(encoding="ascii")
    loc = {key: int(page) for page, key in re.findall(r'(?m)^\s*(\d+)\s+.*?"([^"]+)"', destinations)}
    first, last = loc["appendix.A"], loc["appendix.B"]
    start, end = loc["table:one-fifth"], loc["code:one-fifth"]
    if len(rows) != 3 or not first <= start <= end <= last:
        raise ValueError(f"{pdf.name} misplaced the one-fifth comparison or its code")
    for target, content in ((start, "".join(rows)), (end, compact(code))):
        matches = [i for i, page in enumerate(pages, 1) if content in page]
        if matches != [target]:
            raise ValueError(f"{pdf.name} one-fifth content: expected page {target}, found {matches}")
    # A plain text match would miss a lost Python indentation. Parse without executing.
    page = poppler("pdftotext", "-enc", "UTF-8", "-layout", "-f", str(end), "-l", str(end), pdf, "-")
    lines = code.splitlines()
    block = re.search(r"(?ms)^[ \t]*" + re.escape(lines[0]) + ".*?" + re.escape(lines[-1]), page)
    if not block or ast.dump(ast.parse(textwrap.dedent(block[0]))) != ast.dump(ast.parse(code)):
        raise ValueError(f"{pdf.name} extracted Python does not match one_fifth.py on page {end}")
    return end


def check_sequence_code(pdf, destinations):
    """Compare the multipage listing in Appendix C with the executed source, without running PDF text."""
    loc = {key: int(pg) for pg, key in re.findall(r'(?m)^\s*(\d+)\s+.*?"([^"]+)"', destinations)}
    first, last = loc["code:sequence-checks"], loc["appendix.D"]
    if not loc["appendix.C"] <= first <= last:
        raise ValueError(f"{pdf.name} misplaced the sequence program")
    code = (PAPER / "shared/sequence_checks.py").read_text(encoding="ascii")
    # Poppler's -layout can vary the left margin on successive pages. Measure
    # the fixed-width columns from the first word of the listing instead.
    expected = [line for line in code.splitlines() if line.strip()]
    xml = poppler("pdftotext", "-bbox-layout", "-enc", "UTF-8",
                  "-f", str(first), "-l", str(last), pdf, "-")
    actual = []
    for page in ElementTree.fromstring(xml).iterfind(".//{*}page"):
        lines = page.findall(".//{*}line")
        if not lines:
            continue
        if actual:
            # The running head (title or author plus page number) may be
            # split into several boxes on the same baseline.
            top = min(lines, key=lambda line: float(line.get("yMin")))
            bottom = float(top.get("yMax"))
            lines = [line for line in lines if float(line.get("yMin")) > bottom]
        for line in lines:
            words = line.findall("{*}word")
            value = " ".join(word.text or "" for word in words)
            if not actual:
                if value != expected[0]:
                    continue
                origin = float(words[0].get("xMin"))
                width = (float(words[0].get("xMax")) - origin) / len(words[0].text)
            column = (float(words[0].get("xMin")) - origin) / width
            if column < -0.1 or abs(column - round(column)) > 0.1:
                raise ValueError(f"{pdf.name} sequence program is off the character grid: {value}")
            actual.append(" " * round(column) + value)
            if len(actual) == len(expected):
                break
        if len(actual) == len(expected):
            break
    if actual != expected:
        raise ValueError(f"{pdf.name} incomplete, changed or misindented sequence program")
    if ast.dump(ast.parse("\n".join(actual))) != ast.dump(ast.parse(code)):
        raise ValueError(f"{pdf.name} extracted Python does not match sequence_checks.py")
    return first


def check_quarter_rows(pdf, pages):
    """Match the common input and all six square-recovery gaps in reading order."""
    source = (PAPER / "shared/quarter-comparisons.tex").read_text(encoding="ascii")
    rows = []
    for row in source.splitlines():
        if row.strip()[:1].isdigit():
            fields = row.strip().removesuffix(r"\\").split("&")
            if len(fields) != 7:
                raise ValueError("Expected two radii, four scaled inputs and a gap")
            rows.append(compact("".join(fields)))
    if len(rows) != 9:
        raise ValueError("Expected nine interval comparisons")
    matches = [i for i, page in enumerate(pages, start=1) if "".join(rows) in page]
    if len(matches) != 1:
        raise ValueError(f"{pdf.name} has no unique match for the nine quarter-square rows")
    return matches[0]


def check_comparison_tables(pdf, pages):
    """Match the shared numerical tables, including the cutoff and signed margins."""
    tables = {"fixed-low-minima": (2, 6), "fixed-band-spectrum": (2, 6),
              "fixed-band-limits": (2, 4), "fixed-band-rows": (5, 9),
              "fixed-transition-rows": (9, 4), "fixed-middle-spans": (6, 3),
              "bit-selection": (2, 7), "bit-counts": (11, 10), "bit-corollaries": (9, 5),
              "cumulative-steps": (9, 4), "witness-counts": (12, 4)}
    # In raw PDF text a subscript follows the base without TeX delimiters.
    pages = [page.replace("−", "-").replace("∗", "*").replace("–", "--") for page in pages]
    locations = {}
    for name, (rows, columns) in tables.items():
        source = (PAPER / "shared" / (name + ".tex")).read_text(encoding="ascii")
        lines = source.splitlines()
        if len(lines) != rows or any(len(line.split("&")) != columns for line in lines):
            raise ValueError(f"Unexpected dimensions for {name}")
        source = source.replace(r"\(", "").replace(r"\)", "").replace(r"\,", "")
        if name == "bit-selection":
            source = source.replace(r"\text{--}", "--").replace(r"\ge ", "≥")
        if name == "cumulative-steps":
            source = source.replace(r"\cdot", "·").replace("^", "")
        body = re.sub(r"[\\&\s_{}]", "", source)
        hits = [i for i, page in enumerate(pages, 1) for _ in range(page.count(body))]
        if len(hits) != 1:
            raise ValueError(f"{pdf.name} expected one {name} table, found it on {hits}")
        locations[name] = hits[0]
    if list(locations.values()) != sorted(locations.values()):
        raise ValueError(f"{pdf.name} misplaced a comparison table: {locations}")
    return locations


def check_cutoff_comparisons(pdf, pages, destinations, locations):
    """Check the domain changes, the two saved primes and the last cumulative threshold."""
    targets = {k: int(n) for n, k in re.findall(r'(?m)^\s*(\d+)\s+.*?"([^"]+)"', destinations)}
    for name, key, expected in (
        ("bit-corollaries", "proof:bit-corollaries",
         ("25890", "25891", "432808", "432809", "17946.080", "17946.081", "3.951330",
          "3.951331", "86971999", "86972021", "353970", "353971", "0.024", "2710",
          "432817", "435518", "--corollaries")),
        ("cumulative-steps", "proof:cumulative-steps",
         ("quadraticHistoryStep", "cumulative_refined_bound", "cumulative_refined_tail_sharp",
          "0.2700612758898217516112", "1025+7198367", "T3+31", "T3+32", "--tail-steps")),
    ):
        start, end = targets.get(key, 0), locations[name]
        if not 0 < start <= end <= start + 2:
            raise ValueError(f"{pdf.name} missing or misplaced {key}")
        body = "".join(pages[start-1:end+1]).replace("−", "-").replace("–", "--")
        missing = [x for x in expected if x not in body]
        if missing:
            raise ValueError(f"{pdf.name} missing {missing} near {key}")
    start, end = targets.get("proof:base-wheel", 0), targets.get("subsection.9.6", 0)
    if not locations["bit-corollaries"] <= start <= end <= start + 2:
        raise ValueError(f"{pdf.name} missing or misplaced sieve-free test")
    body = "".join(pages[start-1:end]).replace("−", "-").replace("–", "--")
    for term in ("100q+r", "13q+", "1287", "1,7,11,13,17,19,23,29", "49=30+19",
                 "2129", "10+8·69+8=570", "570-320=250", "--wheel", "0≤n<220"):
        if term not in body:
            raise ValueError(f"{pdf.name} missing {term} in the sieve-free test")


def check_bit_criterion(pdf, pages, destinations):
    """Check the bit-length rule on page one, in the proof and in the Lean appendix."""
    targets = {key: int(page) for page, key in re.findall(
        r'(?m)^\s*(\d+)\s+.*?"(proof:bit-simple|subsection\.D\.[59])"', destinations)}
    if len(targets) != 3:
        raise ValueError(f"{pdf.name} lacks a target for Proposition 9.1 or its Lean appendix")
    number = targets["proof:bit-simple"]
    declaration = targets["subsection.D.5"]
    audit = targets["subsection.D.9"]

    def plain(text):
        return re.sub(r"[\ufe00-\ufe0f]", "", text).replace("−", "-")

    front, proof = plain(pages[0]), plain(pages[number-1])
    domain = "2k-1<n<2k"
    cutoff = "Vk=max{2,⌊0.13k2⌋}"
    if domain not in proof or "max{2,0.13k2}" not in front:
        raise ValueError(f"{pdf.name} has inconsistent domain or cutoff on pages 1 and {number}")
    row = domain + cutoff
    if not any(row + label in front for label in ("命題9.1形式化済み", "Proposition9.1Formalized")):
        raise ValueError(f"{pdf.name} lacks the formalized bit-length criterion in the results table")
    # Check the assertion itself, before the equivalence and its proof.
    statement, sep, _ = proof.partition(domain)[2].partition("∀")
    if not sep or cutoff not in statement:
        raise ValueError(f"{pdf.name} lacks the integer cutoff in Proposition 9.1")
    if "0.13k2<n" not in statement or "Vk<n" not in statement:
        raise ValueError(f"{pdf.name} lacks the strict bounds in Proposition 9.1")
    nearby = plain("".join(pages[number-1:number+2]))
    for item in ("0.6931471808", "0.2701·(0.6932)2=0.129790137424<0.13",
                 "100p≤13k2", "13k2<52·2k-1<100n", "p≤⌊0.13k2⌋=⌊13k2/100⌋"):
        if item not in nearby:
            raise ValueError(f"{pdf.name} lacks {item} in the bit-length proof")
    for item in ("2047=23·89", "V4=2", "21023=(211)93", "V5=3"):
        if item not in nearby:
            raise ValueError(f"{pdf.name} lacks {item} in the examples for the two bit-length bounds")
    for item in ("k+w(d)-3≤2k-4", "6·17=102", "2·18=36", "shared/bit_criterion.py20392047"):
        if item not in nearby:
            raise ValueError(f"{pdf.name} lacks {item} near the operation count")
    text = plain("".join(pages))
    name = "prime_millerRabin_criterion_of_lt_two_pow"
    excerpt = (PAPER / "shared" / "generated" / f"{name}.lean.txt").read_text(encoding="utf-8")
    appendix = plain("".join(pages[declaration-1:declaration+1]))
    if plain(compact(excerpt)) not in appendix:
        raise ValueError(f"{pdf.name} differs from the full Lean proof in Appendix D.5")
    for item in ("log_le_of_lt_two_pow", "base_le_bit_cutoff", "bit_square_bound",
                 "bit_bound_lt", "bit_cutoff_lt", "Nat.le_div_iff_mul_le", "Nat.div_lt_iff_lt_mul"):
        if item not in appendix:
            raise ValueError(f"{pdf.name} lacks {item} in Appendix D.5")
    names = json.loads((PAPER / "shared/bounds.json").read_text(encoding="utf-8"))["ComparatorTheorems"]
    commands = "".join(f"#printaxioms{criterion}" for criterion in names)
    scope = "ComparatorChallenges.PrimeMillerRabinWitness"
    if f"namespace{scope}{commands}end{scope}" not in plain("".join(pages[audit-1:audit+1])):
        raise ValueError(f"{pdf.name} lacks the six axiom commands in challenge order")
    for item in ("8797715752819558065", "4498414682539051", "33546522", "421456", "421502"):
        if item not in text:
            raise ValueError(f"{pdf.name} lacks the witness calculation for {item}")


def check_witness_links(pdf, pages, destinations, locations):
    """Keep the cumulative maximum and the distribution connected across page breaks."""
    targets = {key: int(page) for page, key in re.findall(
        r'(?m)^\s*(\d+)\s+.*?"(figure\.2|table\.17)"', destinations)}
    table, plot = targets.get("table.17"), targets.get("figure.2")
    if table != locations["witness-counts"] or not plot:
        raise ValueError(f"{pdf.name} is missing a witness distribution or plot destination")
    note = pages[table-1]
    for item in ("C12=1", "T12=0", "QMR(264)=p12=37"):
        if item not in note:
            raise ValueError(f"{pdf.name} lacks {item} on page {table}")
    for start, end in ((table, plot), (plot, table)):
        xml = poppler("pdftohtml", "-xml", "-hidden", "-i", "-q", "-stdout",
                      "-f", str(start), "-l", str(start), pdf)
        if not any(node.get("href", "").endswith(f"#{end}")
                   for node in ElementTree.fromstring(xml).iter("a")):
            raise ValueError(f"{pdf.name} lacks a link from page {start} to page {end}")


def check_passing_classes(pdf, pages, destinations):
    """Check the test's domain, Theorem 1.1, passing counts and the subgroup examples."""
    targets = {key: int(page) for page, key in re.findall(
        r'(?m)^\s*(\d+)\s+.*?"([^"]+)"', destinations)}
    # The single-base test includes even n, where the minus-one branch is empty.
    start = targets.get("basicdefinition.1.2")
    number = targets.get("basictheorem.1.1")
    if not start or not number or start > number:
        raise ValueError(f"{pdf.name} lacks Definition 1.2 before Theorem 1.1")
    body = pages[number-1].replace("∣", "|").replace("=⇒", "⇒").replace("⟹", "⇒")
    if "定理1.1(" in body:
        definition, inputs, domain = "定義1.2(", "整数n>1", "整数n>1"
        heading, proof, prime, composite = "定理1.1(", "証明.", "nが素数なら", "nが合成数なら"
    else:
        definition, inputs, domain = "Definition1.2(", "integern>1", "n>1beaninteger"
        heading, proof, prime, composite = "Theorem1.1(", "Proof.", "Ifnisprime", "Ifniscomposite"
    block = "".join(pages[start-1:number]).partition(definition)[2].partition(heading)[0]
    required = (inputs, "s≥0", "0≤j<s", "s=0", "d=n-1", "an-1≡1(modn)")
    block = block.replace("−", "-")
    if not all(part in block for part in required):
        raise ValueError(f"{pdf.name} lacks the even case or input range in Definition 1.2")
    statement, _, argument = body.partition(heading)[2].partition(proof)
    multiple = statement.find("n|a⇒¬Pass(n,a)")
    equivalence = statement.find("Pass(n,a)⇐⇒n∤a")
    if not (0 <= statement.find(domain) < multiple < statement.find(prime)
            < equivalence < statement.find(composite)):
        raise ValueError(f"{pdf.name} lacks the general rejection or a case in Theorem 1.1")
    if "n=2" not in argument or "s=0" not in argument:
        raise ValueError(f"{pdf.name} lacks the case n=2 in the proof of Theorem 1.1")
    expected = {
        "proof:monier-count": ("[Mon]", "[BS", "gcd(ui,d)"),
        "proof:uniform-generated-subgroup": ("⟨Pn⟩=H", "Gn/H"),
        "proof:uniform-minimal-modulus": ("L2<log(p1p2)=mini<jlog(pipj)<2L3", "p3-1", "p1p2-1"),
        "proof:uniform-example-29341": ("29341", "37335≡22569", "314670≡1", "614670≡"),
        "proof:uniform-local-signature-count": ("5/32", "12·36·60=25920", "|Pn|=4050", "|H|=25920/4=6480"),
    }
    for key, values in expected.items():
        if key not in targets:
            raise ValueError(f"{pdf.name} lacks the destination for {key}")
        start = targets[key] - 1
        nearby = "".join(pages[start:start+2]).replace("−", "-")
        missing = [value for value in values if value not in nearby]
        if missing:
            raise ValueError(f"{pdf.name} missing values near {key}: {missing}")
    if not any("1655108" in p and "1070" in p and "--passing-counts" in p for p in pages):
        raise ValueError(f"{pdf.name} lacks the finite count check in Appendix C")
    if not any("(61121,61142)≡(16,1)" in p and "85" in p for p in pages):
        raise ValueError(f"{pdf.name} lacks the two residues for the rejecting product modulo 85")


def check_fixed_calculations(pdf, pages, destinations):
    """Check the worked examples in the two interval sections of each edition."""
    starts = {name: int(page) for page, name in re.findall(
        r'(?m)^\s*(\d+)\s+\[.*?\]\s+"(subsection\.8\.[124]|section\.9)"', destinations)}
    for start, stop, expected in (
        ("subsection.8.1", "subsection.8.2", (
            "1070", "2047=23", "1565", "933156", "directScore", "D+",
            "15245502119559", "15245502114440", "5119", "5126",
            "72980252001175", "72980252000000", "1175", "141.346602")),
        ("subsection.8.4", "section.9", (
            "0.0462", "0.049", "62275", "250max", "179/250", "-0.716",
            "0.519674", "0.269866", "59637")),
    ):
        if start not in starts or stop not in starts:
            raise ValueError(f"{pdf.name} missing the endpoints of {start}")
        section = "".join(pages[starts[start]-1:starts[stop]]).replace("−", "-")
        missing = [value for value in expected if value not in section]
        if missing:
            raise ValueError(f"{pdf.name} missing numerical details in {start}: {missing}")


def check_edition(pdf, lang, figures, references):
    source = (PAPER / lang / pdf.with_suffix(".tex").name).read_text(encoding="utf-8")
    title = re.search(r"pdftitle=\{([^}]+)\}", source)[1]
    # Localized Windows dates may use a different encoding from the title.
    info = poppler("pdfinfo", "-isodates", "-enc", "UTF-8", pdf)
    metadata = re.search(r"(?m)^Title:\s*(.+)$", info)[1].strip()
    text = pdf_text(pdf)
    pages = [compact(page) for page in text.split("\f")]
    if title != metadata or not pages[0].casefold().startswith(compact(title).casefold()):
        raise ValueError(f"{pdf.name} title differs from {lang} source")
    if "??" in text:
        raise ValueError(f"{pdf.name} contains an unresolved reference")
    if "<MINTED>" in text:
        raise ValueError(f"{pdf.name} contains an unrendered code fragment")
    appendix = (PAPER / lang / "appendices/quarter-certificates.tex").read_text(encoding="utf-8")
    names = set(re.findall(r"\\leanname\|([^|]+)\|", appendix))
    if not names:
        raise ValueError(f"{lang} quarter-square appendix has no Lean names")
    missing = sorted(name for name in names if name not in text)
    if missing:
        raise ValueError(f"{pdf.name} has split or missing Lean names: {missing}")
    destinations = poppler("pdfinfo", "-dests", pdf)
    actual = set(re.findall(r'"cite\.([^"]+)"', destinations))
    if actual != references:
        raise ValueError(f"{pdf.name} bibliography differs at {sorted(actual ^ references)}")
    for name, plot in figures.items():
        if not plot or sum(plot in page for page in pages) != 1:
            raise ValueError(f"{pdf.name} does not include the current labels for {name}")
    table = check_rows(pdf, pages, destinations)
    fifth = check_one_fifth(pdf, pages, destinations)
    examples = check_sequence_code(pdf, destinations)
    quarter = check_quarter_rows(pdf, pages)
    comparison_pages = check_comparison_tables(pdf, pages)
    check_cutoff_comparisons(pdf, pages, destinations, comparison_pages)
    check_witness_links(pdf, pages, destinations, comparison_pages)
    check_bit_criterion(pdf, pages, destinations)
    check_passing_classes(pdf, pages, destinations)
    check_fixed_calculations(pdf, pages, destinations)
    print(f"{pdf.name} matches the title, {len(references)} references, "
          f"{len(figures)} figure texts, one-fifth table and code (code on page {fifth}), "
          f"Proposition 9.1, its examples and Lean proof, passing-class counts, 111 linked rows on page {table}, "
          f"nine quarter-square comparisons on page {quarter}, and {len(names)} Lean names.")
    print(f"{pdf.name} Appendix C code on page {examples} onwards. Comparison tables: {comparison_pages}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build-root", type=Path)
    args = parser.parse_args()
    bib = (PAPER / "shared/references.tex").read_text(encoding="utf-8")
    keys = re.findall(r"\\bibitem(?:\[[^\]]+\])?\{([^}]+)\}", bib)
    references = set(keys)
    if not keys or len(keys) != len(references):
        raise ValueError("Empty bibliography or duplicate citation keys")
    figures = {name: compact(pdf_text(PAPER / "figures" / (name + ".pdf"))) for name in FIGURES}
    if "H111" not in figures["low_mr_envelope"]:
        raise ValueError("The low-range plot is missing the 111-row envelope")
    if not all(key in figures["oeis_mr_bounds"] for key in ("Bach", "LLS", "OEIS", "19", "23", "37")):
        raise ValueError("The prime-base comparison lacks a benchmark or a 64-bit example")
    for lang in ("ja", "en"):
        folder = args.build_root / lang if args.build_root else PAPER
        check_edition(folder / f"MR_Paper_{lang.upper()}.pdf", lang, figures, references)


if __name__ == "__main__":
    main()
