"""Reproduce the coefficient comparisons and collect evidence for each row.

Run from PseudoPrimeWork/20261212_MR. The older check_fine.py imports a
different check_outer.py from the one now present. Avoid the unused ten-root
branch. Keep the original numerical functions and safety checks intact.
See REPRODUCIBILITY.md for the other methods and the scope of this replay.
"""

import argparse
import ast
import csv
from fractions import Fraction as F
from pathlib import Path
import re
import runpy
import sys
from types import ModuleType

PAPER = Path(__file__).resolve().parent
WORK = Path.cwd()


def read(name):
    return (WORK / name).read_text(encoding="utf-8-sig")


def declarations(name, *, constants=(), functions=(), dependencies=()):
    """Read just the required original top-level declarations, without writing modules."""
    source = WORK / (name + ".py")
    body = ast.parse(read(source), filename=str(source)).body
    module = ModuleType(name)
    for dependency, exports in dependencies:
        for key in exports.split():
            setattr(module, key, getattr(dependency, key))
    for node in body:
        if isinstance(node, ast.Assign) and len(node.targets) == 1:
            key = getattr(node.targets[0], "id", None)
            if key in constants:
                setattr(module, key, ast.literal_eval(node.value))
        if isinstance(node, ast.FunctionDef) and node.name in functions:
            unit = ast.Module(body=[node], type_ignores=[])
            exec(compile(unit, str(source), "exec"), vars(module))
    assert all(hasattr(module, key) for key in (*constants, *functions))
    sys.modules[name] = module


def baseline():
    # check_next_bounds.baseline imports only these two integer constants.
    declarations("check_micro", constants=("END",))
    declarations("check_fine251", constants=("END251",))
    from check_next_bounds import check_published
    return {int(k): F(v) for k, v in check_published()}


def run_low():
    baseline()
    import check_low
    import check_low_band
    check_low.verify()
    check_low_band.verify()


def run_five(executable):
    import check_focus
    import check_displacement
    import check_stair
    declarations(
        "check_fine", functions=("tight_weights", "refined"),
        dependencies=(
            (check_focus, "directions D Q S T ceildiv check gamma_bounds"),
            (check_displacement, "ADDED MULT WEIGHT"),
            (check_stair, "primes log_interval isqrt"),
        ),
    )
    from check_fine251 import second, END251, check, Q, TARGET
    assert 147107 * 10**15 <= 251 * (END251 * 100)**2 < 251 * 765615000**2 < 147137 * 10**15
    assert TARGET * 10 < END251 < 7660000
    pack, steps = second()
    old = check(executable, pack, steps, TARGET, Q(END251, 10))
    assert old
    print("previous", 251, TARGET, END251, old, flush=True)
    calls = check(executable, pack, steps, Q(END251, 10), Q(765613920, 1000))
    assert calls
    print("covered", 251, END251 * 100, 765613920, calls)


def check_gain(path):
    """Independently obtain the four weights and two heights for the mass estimate."""
    from check_prime_step import S, T, prepare, jumps, gains

    arithmetic = runpy.run_path(str(PAPER / "check-arithmetic.py"))
    moments = prepare(path)
    nodes = jumps(path)
    assert (S, T) == (10**20, 10**15)
    assert [(p, j) for p, j, _, _ in nodes] == [(131249, 37711), (131251, 37711)]
    assert tuple((a, b) for _, _, a, b in nodes) == arithmetic["MASS_WEIGHTS"]
    values = moments[2][0][0]
    assert tuple(values[j] for j in (37711, 37712)) == arithmetic["MASS_KERNEL"]
    g = gains(moments, nodes)([[0]*15]*3)
    assert g == arithmetic["mass_gain"]()
    print(f"Matched the two-prime mass kernel and weights. g = {g}")


def compare_study():
    old = baseline()
    with (WORK / "next_bounds.csv").open(encoding="ascii", newline="") as stream:
        original = list(csv.DictReader(stream))
    with (PAPER / "shared/coefficient-intervals.csv").open(encoding="ascii", newline="") as stream:
        rows = list(csv.DictReader(stream))
    results = re.findall(
        r"^\| (0\.\d{3}) \| ([\d.]+) \| ([\d.]+) \| ([\d.]+) \|$",
        read("BeyondPseudoPrime.md").split("### 全111行", 1)[1].split("</details>", 1)[0],
        re.MULTILINE,
    )
    assert len(rows) == len(original) == len(results) == 111
    keys = ("coefficient", "log_limit", "reported_limit")
    for k, (row, prior, values) in enumerate(zip(rows, original, results, strict=True), 160):
        assert [F(row[name]) for name in keys] == [F(values[i]) for i in (0, 2, 3)]
        assert F(row["coefficient"]) == F(k, 1000)
        if k == 250:
            assert old[k] == F(prior["new_U"]) == F("724.541670")
            assert "724.589723896876 < L" in read("NextLocation.md")
            assert "724.590777383930" in read("NextLocation.md").split("## 7")[0]
            assert F(row["reported_limit"]) == F("724.590777383930")
            assert F(row["join_from"]) == F("724.589723896876")
        else:
            assert old[k] == F(row["join_from"])
            assert F(prior["new_U"]) == F(row["reported_limit"])
    print("Matched 111 rows, including the later quarter-square endpoint.")
    return rows


def row_details(directory, rows):
    """Match adjacent ranges and retain a short calculation record for each final interval."""
    def log(name):
        return (directory / (name + ".txt")).read_text(encoding="utf-8-sig").splitlines()

    def check(k, left, right):
        row = rows[k - 160]
        assert F(row["join_from"]) == left and F(row["reported_limit"]) == right, k

    result = {}
    # A. Check that the initial, single-band, nested, and finer-grid runs join.
    initial = [s.split() for s in log("low_initial_bands") if re.match(r"^\d{3} \d+ ", s)]
    nested = [s.split() for s in log("low_base") if re.match(r"^\d{3} \d+ ", s)]
    precise = [s.split(maxsplit=5) for s in log("low_next") if s.startswith("precise ")]
    assert len(initial) == 180 and len(nested) == len(precise) == 90
    for n, (_, k, end, prime, count, selection) in enumerate(precise):
        first, second, third = initial[n], initial[n + 90], nested[n]
        assert k == first[0] == second[0] == third[0] == str(160 + n)
        assert first[2] == second[1] and second[2] == third[1]
        left, right = F(third[2])/1000, F(end)/10**6
        k = int(k)
        check(k, left, right)
        assert count == "0" and F(k, 1000)*right**2 < int(prime)
        if k == 160:
            assert selection == "None"
            test = "direct"
        elif k in (161, 162):
            assert selection == "None" and f"second {k} {end} 0" in log("low_next")
            test = "second root"
        else:
            i, j, x, y, m, neg = ast.literal_eval(selection)
            assert 0 <= i < 89 and 0 <= j < 89 and y <= x and m < -neg
            test = f"profiles={i}/{j} grid={x}/{y} half-counts={m}/{-neg}"
        result[k] = f"next prime={prime} {test}"

    # C. The diagnostic records the maximum recursion count per candidate.
    five = log("five_new")
    assert five.count("count vectors 7") == 2
    assert "previous 251 765612 7656135 2006" in five
    assert "covered 251 765613500 765613920 13003" in five
    check(251, F(765613500, 10**6), F(765613920, 10**6))
    result[251] = "primes=147107/147137 vectors=7 max calls=13003"

    # D. The first run prints units of 10^-5 and the second prints units of 10^-6.
    four = [s.split() for s in log("four_base") if re.match(r"^\d{3} \d+ ", s)]
    micro = [s.split() for s in log("four_next") if s.startswith("micro ")]
    assert len(four) == len(micro) == 17
    for k, (prior, (_, key, left, right, width)) in enumerate(zip(four, micro), 252):
        assert str(k) == key == prior[0] and 10*int(prior[2]) == int(left)
        assert int(right) - int(left) == 10*int(width) > 0
        check(k, F(left)/10**6, F(right)/10**6)
        result[k] = f"fixed bases through={F(k, 1000)*(F(left)/10**6)**2 // 1} width={width}/100000"

    # E. Verify strict lower margins on both consecutive meshes.
    coarse, fine = log("cut_base"), log("cut_next")
    assert any(s.startswith("100 certified sign changes") for s in coarse)
    for k, start, stop, cells, lower, tail in (
        (269, 20103, 20707, 37, "0.00318", "0.002399"),
        (270, 469090, 477722, 81, "0.00560", "0.000739"),
    ):
        end = 100*stop + cells
        for lines, prefix, margin in (
            (coarse, f"{k} {start} {stop} [", lower),
            (fine, f"covered {k} {end} [", tail),
        ):
            value, = (s[len(prefix):].split(",")[0] for s in lines if s.startswith(prefix))
            assert F(value) > F(margin)
        assert any(s.startswith(f"first unresolved cell {k} {end} [-") for s in fine)
        check(k, F(stop), F(end, 100))
        result[k] = f"cells={stop-start}/{cells} margins>{lower}/{tail}"
    # B. Only the full location run reaches the final two exclusions.
    quarter = log("quarter_next")
    for label in ("location_vacant", "location_adjacent", "location_right", "location_left"):
        assert f"{label} 0 []" in quarter
    assert "even_four 40 43405 2179580" in quarter
    assert any(s.startswith("remaining ") and s.endswith("[(0, 369), (1, 129)]") for s in quarter)
    assert any(s.startswith("right ") and s.endswith("[(0, 3076509), (1, 1056)]") for s in quarter)
    assert any(s.startswith("left ") and s.endswith("[(1, 979)]") for s in quarter)
    assert "rise==2*(724590777383930-724574000000000)" in read("check_next_location.py")
    check(250, F("724.589723896876"), F("724.590777383930"))
    result[250] = "primes=131249/131251 groups=40 adjacent=369/129->0 right=1056->0 left=979->0"

    assert sorted(result) == list(range(160, 271))
    return result


def compare_logs(directory, rows, output):
    inputs = runpy.run_path(str(PAPER / "check-arithmetic.py"))
    details = row_details(directory, rows)
    data = [("coefficient", "log_limit", "g_upper", "g_next_lower", "join_from",
             "reported_limit", "method", "calculation")]
    for k, row in enumerate(rows, 160):
        hi, lo = inputs["endpoint_evidence"](F(row["log_limit"]))
        data.append((row["coefficient"], row["log_limit"], hi, lo, row["join_from"],
                     row["reported_limit"], row["method"], details[k]))
    if output:
        with output.open("w", encoding="ascii", newline="") as stream:
            csv.writer(stream, lineterminator="\n").writerows(data)
    else:
        with (PAPER / "shared/coefficient-checks.csv").open(encoding="ascii", newline="") as stream:
            assert list(map(tuple, csv.reader(stream))) == data
    print("Matched endpoints and diagnostics for all 111 finite comparisons.")


def main():
    if not __debug__:
        raise SystemExit("Run without -O so that all checks execute.")
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group(required=True)
    modes.add_argument("--low", action="store_true", help="run the initial and single-band stages")
    modes.add_argument("--five", type=Path, metavar="COUPLED", help="run the c=0.251 branch")
    modes.add_argument("--gain", type=Path, metavar="EW32", help="verify the two-prime mass gain")
    modes.add_argument("--sources", action="store_true", help="compare with the study tables")
    modes.add_argument("--logs", type=Path, metavar="DIR", help="check fresh logs against the rows")
    parser.add_argument("--write-csv", type=Path, metavar="FILE", help="export diagnostics with --logs")
    args = parser.parse_args()
    if args.write_csv and not args.logs:
        parser.error("--write-csv requires --logs")
    if not (WORK / "NextLocation.md").is_file():
        parser.error("Run in the 20261212_MR directory.")
    sys.path.insert(0, str(WORK))
    if args.low:
        run_low()
    elif args.gain:
        check_gain(args.gain.resolve(strict=True))
    elif args.five:
        run_five(args.five.resolve(strict=True))
    elif args.logs:
        compare_logs(args.logs, compare_study(), args.write_csv)
    else:
        compare_study()


if __name__ == "__main__":
    main()
