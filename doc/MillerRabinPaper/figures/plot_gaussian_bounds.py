"""Compare the global cutoffs with the updated envelope and 111 reported rows.

Run with Matplotlib and NumPy. The plots use the same parameters as the
manuscript. check-arithmetic.py verifies the switch brackets independently.
"""
import csv
import json
from fractions import Fraction
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np


BOUNDS = json.loads(
    (Path(__file__).resolve().parents[1] / "shared" / "bounds.json").read_text(encoding="utf-8")
)
GAUSSIAN_COEFFICIENT = float(Fraction(BOUNDS["GaussianCoefficient"]))
QUADRATIC_COEFFICIENT = float(BOUNDS["QuadraticCoefficient"])
CORRECTION_COEFFICIENT = float(Fraction(BOUNDS["GaussianAmplitude"]))
CORRECTION_SCALE = float(BOUNDS["GaussianScale"])
L_MIN, L_MAX = 10, 60000
DIRECTORY = Path(__file__).resolve().parent
FIXED_FLOOR, FIXED_LIMIT, FIXED_AMPLITUDE, FIXED_SCALE = (
    float(BOUNDS[k]) for k in ("FixedFloor", "FixedLimit", "FixedAmplitude", "FixedScale")
)
QUARTER = float(Fraction(BOUNDS["QuarterCoefficient"]))
GAUSSIAN, FIXED, QUADRATIC = "#17689c", "#973878", "#293c48"
ORANGE, TEAL = "#bc571a", "#087361"


def gaussian_cutoff_ratio(values):
    """F(L)/L^2, including the base-two floor."""
    correction = CORRECTION_COEFFICIENT / values * np.exp(-(values / CORRECTION_SCALE)**2)
    return np.maximum(2 / values**2, np.maximum(QUARTER, GAUSSIAN_COEFFICIENT - correction))


def fixed_short_ratio(values):
    """B_*(L)/L^2 from prime_millerRabin_fixedShort_criterion."""
    correction = FIXED_AMPLITUDE * np.log1p(values / FIXED_SCALE) / values
    return np.maximum(2 / values**2, np.maximum(FIXED_FLOOR, FIXED_LIMIT - correction))


def quadratic_ratio(values):
    return np.maximum(2 / values**2, QUADRATIC_COEFFICIENT)


def gap(values):
    """Positive wherever the logarithmic correction wins against both alternatives."""
    return 1000 * (np.minimum(gaussian_cutoff_ratio(values), quadratic_ratio(values))
                   - fixed_short_ratio(values))


def crossing(f, left, right):
    """Locate a crossing for plotting only. See the rational checks for proof."""
    lo = f(left)
    assert lo * f(right) < 0
    for _ in range(50):
        mid = (left + right) / 2
        if f(mid) * lo > 0:
            left = mid
        else:
            right = mid
    return (left + right) / 2


def save_figure(fig, output, stem):
    """Write matching vector files without a volatile timestamp."""
    svg = output / (stem + ".svg")
    with plt.rc_context({"svg.fonttype": "path", "svg.hashsalt": stem, "pdf.fonttype": 42}):
        fig.savefig(svg, metadata={"Date": None})
        fig.savefig(output / (stem + ".pdf"), metadata={"CreationDate": None})
    rows = svg.read_text(encoding="utf-8").splitlines()
    svg.write_bytes(("\n".join(line.rstrip() for line in rows) + "\n").encode())
    plt.close(fig)


def read_intervals():
    """Load c, the logarithmic endpoint and the reported inclusive endpoint."""
    with (DIRECTORY.parent / "shared" / "coefficient-intervals.csv").open(
            encoding="ascii", newline="") as stream:
        rows = list(csv.DictReader(stream))
    if len(rows) != 111:
        raise ValueError("Expected 111 coefficients")
    data = []
    for k, row in enumerate(rows, 160):
        c, log, start, work = (Fraction(row[key]) for key in
                               ("coefficient", "log_limit", "join_from", "reported_limit"))
        if c != Fraction(k, 1000) or not (8 < log < work and 8 < start < work):
            raise ValueError(f"Invalid endpoints for {c}")
        data.append((c, log, work))
    if any(x[2] > y[2] for x, y in zip(data, data[1:])):
        raise ValueError("The reported upper endpoints must be nondecreasing")
    return np.array(data, dtype=float).T


COEFFICIENTS, LOG_LIMITS, REPORTED_LIMITS = read_intervals()
REPORT = "#00685d"
LOG_2047, LOG_3000 = np.log(2047), np.log(3000)


def profile_mesh(left, right):
    """Preserve jumps and closed endpoints, including shared upper endpoints."""
    ends = np.r_[LOG_2047, LOG_3000, REPORTED_LIMITS]
    x = np.r_[np.geomspace(left, right, 2400), ends, np.nextafter(ends, 0),
              np.nextafter(ends, np.inf)]
    return np.unique(x[(x >= left) & (x <= right)])


def study_ratio(x):
    """H_111/L² from the 111-row comparison, conditional on the study's finite results."""
    indices = np.searchsorted(REPORTED_LIMITS, x, side="left")
    eligible = np.r_[COEFFICIENTS, np.inf][indices]
    # Here x >= log 3000 in the last branch, hence the floor 2 in B_{d_s} is inactive.
    ratio = np.minimum.reduce([eligible, fixed_short_ratio(x), gaussian_cutoff_ratio(x),
                               np.full_like(x, float(BOUNDS["SincCoefficient"]), dtype=float)])
    return np.where(x < LOG_2047, 2 / x**2, np.where(x < LOG_3000, 3 / x**2, ratio))


def plot_difference(ax, values, markers, last_switch):
    delta = gap(values)
    ax.axhline(0, color="#6d7981", lw=0.8)
    for color, active in ((FIXED, delta >= 0), (GAUSSIAN, (delta <= 0) & (values <= last_switch)),
                          (QUADRATIC, values >= last_switch)):
        ax.fill_between(values, 0, delta, where=active, color=color, alpha=0.13, interpolate=True)
        ax.plot(values, np.where(active, delta, np.nan), color=color, lw=1.95)
    for number, x in markers:
        ax.axvline(x, color="#89949a", linestyle=":", lw=0.95)
        ax.plot(x, gap(x), marker="o", ms=4.8, mfc="white", mec=QUADRATIC, mew=1.1)
        ax.text(x, 0.95, rf"$\lambda_{number}$", ha="center", va="top", color=QUADRATIC,
                transform=ax.get_xaxis_transform(), bbox={"facecolor": "white", "edgecolor": "none", "pad": 1.3}, fontsize=10)
    ax.set(xlim=(values[0], values[-1]), xlabel=r"$L=\ln n$")


def main(output=DIRECTORY):
    first = crossing(gap, 645, 646)
    second = crossing(gap, 727, 728)
    third = crossing(gap, 18165, 18166)
    last = crossing(lambda x: gaussian_cutoff_ratio(x) - quadratic_ratio(x), 30285, 30286)
    turn = crossing(lambda x: GAUSSIAN_COEFFICIENT - QUARTER
                    - CORRECTION_COEFFICIENT / x * np.exp(-(x / CORRECTION_SCALE)**2), 656, 663)
    fig = plt.figure(figsize=(6.8, 5.15), layout="constrained")
    grid = fig.add_gridspec(2, 2, height_ratios=[1.12, 1], width_ratios=[1, 1.35])
    top = fig.add_subplot(grid[0, :])
    left, right = fig.add_subplot(grid[1, 0]), fig.add_subplot(grid[1, 1])
    values = np.sort(np.r_[np.geomspace(L_MIN, L_MAX, 1400), turn, first, second, third, last])
    top.set_xscale("log")
    top.plot(values, gaussian_cutoff_ratio(values), color=GAUSSIAN, lw=1.9, ls="--",
             label=r"$F(L)/L^2$")
    top.plot(values, fixed_short_ratio(values), color=FIXED, lw=2.1, label=r"$B_*(L)/L^2$")
    top.plot(values, quadratic_ratio(values), color=QUADRATIC, lw=1.5, ls=":",
             label=r"$B_d(L)/L^2$")
    mesh = profile_mesh(L_MIN, L_MAX)
    top.plot(mesh, study_ratio(mesh), color=ORANGE, lw=1.5, ls="-.",
             label=r"$H_{111}(L)/L^2$")
    top.set(xlim=(L_MIN, L_MAX), ylim=(0.151, 0.283), xlabel=r"$L=\ln n$",
            ylabel="Normalized cutoff", yticks=[0.16, 0.19, 0.22, 0.25, 0.27])
    top.set_xticks([10, 30, 100, 300, 1000, 3000, 10000, 30000, 60000],
                   labels=["10", "30", "100", "300", "1000", "3000", "10000", "30000", "60000"])
    top.minorticks_off()
    top.legend(loc="lower left", bbox_to_anchor=(0.045, 1.025, 0.95, 0.1), mode="expand",
               borderaxespad=0, frameon=False, ncol=4, fontsize=10.2, handlelength=1.9)
    top.text(0, 1.095, "(a)", transform=top.transAxes, color=QUADRATIC)

    short = np.sort(np.r_[np.linspace(620, 800, 600), first, turn, second])
    plot_difference(left, short, [(1, first), (2, second)], last)
    left.set(ylim=(-0.43, 0.88), xticks=[620, 660, 700, 750, 800], ylabel=r"$10^3\,\Delta(L)$")
    left.set_title("(b)", loc="left", fontsize=10, pad=4, color=QUADRATIC)
    left.text(672, -0.132, "$F$", color=GAUSSIAN, fontsize=11)
    left.text(756, 0.27, r"$B_*$", color=FIXED, fontsize=11)

    long = np.sort(np.r_[np.geomspace(800, L_MAX, 1200), third, last])
    right.set_xscale("log")
    plot_difference(right, long, [(3, third), (4, last)], last)
    right.set(ylim=(-0.95, 1.14), ylabel=r"$10^3\,\Delta(L)$", yticks=[-0.8, -0.4, 0, 0.4, 0.8])
    right.set_xticks([800, 2000, 5000, 12000, 27000, 60000],
                     labels=["800", "2000", "5000", "12000", "27000", "60000"])
    right.minorticks_off()
    right.set_title("(c)", loc="left", fontsize=10, pad=4, color=QUADRATIC)
    right.text(2600, 0.30, r"$B_*$", color=FIXED, fontsize=11)
    right.text(20100, -0.52, "$F$", color=GAUSSIAN, fontsize=11)
    right.text(37700, -0.32, r"$B_d$", color=QUADRATIC, fontsize=11)
    for ax in (top, left, right):
        ax.set_axisbelow(True)
        ax.grid(axis="y", color="#e0e5e9", linewidth=0.65)
        ax.spines[["top", "right"]].set_visible(False)
        ax.tick_params(labelsize=8.5)
    save_figure(fig, output, "gaussian_bounds")


if __name__ == "__main__":
    main()
