"""Regenerate the paper figure with python figures/plot_gaussian_bounds.py.

Requires Matplotlib and NumPy. The SVG is editable, and the matching PDF
is the vector figure included by LuaLaTeX.
"""
import json
from fractions import Fraction
from pathlib import Path
import sys

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[3] / "scripts"))
from mr_prefix_profile import step_plot_data


BOUNDS = json.loads(
    (Path(__file__).resolve().parents[1] / "shared" / "bounds.json").read_text(encoding="utf-8")
)
GAUSSIAN_COEFFICIENT = float(Fraction(BOUNDS["GaussianCoefficient"]))
QUADRATIC_COEFFICIENT = float(BOUNDS["QuadraticCoefficient"])
CORRECTION_COEFFICIENT = float(Fraction(BOUNDS["GaussianAmplitude"]))
CORRECTION_SCALE = float(BOUNDS["GaussianScale"])
QUARTER_END = float(BOUNDS["QuarterLimit"])
L_MIN, L_MAX = 10, 60000
Y_MIN, Y_MAX = 0.246, 0.274


def gaussian_cutoff_ratio(values):
    correction = CORRECTION_COEFFICIENT / values * np.exp(
        -(values / CORRECTION_SCALE) ** 2
    )
    return np.maximum.reduce(
        (2 / values**2, np.full_like(values, 0.25), GAUSSIAN_COEFFICIENT - correction)
    )


def save_svg(fig, path):
    fig.savefig(path, metadata={"Date": None})
    lines = path.read_text(encoding="utf-8").splitlines()
    path.write_text("\n".join(line.rstrip() for line in lines) + "\n", encoding="utf-8", newline="\n")


def main():
    values = np.geomspace(L_MIN, L_MAX, 800)
    plt.rcParams.update({
        "svg.fonttype": "path",
        "svg.hashsalt": "mr-paper-gaussian-bounds",
        "pdf.fonttype": 42,
    })
    fig, ax = plt.subplots(figsize=(6.5, 3.25), layout="constrained")
    ax.set_xscale("log")
    ax.plot(values, gaussian_cutoff_ratio(values), color="#135c72", linewidth=2.3,
            label=r"$F(L)/L^2$")
    starts_at = 663
    prefix_ends = np.array([float(upper) for _, upper, *_ in BOUNDS["LowRange"]] + [QUARTER_END])
    prefix_coefficients = np.array([float(row[3]) for row in BOUNDS["LowRange"]] + [0.25])
    low_edges = np.r_[L_MIN, prefix_ends[(L_MIN < prefix_ends) & (prefix_ends < starts_at)], starts_at]
    low_profile = prefix_coefficients[np.searchsorted(prefix_ends, low_edges[1:])]
    profile, edges = step_plot_data(starts_at, L_MAX)
    ax.stairs(np.r_[low_profile, profile], np.r_[low_edges[:-1], edges], baseline=None,
              color="#b65019", linewidth=1.65,
              label="Certified quadratic envelope")
    ax.axhline(QUADRATIC_COEFFICIENT, color="#7d3f23", linestyle="--",
               label="$" + BOUNDS["QuadraticCoefficient"] + "$")
    ax.plot([L_MIN, QUARTER_END], [0.25, 0.25], color="#435368", linestyle=":",
            linewidth=2, label=rf"$1/4$ ($L\leq{QUARTER_END}$)")
    ax.axvline(QUARTER_END, color="#9ca6ad", linewidth=0.8)
    ax.annotate(rf"$L={QUARTER_END}$", (QUARTER_END, 0.25), xytext=(-7, 12),
                textcoords="offset points", ha="right", color="#435368")
    ax.set(xlim=(L_MIN, L_MAX), ylim=(Y_MIN, Y_MAX), xlabel=r"$L=\ln n$",
           ylabel=r"$\mathrm{Upper\ bound}/L^2$")
    ax.grid(axis="y", color="#d9dee2", linewidth=0.7)
    ax.spines[["top", "right"]].set_visible(False)
    ax.legend(loc="lower left", bbox_to_anchor=(0, 1.015), borderaxespad=0, frameon=False, ncol=2)
    output = Path(__file__).resolve().parent
    save_svg(fig, output / "gaussian_bounds.svg")
    fig.savefig(output / "gaussian_bounds.pdf", metadata={"CreationDate": None})
    plt.close(fig)


if __name__ == "__main__":
    main()
