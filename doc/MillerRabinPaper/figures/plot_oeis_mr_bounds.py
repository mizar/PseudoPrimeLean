"""Regenerate the OEIS comparison with python figures/plot_oeis_mr_bounds.py.

Requires Matplotlib and NumPy. oeis_mr_records.csv is the paper's snapshot
of PseudoPrime/scripts/data/mr_records.csv, derived from A006945 and A014233.
Repeated thresholds share one record point. No network access is needed.
"""
import csv
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

from plot_gaussian_bounds import BOUNDS, QUADRATIC_COEFFICIENT, gaussian_cutoff_ratio


OUTPUT = Path(__file__).resolve().parent


def main():
    with (OUTPUT / "oeis_mr_records.csv").open(encoding="utf-8", newline="") as stream:
        records = [(int(row["n"]), int(row["witness"])) for row in csv.DictReader(stream)]

    coordinates = np.log(np.asarray([n for n, _ in records], dtype=float))
    witnesses = [witness for _, witness in records]
    x = np.sort(np.r_[np.linspace(coordinates[0], coordinates[-1], 600), np.sqrt(8), np.sqrt(2 / QUADRATIC_COEFFICIENT)])
    floor, limit, amplitude, scale = (float(BOUNDS[k]) for k in
                                      ("FixedFloor", "FixedLimit", "FixedAmplitude", "FixedScale"))
    x = np.sort(np.r_[x, np.sqrt(2 / floor)])
    fixed = np.maximum(floor, limit - amplitude * np.log1p(x / scale) / x)
    coefficient = np.minimum(np.minimum(gaussian_cutoff_ratio(x), QUADRATIC_COEFFICIENT), fixed)
    cutoff = np.maximum(2, coefficient * x**2)
    assert np.all(np.diff(cutoff) >= 0)
    assert np.all(np.asarray(witnesses) <= np.interp(coordinates, x, cutoff))

    plt.rcParams.update({"svg.fonttype": "path", "svg.hashsalt": "mr-paper-oeis",
                         "pdf.fonttype": 42})
    fig, ax = plt.subplots(figsize=(6.5, 3.55), layout="constrained")
    ax.step(coordinates, witnesses, where="post", color="#135c72", linewidth=2.1,
            label=r"$Q_{\mathrm{MR}}(N)$ (OEIS A006945, OEIS A014233)")
    ax.scatter(coordinates, witnesses, color="#135c72", s=15, zorder=3)
    ax.plot(x, cutoff, color="#d55e00", linewidth=2,
            label=r"$\min(F(L),B_d(L),B_*(L))$")
    quadratic_label = (
        "Quadratic upper bound\n"
        r"$\max\left\{2," + BOUNDS["QuadraticCoefficient"] + r"L^2\right\}$"
    )
    ax.plot(x, np.maximum(2, QUADRATIC_COEFFICIENT * x**2), color="#65519a",
            linestyle="-.", label=quadratic_label)
    ax.set(yscale="log", xlabel=r"$L=\ln N$", ylabel="Prime witness bound",
           xlim=(coordinates[0] - 0.7, coordinates[-1] + 0.7))
    ax.grid(axis="y", color="#d9dee2", linewidth=0.7)
    ax.spines[["top", "right"]].set_visible(False)
    ax.legend(loc="lower left", bbox_to_anchor=(0, 1), frameon=False, borderaxespad=0)
    svg = OUTPUT / "oeis_mr_bounds.svg"
    fig.savefig(svg, metadata={"Date": None})
    svg.write_text(
        "\n".join(line.rstrip() for line in svg.read_text(encoding="utf-8").splitlines()) + "\n",
        encoding="utf-8",
        newline="\n",
    )
    fig.savefig(OUTPUT / "oeis_mr_bounds.pdf", metadata={"CreationDate": None})
    plt.close(fig)


if __name__ == "__main__":
    main()
