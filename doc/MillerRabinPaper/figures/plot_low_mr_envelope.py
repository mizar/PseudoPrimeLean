"""Plot the documented low-range MR envelope and the paper's OEIS snapshot."""

import csv
from math import log
from pathlib import Path

import matplotlib.pyplot as plt
import numpy as np

from plot_gaussian_bounds import (
    BOUNDS, CORRECTION_COEFFICIENT, CORRECTION_SCALE, GAUSSIAN_COEFFICIENT,
    QUADRATIC_COEFFICIENT, QUARTER_END,
)


DIRECTORY = Path(__file__).resolve().parent
PREFIXES = tuple((float(u), float(c)) for _, u, _, c, _, _ in BOUNDS["LowRange"]) + (
    (QUARTER_END, 0.25),
)
ORANGE = "#b65019"
TEAL = "#176578"
PURPLE = "#725695"


def main():
    with (DIRECTORY / "oeis_mr_records.csv").open(encoding="utf-8", newline="") as f:
        records = [(log(int(row["n"])), int(row["witness"])) for row in csv.DictReader(f)]
    positions, witnesses = zip(*records)
    last = positions[-1]
    fig, (zoom, coefficients, wide) = plt.subplots(
        3, 1, figsize=(7.1, 9.7), height_ratios=(1, 1, 2), layout="constrained"
    )

    lower = log(3000)
    small_intervals = ((log(9), log(2047), 2), (log(2047), lower, 3))
    for left, right, bound in small_intervals:
        zoom.plot([left, right], [bound, bound], color=ORANGE, lw=2)
    zoom.vlines([log(2047), lower], [2, 3], [3, PREFIXES[0][1] * lower**2],
                colors=ORANGE, lw=1, linestyles=":")

    for index, (upper, coefficient) in enumerate(PREFIXES):
        right = min(upper, last)
        if lower >= right:
            break
        values = np.linspace(lower, right, 120)
        zoom.plot(values, coefficient * values**2, color=ORANGE, lw=2,
                  label="Low-range envelope (GRH)" if index == 0 else None)
        if upper < last:
            zoom.vlines(upper, coefficient * upper**2, PREFIXES[index + 1][1] * upper**2,
                        colors=ORANGE, lw=1, linestyles=":")
        lower = upper
    zoom.step(positions, witnesses, where="post", color=TEAL, lw=1.5,
              label="OEIS A006945 records")
    zoom.scatter(positions, witnesses, color=TEAL, s=13, zorder=3)
    reference = np.linspace(log(9), last, 400)
    zoom.plot(reference, reference**2 / 4, color=PURPLE, ls="--", lw=1.2,
              label=r"$L^2/4$ (reference)")
    zoom.set(xlim=(log(9) - 0.45, last + 0.45), ylim=(1.1, 1100), yscale="log",
             xlabel=r"$L=\log N$", ylabel="Prime base",
             title="(a) Comparison over the listed OEIS range")
    zoom.legend(loc="upper left", frameon=False, fontsize=9)

    edges = [log(3000), *(upper for upper, _ in PREFIXES)]
    coefficients.stairs([c for _, c in PREFIXES], edges, baseline=None, color=ORANGE,
                        lw=2, label=r"$H_{\mathrm{low}}(L)/L^2$")
    coefficients.axhline(0.25, color=PURPLE, ls="--", lw=1.2, label=r"$1/4$")
    coefficients.axvspan(log(3000), last, color=TEAL, alpha=0.08,
                         label="Range shown in (a), above 3000")
    coefficients.set(xscale="log", xlim=(log(3000), QUARTER_END), ylim=(0.15, 0.26),
                     xlabel=r"$L=\log N$ (log scale)", ylabel="Coefficient",
                     title=f"(b) Coefficient transitions through {QUARTER_END}")
    coefficients.set_xticks([10, 20, 50, 130, 280, QUARTER_END],
                            labels=["10", "20", "50", "130", "280", BOUNDS["QuarterLimit"]])
    coefficients.minorticks_off()
    coefficients.legend(loc="lower right", frameon=False, fontsize=9)

    wide_min, wide_max = log(9), 10**5
    for left, right, bound in small_intervals:
        values = np.geomspace(left, right, 120)
        wide.plot(values, bound / values**2, color=ORANGE, lw=2,
                  label=r"$H_{\mathrm{low}}(L)/L^2$" if left == wide_min else None)
    wide.vlines([log(2047), edges[0]], [2 / log(2047)**2, 3 / edges[0]**2],
                [3 / log(2047)**2, PREFIXES[0][1]],
                colors=ORANGE, lw=1, linestyles=":")
    wide.stairs([c for _, c in PREFIXES], edges, baseline=None, color=ORANGE, lw=2)
    large_input = np.geomspace(edges[-1], wide_max, 500)
    gaussian_ratio = GAUSSIAN_COEFFICIENT - CORRECTION_COEFFICIENT * np.exp(
        -(large_input / CORRECTION_SCALE)**2
    ) / large_input
    upper_ratio = np.minimum(gaussian_ratio, QUADRATIC_COEFFICIENT)
    wide.vlines(edges[-1], PREFIXES[-1][1], upper_ratio[0],
                colors=ORANGE, lw=1, linestyles=":")
    wide.plot(large_input, upper_ratio, color=ORANGE, lw=2)
    # The cumulative witness is constant between records. Normalize the
    # interval itself so the curve falls as L increases between jumps.
    cumulative_x, cumulative_y = [], []
    for (left, witness), (right, _) in zip(records, records[1:]):
        left, right = max(left, wide_min), min(right, wide_max)
        if left < right:
            values = np.geomspace(left, right, 80)
            cumulative_x.extend(values)
            cumulative_y.extend(witness / values**2)
    if wide_min <= last <= wide_max:
        cumulative_x.append(last)
        cumulative_y.append(witnesses[-1] / last**2)
    wide.plot(cumulative_x, cumulative_y, color=TEAL, lw=1.3,
              label=r"$Q_{\mathrm{MR}}(N)/L^2$")

    record_x, record_y = zip(*(
        (position, witness / position**2)
        for position, witness in records
        if wide_min <= position <= wide_max
    ))
    wide.scatter(record_x, record_y, color=TEAL, s=16, zorder=3,
                 label="OEIS A006945 records")
    wide.axhline(QUADRATIC_COEFFICIENT, color="#454545", ls=":", lw=1.2,
                 label="$" + BOUNDS["QuadraticCoefficient"] + "$")
    wide.axhline(0.25, color=PURPLE, ls="--", lw=1.2, label=r"$1/4$")
    wide.set(xscale="log", xlim=(wide_min, wide_max), ylim=(0, 0.43),
             xlabel=r"$L=\log N$ (log scale)", ylabel="Normalized bound",
             title="(c) Cumulative upper bound through $L=10^5$")
    wide.legend(loc="lower right", frameon=False, fontsize=9)

    for ax in (zoom, coefficients, wide):
        ax.grid(axis="y", color="#e4e7eb", linewidth=0.7)
        ax.set_axisbelow(True)
        ax.spines[["right", "top"]].set_visible(False)

    fig.savefig(DIRECTORY / "low_mr_envelope.pdf", metadata={"CreationDate": None})
    with plt.rc_context({"svg.hashsalt": "mr-paper-low-mr-envelope"}):
        fig.savefig(DIRECTORY / "low_mr_envelope.svg", metadata={"Date": None})
    plt.close(fig)


if __name__ == "__main__":
    main()
