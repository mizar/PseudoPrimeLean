"""Plot the envelope from the 111 updated bounds against global cutoffs and OEIS records."""

import csv
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

from plot_gaussian_bounds import (
    BOUNDS, GAUSSIAN, FIXED, ORANGE, QUADRATIC, TEAL, LOG_3000, LOG_2047, COEFFICIENTS,
    REPORTED_LIMITS, fixed_short_ratio, gaussian_cutoff_ratio, study_ratio, profile_mesh,
    quadratic_ratio, save_figure,
)


DIRECTORY = Path(__file__).resolve().parent


def plot_profiles(ax, x):
    ax.plot(x, study_ratio(x), color=ORANGE, lw=2.15, label=r"$H_{111}/L^2$")
    ax.plot(x, fixed_short_ratio(x), color=FIXED, lw=1.3, ls="-.", label=r"$B_*/L^2$")


def main(output=DIRECTORY):
    with (DIRECTORY / "oeis_mr_records.csv").open(encoding="utf-8", newline="") as f:
        records = [(np.log(float(row["n"])), int(row["witness"])) for row in csv.DictReader(f)]
    positions, witnesses = map(np.asarray, zip(*records))
    start, last = positions[0], positions[-1]
    fig, (zoom, coefficients, wide) = plt.subplots(
        3, 1, figsize=(7.1, 9.4), height_ratios=(1, 1.12, 1.42), layout="constrained"
    )

    x = profile_mesh(start, last)
    assert np.all(witnesses <= study_ratio(positions) * positions**2 + 1e-9)
    zoom.plot(x, gaussian_cutoff_ratio(x) * x**2, color=GAUSSIAN, lw=1.35,
              ls="--", label=r"$F$")
    zoom.plot(x, study_ratio(x) * x**2, color=ORANGE, lw=2.4,
              label=r"$H_{111}$")
    zoom.plot(x, fixed_short_ratio(x) * x**2, color=FIXED, lw=1.25, ls="-.", label=r"$B_*$")
    zoom.step(positions, witnesses, where="post", color=TEAL, lw=1.5, label=r"$Q_{\rm MR}$ (OEIS)")
    zoom.scatter(positions, witnesses, color=TEAL, s=13, zorder=3)
    zoom.set(xlim=(start - 0.45, last + 0.45), ylim=(1.35, 1250), yscale="log",
             xlabel=r"$L=\ln N$", ylabel="Prime base", title="(a) Listed OEIS records")
    zoom.legend(loc="upper left", frameon=False, fontsize=9, handlelength=2.15, ncol=2,
                columnspacing=1.2)

    x = profile_mesh(LOG_3000, 800)
    plot_profiles(coefficients, x)
    coefficients.plot(x, gaussian_cutoff_ratio(x), color=GAUSSIAN, ls="--", lw=1.25,
                      label=r"$F/L^2$")
    coefficients.axvspan(LOG_3000, last, color=TEAL, alpha=0.065)
    coefficients.set(xscale="log", xlim=(LOG_3000, 800), ylim=(0.15, 0.267),
                     xlabel=r"$L=\ln N$", ylabel="Coefficient",
                     title="(b) Small and intermediate inputs")
    coefficients.set_xticks([10, 20, 40, 70, 100, 200, 400, 800],
                            labels=["10", "20", "40", "70", "100", "200", "400", "800"])
    coefficients.minorticks_off()
    coefficients.legend(loc="lower right", frameon=False, fontsize=9)

    end = 10**6
    x = profile_mesh(start, end)
    plot_profiles(wide, x)
    bound = study_ratio(x) * x**2
    assert np.all(np.diff(bound) >= -1e-12 * bound[:-1])
    assert np.all(study_ratio(x) <= fixed_short_ratio(x))
    assert np.all(study_ratio(x) <= gaussian_cutoff_ratio(x))
    endpoints, first = np.unique(REPORTED_LIMITS, return_index=True)
    assert np.array_equal(study_ratio(endpoints), COEFFICIENTS[first])
    assert study_ratio(np.array([float(BOUNDS["ConditionalFiniteLimit"])]))[0] == 0.27
    assert study_ratio(np.array([end]))[0] == float(BOUNDS["SincCoefficient"])
    assert study_ratio(np.array([LOG_2047]))[0] == 3 / LOG_2047**2

    # The cumulative witness is constant between records. Normalize each
    # interval before drawing the jump to the next record.
    cumulative_x, cumulative_y = [], []
    for (left, witness), (right, _) in zip(records, records[1:]):
        values = np.geomspace(left, right, 80)
        cumulative_x.extend(values)
        cumulative_y.extend(witness / values**2)
    cumulative_x.append(last)
    cumulative_y.append(witnesses[-1] / last**2)
    wide.plot(cumulative_x, cumulative_y, color=TEAL, lw=1.3,
              label=r"$Q_{\rm MR}(N)/L^2$")
    wide.scatter(positions, witnesses / positions**2, color=TEAL, s=16, zorder=3)
    wide.plot(x, gaussian_cutoff_ratio(x), color=GAUSSIAN, lw=1.3, ls="--", label=r"$F/L^2$")
    wide.plot(x, quadratic_ratio(x), color=QUADRATIC, ls=":", lw=1.45, label=r"$B_d/L^2$")
    wide.set(xscale="log", xlim=(start, end), ylim=(0, 0.43),
             xlabel=r"$L=\ln N$", ylabel="Normalized bound",
             title=r"(c) Cumulative bounds through $L=10^6$")
    wide.legend(loc="lower right", frameon=False, fontsize=9, ncol=2, handlelength=2.3)
    for ax in (zoom, coefficients, wide):
        ax.grid(axis="y", color="#e4e7eb", linewidth=0.7)
        ax.set_axisbelow(True)
        ax.spines[["right", "top"]].set_visible(False)
    save_figure(fig, output, "low_mr_envelope")


if __name__ == "__main__":
    main()
