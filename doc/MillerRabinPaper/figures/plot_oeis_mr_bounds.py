"""Regenerate the OEIS comparison with python figures/plot_oeis_mr_bounds.py.

Requires Matplotlib and NumPy. oeis_mr_records.csv is the paper's snapshot
of PseudoPrime/scripts/data/mr_records.csv, derived from A006945 and A014233.
Repeated thresholds share one record point. A highlighted individual
witness comes from the 64-bit census in Section 10. Its value is checked
by the integer-only implementation. No network access is needed.
"""
from bisect import bisect_right
import csv
import runpy
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

from plot_gaussian_bounds import (
    GAUSSIAN, FIXED, QUADRATIC, ORANGE, TEAL, FIXED_FLOOR, QUARTER, QUADRATIC_COEFFICIENT,
    fixed_short_ratio, gaussian_cutoff_ratio, quadratic_ratio, save_figure,
)


DIRECTORY = Path(__file__).resolve().parent


def main(output=DIRECTORY):
    with (DIRECTORY / "oeis_mr_records.csv").open(encoding="utf-8", newline="") as stream:
        records = [(int(row["n"]), int(row["witness"])) for row in csv.DictReader(stream)]

    coordinates = np.log(np.asarray([n for n, _ in records], dtype=float))
    witnesses = np.array([p for _, p in records])
    floors = np.sqrt(2 / np.array([QUARTER, QUADRATIC_COEFFICIENT, FIXED_FLOOR]))
    x = np.unique(np.r_[np.linspace(coordinates[0], coordinates[-1], 700), floors, coordinates])
    fixed = np.maximum(2, fixed_short_ratio(x) * x**2)
    np.testing.assert_allclose(fixed, np.maximum(2, FIXED_FLOOR * x**2), rtol=1e-14)
    assert np.all(np.diff(fixed) >= 0) and np.all(witnesses <= np.interp(coordinates, x, fixed))
    assert np.all(fixed_short_ratio(x) <= np.minimum(gaussian_cutoff_ratio(x), quadratic_ratio(x)))

    quadratic = quadratic_ratio(x) * x**2
    gaussian = gaussian_cutoff_ratio(x) * x**2
    lls, bach = x**2, 2 * x**2
    np.testing.assert_allclose(gaussian, np.maximum(2, QUARTER * x**2), rtol=1e-14)
    assert np.all(gaussian <= quadratic) and np.all(quadratic < lls) and np.all(lls < bach)

    fig, ax = plt.subplots(figsize=(6.75, 4.4), layout="constrained")
    ax.plot(x, bach, color=ORANGE, lw=1.65, label=r"Bach (Thm. 2)  $2L^2$")
    ax.plot(x, lls, color="#595967", ls="-.", lw=1.55, label=r"LLS  $L^2$")
    ax.plot(x, quadratic, color=QUADRATIC, ls=":", lw=1.3, label=r"$B_d(L)$")
    ax.plot(x, gaussian, color=GAUSSIAN, ls="--", lw=1.25, label=r"$F(L)$")
    ax.plot(x, fixed, color=FIXED, lw=1.95, label=r"$B_*(L)$")
    ax.step(coordinates, witnesses, where="post", color=TEAL, lw=1.85,
            label=r"$Q_{\rm MR}(N)$  (OEIS)")
    ax.scatter(coordinates, witnesses, color=TEAL, s=18, zorder=5)

    # A genuine value of q can be absent from the record sequence Q.
    sample = 4498414682539051
    test = runpy.run_path(str(DIRECTORY.parent / "shared/bit_criterion.py"))["test_odd"]
    q, _, _ = test(sample)
    inputs = [n for n, _ in records]
    local = records[bisect_right(inputs, sample) - 1][1]
    at_limit = records[bisect_right(inputs, 2**64) - 1][1]
    assert (q, local, at_limit) == (19, 23, 37)
    x0, x64 = np.log(float(sample)), 64*np.log(2)
    ax.plot([x0, x0], [q, local], color=QUADRATIC, lw=1.0, zorder=4)
    ax.scatter([x0], [q], marker="D", facecolors="white", edgecolors=QUADRATIC,
               s=22, linewidths=1.2, zorder=6)
    ax.annotate(r"$Q_{\rm MR}(n_0)=23$", (x0, local), xytext=(0, 6),
                textcoords="offset points", ha="center", va="bottom",
                color=TEAL, fontsize=9)
    ax.annotate(r"$q_{\rm MR}(n_0)=19$", (x0, q), xytext=(x0-2.7, 6.6),
                arrowprops=dict(arrowstyle="-", shrinkB=4, color=QUADRATIC, lw=0.85),
                ha="center", va="center", color=QUADRATIC, fontsize=9)
    ax.scatter([x64], [at_limit], marker="s", facecolors="white", edgecolors=TEAL,
               s=23, linewidths=1.3, zorder=6)
    ax.annotate(r"$Q_{\rm MR}(2^{64})=37$", (x64, at_limit), xytext=(49.5, 12.7),
                arrowprops=dict(arrowstyle="-", shrinkB=4, color=TEAL, lw=0.85),
                ha="center", va="center", color=TEAL, fontsize=9)
    ax.set(yscale="log", xlabel=r"$L=\ln N$", ylabel="Prime base",
           xlim=(coordinates[0] - 0.7, coordinates[-1] + 1.3), ylim=(1.55, 8600))
    ticks = [2, 5, 10, 20, 50, 100, 200, 500, 1000, 2000, 5000]
    ax.set_yticks(ticks, labels=[str(tick) for tick in ticks])
    ax.set_axisbelow(True)
    ax.grid(axis="y", color="#e0e5e9", linewidth=0.7)
    ax.spines[["top", "right"]].set_visible(False)
    ax.legend(loc="lower left", bbox_to_anchor=(0, 1, 1, 0.1), mode="expand",
              frameon=False, borderaxespad=0, ncol=3, fontsize=10.2)
    save_figure(fig, output, "oeis_mr_bounds")


if __name__ == "__main__":
    main()
