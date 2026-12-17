#!/usr/bin/env python3
"""Draw the current Miller-Rabin pointwise and cumulative witness bounds.

Compare the finite-prefix and refined quadratic envelope with FixedShort.
Both bounds are nondecreasing before normalization, so their minimum also
bounds the cumulative maximum. The coordinates use L = ln(n) and are numerical.
"""

from __future__ import annotations

import argparse
import csv
import math
from pathlib import Path

import matplotlib.pyplot as plt
import numpy as np
from matplotlib.ticker import FixedLocator, FuncFormatter, NullLocator

from plot_qne1_comparison import DATA_DIR, ROOT, power_ticks
from mr_prefix_profile import ENDPOINTS, QUARTER_END, prefix_coefficient


QUADRATIC_COEFFICIENT = 9090 / 33659
PREFIX_ENDS = np.array([
    24.5, 24.89, 27.4, 27.588, 30.68, 34.6, 36.28, 46.6, 70, 99, 138, 197, 283,
    342.4, 423.4, 522, 546.5, 558.7, 560,
])
PREFIX_COEFFICIENTS = np.array([
    .16, .165, .17, .175, .18, .195, .205, .21, .215, .22, .225, .23, .235,
    .24, .245, .249, .2495, .2499, .24995, .25,
])


def gaussian_upper(L: np.ndarray) -> np.ndarray:
    """Active term of the Gaussian criterion for L > 663."""
    return QUADRATIC_COEFFICIENT * L**2 - (53 / 4) * L * np.exp(-(L / 11000)**2)


def fixed_short_upper(L: np.ndarray) -> np.ndarray:
    """FixedShort prime-base cutoff for positive logarithmic heights."""
    coefficient = 0.2713 - (2.888 / L) * np.log1p(L / 5.569)
    return np.maximum(2.0, L**2 * np.maximum(0.16, coefficient))


def prefix_upper(L: np.ndarray) -> np.ndarray:
    """Use the smallest covering prefix, including the refined quadratic cutoffs."""
    coefficients = PREFIX_COEFFICIENTS[np.searchsorted(PREFIX_ENDS, L, side="left")]
    analytic = np.where(L <= QUARTER_END, coefficients, prefix_coefficient(L)) * L**2
    return np.where(L < math.log(2047), 2.0,
                    np.where(L < math.log(3000), 3.0, analytic))


def pointwise_upper(L: np.ndarray) -> np.ndarray:
    """Tighten the prefix envelope using the all-range logarithmic cutoff."""
    return np.minimum(prefix_upper(L), fixed_short_upper(L))


def load_records() -> tuple[list[int], list[int]]:
    """Load and independently check each recorded least rejecting prime."""
    with (DATA_DIR / "mr_records.csv").open(encoding="utf-8", newline="") as stream:
        records = list(csv.DictReader(stream))
    ns = [int(row["n"]) for row in records]
    ps = [int(row["witness"]) for row in records]
    assert len(records) == 11 and ps[-1] == 43
    assert all(a < b for a, b in zip(ns, ns[1:]))
    assert all(a < b for a, b in zip(ps, ps[1:]))
    assert np.all(np.asarray(ps) <= pointwise_upper(np.log(np.asarray(ns, dtype=float))))
    for n, p in zip(ns, ps):
        d, s = n - 1, 0
        while d % 2 == 0:
            d //= 2
            s += 1

        def passes(a: int) -> bool:
            value = pow(a, d, n)
            if value in (1, n - 1):
                return True
            for _ in range(1, s):
                value = value * value % n
                if value == n - 1:
                    return True
            return False

        primes = [a for a in range(2, p + 1)
                  if all(a % b for b in range(2, math.isqrt(a) + 1))]
        assert primes[-1] == p and not passes(p)
        assert all(passes(a) for a in primes[:-1])
    return ns, ps


def samples(lower: float, upper: float, count: int) -> np.ndarray:
    """Include both sides of every discontinuity inside the plotted interval."""
    switches = np.r_[math.log(2047), math.log(3000), PREFIX_ENDS, 663, QUARTER_END, ENDPOINTS]
    points = np.unique(np.concatenate((np.geomspace(lower, upper, count), switches,
                                      np.nextafter(switches, -np.inf),
                                      np.nextafter(switches, np.inf), [lower, upper])))
    return points[(lower <= points) & (points <= upper)]


def save_figure(fig: plt.Figure, stem: Path) -> None:
    fig.savefig(stem.with_suffix(".svg"), metadata={"Date": None})
    svg = stem.with_suffix(".svg")
    svg.write_text("\n".join(line.rstrip() for line in svg.read_text(encoding="utf-8").splitlines())
                   + "\n", encoding="utf-8")
    fig.savefig(stem.with_suffix(".png"), dpi=180)
    plt.close(fig)


def plot_reference_bounds(
    ax: plt.Axes, x: np.ndarray, L: np.ndarray, *, normalized: bool = False
) -> None:
    """Show both inputs to the envelope alongside the older reference curves."""
    scale = L**2 if normalized else np.ones_like(L)
    ax.plot(x, prefix_upper(L) / scale, color="#778395", linewidth=1.4,
            label=r"Piecewise $H(L)/L^2$" if normalized else r"Piecewise $U_{\mathrm{new}}(n)$",
            zorder=2)
    ax.plot(x, fixed_short_upper(L) / scale, color="#18733c", linestyle=(0, (5, 3)),
            linewidth=1.6, label=r"FixedShort $B_*(L)/L^2$" if normalized else r"FixedShort $B_*(L)$",
            zorder=4)
    gaussian = L >= 663
    ax.plot(x[gaussian], gaussian_upper(L[gaussian]) / scale[gaussian],
            color="#135c72", linestyle="--", linewidth=1.3, label="Gaussian bound")
    quadratic_label = (r"$9090/33659$" if normalized
                       else r"$\max\{2,\frac{9090}{33659}L^2\}$")
    quarter_label = (rf"$1/4$, $L\leq{QUARTER_END:.5f}$" if normalized
                     else rf"$\max\{{2,\frac{{1}}{{4}}L^2\}}$, $L\leq{QUARTER_END:.5f}$")
    ax.plot(x, np.maximum(2.0, QUADRATIC_COEFFICIENT * L**2) / scale,
            color="#333333", linestyle=":", linewidth=1.7, zorder=4,
            label=quadratic_label)
    quarter = L <= QUARTER_END
    ax.plot(x[quarter], np.maximum(2.0, .25 * L[quarter]**2) / scale[quarter],
            color="#8d48a3", linestyle="-.", linewidth=1.3, zorder=5,
            label=quarter_label)


def plot_cumulative(output_dir: Path) -> None:
    L = samples(math.log(3000), 1e15, 6000)
    cumulative = pointwise_upper(L)
    assert np.all(np.diff(cumulative) >= -1e-13 * cumulative[1:])
    fig, ax = plt.subplots(figsize=(10, 5.5))
    ax.semilogx(L, cumulative / L**2, color="#d55e00", linewidth=3, zorder=3,
                label=r"$\min(H(L), B_*(L))/L^2$")
    plot_reference_bounds(ax, L, L, normalized=True)
    ax.set(xlabel=r"$L=\ln N$", ylabel=r"Upper bound divided by $L^2$",
           title="Cumulative bounds across logarithmic scales")
    ax.set_xlim(math.log(3000), 1e15)
    ax.grid(color="#e1e5e9", linewidth=.6)
    ax.legend(loc="lower right", fontsize=8)
    fig.tight_layout()
    save_figure(fig, output_dir / "mr_cumulative_high_comparison")


def plot_pointwise(output_dir: Path, max_power: int) -> None:
    ns, ps = load_records()
    record_L = np.log(np.asarray(ns, dtype=float))
    Lmax = max_power * math.log(10)
    L = samples(math.log(9), Lmax, 10000)
    upper = pointwise_upper(L)
    fig, ax = plt.subplots(figsize=(12, 8))
    fig.subplots_adjust(left=.09, right=.95, top=.87, bottom=.13)
    ax.plot(np.log(L), upper, color="#d55e00", linewidth=3,
            label=r"$\min(U_{\mathrm{new}}(n), B_*(L))$", zorder=3)
    plot_reference_bounds(ax, np.log(L), L)
    ax.step(np.log(record_L), ps, where="post", color="#007f80", linewidth=2, zorder=5)
    ax.scatter(np.log(record_L), ps, s=27, color="#007f80", zorder=7,
               label=r"Record points $Q_{\mathrm{MR}}(N)$ (OEIS A006945; prime bases 2, 3, 5, …)")
    ax.set_yscale("log")
    ax.set_xlim(math.log(math.log(9)), math.log(Lmax))
    ax.set_ylim(1, max(1e4, 1.1 * float(np.max(upper))))
    powers = [2**k for k in range(14) if 2**k <= max_power / 1.4] + [max_power]
    power_ticks(ax, powers)
    ax.set_xlabel(r"Odd composite integer $n$ / upper bound $N$", labelpad=10)
    ax.set_ylabel("Least prime witness / upper bound")
    ax.grid(which="major", color="#d8dde3", linewidth=.7)
    bits = [k for k in [64, 80, 128] if k * math.log(2) <= Lmax]
    positions = [math.log(k * math.log(2)) for k in bits]
    for position in positions:
        ax.axvline(position, color="#7e91ac", linestyle="--", linewidth=.9, zorder=1)
    top = ax.secondary_xaxis("top")
    top.set_xticks(positions, [rf"$2^{{{k}}}$" for k in bits])
    top.tick_params(axis="x", colors="#536780", labelsize=10, pad=5)
    ax.legend(loc="upper left", framealpha=.97, fontsize=9)
    ax.set_title("Miller–Rabin: least-prime witness bounds", pad=46)
    inset = ax.inset_axes([.06, .445, .30, .245])
    inset_L = samples(math.log(3000), QUARTER_END, 2000)
    inset.semilogx(inset_L, pointwise_upper(inset_L) / inset_L**2,
                  color="#d55e00", linewidth=3, zorder=3)
    plot_reference_bounds(inset, inset_L, inset_L, normalized=True)
    inset.set_xlim(math.log(3000), QUARTER_END)
    inset.set_ylim(.15, .278)
    inset.yaxis.set_major_locator(FixedLocator([.16, .20, .24, .27]))
    inset.xaxis.set_major_locator(FixedLocator([10, 30, 100, 300, QUARTER_END]))
    inset.xaxis.set_major_formatter(
        FuncFormatter(lambda x, _: f"{x:.5f}" if x == QUARTER_END else f"{x:g}")
    )
    inset.xaxis.set_minor_locator(NullLocator())
    inset.tick_params(labelsize=9)
    inset.set_title(r"Bounds divided by $L^2$ vs. $L=\ln n$", fontsize=10)
    inset.grid(color="#e1e5e9", linewidth=.6)
    inset.set_facecolor("#fafbfd")
    save_figure(fig, output_dir / "mr_upper_bound_comparison")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output-dir", type=Path, default=ROOT / "doc/figures")
    parser.add_argument("--max-power", type=int, default=320)
    args = parser.parse_args()
    if not 1 <= args.max_power <= 8192:
        parser.error("--max-power must be between 1 and 8192")
    args.output_dir.mkdir(parents=True, exist_ok=True)
    plt.rcParams.update({"font.size": 11, "svg.hashsalt": "mr-comparison",
                         "axes.spines.top": False, "axes.spines.right": False})
    plot_pointwise(args.output_dir, args.max_power)
    plot_cumulative(args.output_dir)
    print(f"Wrote Miller-Rabin comparison figures to {args.output_dir}")


if __name__ == "__main__":
    main()
