#!/usr/bin/env python3
"""Draw the current Miller-Rabin pointwise and cumulative witness bounds.

The curve combines the small-input, quarter-square and Gaussian bounds.
It is nondecreasing before normalization, so it also bounds the cumulative
maximum. The coordinates use L = ln(n) and are numerical.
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


QUADRATIC_COEFFICIENT = 9090 / 33659
QUARTER_END = 663.0


def gaussian_upper(L: np.ndarray) -> np.ndarray:
    """Active term of the Gaussian criterion for L > 663."""
    return QUADRATIC_COEFFICIENT * L**2 - (53 / 4) * L * np.exp(-(L / 11000)**2)


def pointwise_upper(L: np.ndarray) -> np.ndarray:
    """Use the finite bounds, then the quarter-square and Gaussian cutoffs."""
    analytic = np.where(L <= QUARTER_END, .25 * L**2, gaussian_upper(L))
    return np.where(L < math.log(2047), 2.0,
                    np.where(L < math.log(3000), 3.0, analytic))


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
    switches = np.array([math.log(2047), math.log(3000), QUARTER_END])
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
    """Draw the two certified quadratic bounds on the selected axis."""
    scale = L**2 if normalized else np.ones_like(L)
    ax.plot(x, np.maximum(2.0, QUADRATIC_COEFFICIENT * L**2) / scale,
            color="#333333", linestyle=":", linewidth=1.7, zorder=4,
            label=r"$\max\{2,\frac{9090}{33659}L^2\}$")
    quarter = L <= QUARTER_END
    ax.plot(x[quarter], np.maximum(2.0, .25 * L[quarter]**2) / scale[quarter],
            color="#8d48a3", linestyle="-.", linewidth=1.3, zorder=5,
            label=r"$\max\{2,\frac{1}{4}L^2\}$, $L\leq663$")


def plot_cumulative(output_dir: Path) -> None:
    L = samples(math.log(3000), 1e15, 6000)
    cumulative = pointwise_upper(L)
    assert np.all(np.diff(cumulative) >= -1e-13 * cumulative[1:])
    fig, ax = plt.subplots(figsize=(10, 5.5))
    ax.semilogx(L, cumulative / L**2, color="#d55e00", linewidth=2.5,
                label=r"Cumulative bound $H(L)/L^2$")
    plot_reference_bounds(ax, L, L, normalized=True)
    ax.set(xlabel=r"$L=\ln N$", ylabel=r"Upper bound divided by $L^2$",
           title="Cumulative bounds at high scales")
    ax.set_xlim(math.log(3000), 1e15)
    ax.grid(color="#e1e5e9", linewidth=.6)
    ax.legend(loc="upper right", fontsize=8)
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
    ax.plot(np.log(L), upper, color="#d55e00", linewidth=2.5,
            label=r"Pointwise bound $U_{\mathrm{new}}(n)$", zorder=3)
    plot_reference_bounds(ax, np.log(L), L)
    ax.step(np.log(record_L), ps, where="post", color="#007f80", linewidth=2, zorder=5)
    ax.scatter(np.log(record_L), ps, s=27, color="#007f80", zorder=7,
               label=r"Record points $Q_{\mathrm{MR}}(N)$ (OEIS A006945; prime bases 2, 3, 5, …)")
    ax.set_yscale("log")
    ax.set_xlim(math.log(math.log(9)), math.log(Lmax))
    ax.set_ylim(1, max(1e4, 1.1 * float(np.max(upper))))
    powers = [2**k for k in range(14) if 2**k < max_power] + [max_power]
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
    ax.legend(loc="upper left", framealpha=.97, fontsize=10)
    ax.set_title("Miller–Rabin: least-prime witness bounds", pad=46)
    inset = ax.inset_axes([.06, .44, .32, .28])
    inset_L = samples(math.log(3000), 1e14, 10000)
    inset.plot(np.log(inset_L), pointwise_upper(inset_L) / inset_L**2,
               color="#d55e00", linewidth=2)
    plot_reference_bounds(inset, np.log(inset_L), inset_L, normalized=True)
    inset.set_yscale("log")
    inset.set_xlim(math.log(math.log(3000)), math.log(1e14))
    inset.set_ylim(.247, .276)
    inset.yaxis.set_major_locator(FixedLocator([.25, .26, QUADRATIC_COEFFICIENT]))
    inset.yaxis.set_major_formatter(FuncFormatter(lambda y, _: f"{y:.4f}"))
    inset.yaxis.set_minor_locator(NullLocator())
    ticks = [(math.log(k * math.log(10)), rf"$10^{{{k}}}$") for k in (4, 64)]
    ticks += [(k * math.log(10), rf"$e^{{10^{{{k}}}}}$") for k in (4, 6, 8, 10, 12, 14)]
    ticks.sort()
    inset.xaxis.set_major_locator(FixedLocator([position for position, _ in ticks]))
    inset.xaxis.set_major_formatter(FuncFormatter(
        lambda x, _: next((label for position, label in ticks if np.isclose(x, position)), "")))
    inset.xaxis.set_minor_locator(NullLocator())
    inset.tick_params(labelsize=9)
    inset.set_title(r"Detail: $U_{\mathrm{new}}(n)/(\ln n)^2$", fontsize=10)
    inset.grid(color="#e1e5e9", linewidth=.6)
    for position in [math.log(k * math.log(2)) for k in [64, 80, 128]]:
        inset.axvline(position, color="#7e91ac", linestyle="--", linewidth=.8, zorder=1)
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
