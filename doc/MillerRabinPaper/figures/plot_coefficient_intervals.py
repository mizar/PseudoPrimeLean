"""Compare the logarithmic and reported endpoints at the 111 tabulated coefficients."""

from plot_gaussian_bounds import (
    BOUNDS, COEFFICIENTS, DIRECTORY, FIXED, LOG_LIMITS, ORANGE, REPORT, REPORTED_LIMITS,
    plt, save_figure,
)


def panel(ax, rows, ticks, levels, limits, title):
    """Show the tabulated points only. A line between two coefficients is not a bound."""
    x = COEFFICIENTS[rows]
    size = 3.4 if len(x) > 50 else 4.8
    for values, label, color, marker, fill in (
        (LOG_LIMITS, r"$U_{\rm f}$  logarithmic", FIXED, "o", "none"),
        (REPORTED_LIMITS, r"$U_{\rm w}$  reported", REPORT, "^", REPORT),
    ):
        ax.plot(x, values[rows], marker=marker, ls="none", color=color,
                markerfacecolor=fill, markersize=size, markeredgewidth=0.85, label=label)
    ax.set_yscale("log")
    ax.set(xlim=(x[0] - 0.0013, x[-1] + 0.0013), ylim=limits, ylabel=r"Endpoint $U$",
           title=title)
    ax.set_xticks(ticks, labels=[f"{v:.3f}" for v in ticks])
    ax.set_yticks(levels, labels=[f"{v:,}" for v in levels])
    ax.minorticks_off()
    ax.spines[["right", "top"]].set_visible(False)
    ax.set_axisbelow(True)
    ax.grid(axis="y", color="#e1e6eb", linewidth=0.7)
    ax.tick_params(labelsize=9)


def main(output=DIRECTORY):
    fig, (low, high) = plt.subplots(2, 1, figsize=(6.6, 5.65), layout="constrained")
    panel(low, slice(0, 90), [0.16, 0.175, 0.190, 0.205, 0.220, 0.235, 0.249],
          [70, 100, 200, 400, 700], (55, 860), "(a) 90 coefficients from 0.160 to 0.249")
    low.legend(loc="upper left", frameon=False, fontsize=9, handlelength=1.2,
               borderaxespad=0.3, markerscale=1.55)
    panel(high, slice(90, None), [0.250, 0.254, 0.258, 0.262, 0.266, 0.270],
          [600, 2000, 10000, 50000, 200000, 500000], (480, 750000),
          "(b) 21 coefficients from 0.250 to 0.270")
    high.set_xlabel(r"Coefficient $c$")
    end = float(BOUNDS["ConditionalFiniteLimit"])
    high.plot([0.27], [end], marker="D", color=ORANGE, ms=4.2)
    high.annotate(f"Büthe  {end:,.0f}", xy=(0.27, end), xytext=(-37, -6),
                  textcoords="offset points", ha="right", va="center", fontsize=9,
                  color=ORANGE, arrowprops=dict(color=ORANGE, lw=0.75, arrowstyle="-"))
    save_figure(fig, output, "coefficient_intervals")


if __name__ == "__main__":
    main()
