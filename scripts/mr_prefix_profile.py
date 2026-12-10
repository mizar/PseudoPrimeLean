"""Read the Lean-certified finite Miller–Rabin coefficient profiles for plotting."""

from fractions import Fraction
from pathlib import Path
import re

import numpy as np


ROOT = Path(__file__).resolve().parents[1]
MR = ROOT / "PseudoPrime/PrimeTestBounds/MillerRabin"


def vector(source, name, count):
    match = re.search(rf"\bdef {name}\b[^!]+!\[([^\]]+)\]", source)
    if not match:
        raise ValueError(f"Missing Lean vector {name}")
    values = [Fraction(value.strip()) for value in match[1].split(",")]
    if len(values) != count:
        raise ValueError(f"Expected {count} entries in {name}")
    return values


def certified_prefixes():
    """Return exact (endpoint, coefficient) pairs and the half-line coefficient."""
    steps = (MR / "CoefficientSteps.lean").read_text(encoding="utf-8")
    refinement = (MR / "CoefficientRefinement.lean").read_text(encoding="utf-8")
    quarter_and_steps = vector(steps, "mrStepEndpoint", 21)
    prefixes = [(upper, Fraction(250 + i, 1000)) for i, upper in enumerate(quarter_and_steps)]
    compressed = (MR / "GaussianCompressedCutoff.lean").read_text(encoding="utf-8")
    rows = re.findall(r"⟨(\d+), (\d+), (\d+), (\d+), (\d+), (\d+),\s*\n\s*\[", compressed)
    if len(rows) != 166:
        raise ValueError("Expected 166 compressed Gaussian cells")
    for _, _, un, ud, sn, sd in (map(int, row) for row in rows):
        upper = Fraction(un, ud)
        if upper > quarter_and_steps[0]:
            prefixes.append((upper, Fraction(sn, 2 * sd) ** 2))
    knots = vector(refinement, "affineKnot", 48)
    for upper in knots[1:]:
        intercept = Fraction(123, 10) if upper <= 8000 else Fraction(8)
        prefixes.append((upper, (Fraction(519674, 1000000) - intercept / upper) ** 2))
    coverage = refinement.split("public theorem exists_mr_prefix_lt_gaussian", 1)[1]
    endings = re.findall(r"refine ⟨([0-9. /]+), ([0-9]+),", coverage)
    if len(endings) != 5:
        raise ValueError("Expected five explicit middle and spline endpoints")
    prefixes.extend((Fraction(u), Fraction(c.strip())) for c, u in endings)
    global_match = re.search(r"refine ⟨([0-9.]+), U,", coverage)
    if not global_match:
        raise ValueError("Missing global coefficient in the Lean coverage theorem")
    return prefixes, Fraction(global_match[1])


PREFIXES, GLOBAL_COEFFICIENT = certified_prefixes()
QUARTER_END = float(min(u for u, c in PREFIXES if c == Fraction(1, 4)))
ends = sorted({u for u, _ in PREFIXES})
coefficients = np.asarray(
    [min(float(c) for upper, c in PREFIXES if upper == u) for u in ends] + [float(GLOBAL_COEFFICIENT)]
)
ENDPOINTS = np.asarray(ends, dtype=float)
COEFFICIENTS = np.minimum.accumulate(coefficients[::-1])[::-1]


def prefix_coefficient(log_inputs):
    """Take the smallest certified coefficient whose inclusive endpoint covers L."""
    indices = np.searchsorted(ENDPOINTS, log_inputs, side="left")
    return COEFFICIENTS[indices]


def step_plot_data(left, right):
    """Return matplotlib stairs coordinates, including both sides of each join."""
    interior = ENDPOINTS[(left < ENDPOINTS) & (ENDPOINTS < right)]
    edges = np.r_[left, interior, right]
    return prefix_coefficient(edges[1:]), edges
