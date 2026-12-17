/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBandBoxes
import all PseudoPrime.PrimeTestBounds.MillerRabin.StaircaseCorrelation

/-! # A real square for the main spectrum on the two exceptional rows -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The centered real transform of a symmetric low staircase. Twice
the cosine integral on each right cell accounts for the mirrored left
cell after removal of the phase at the midpoint 8. -/
noncomputable def bandCosine (z : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑ i ∈ Finset.range 800,
    2 * z (800 + i) * ∫ x in (i : ℝ) / 100..i / 100 + 1 / 100, Real.cos (x * t)

/-- Symmetry at 8 makes the complex staircase transform a phase
times a real sum. The identity also holds at frequency zero. -/
theorem band_staircase {z : ℕ → ℝ} (hz : ∀ i < 800, z (799 - i) = z (800 + i)) (t : ℝ) :
    splineAngularFourier (gridStaircase 1600 (1 / 100) z) t =
      Complex.exp ((-(8 * t) : ℝ) * Complex.I) * (bandCosine z t : ℂ) := by
  rw [grid_staircase_fourier_sum, show 1600 = (800 : ℕ) + 800 by decide, Finset.sum_range_add, ←
    Finset.sum_range_reflect _ 800, ← Finset.sum_add_distrib, bandCosine, Complex.ofReal_sum,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have h := Finset.mem_range.mp hi
  have hl : ((↑(800 - 1 - i : ℕ) : ℝ) * (1 / 100)) = 8 - (i / 100 + 1 / 100) := by
    rw [Nat.cast_sub (show i ≤ 800 - 1 from Nat.le_of_lt_succ h), Nat.cast_sub (by decide)]
    push_cast
    ring
  have hr : (↑(800 + i : ℕ) : ℝ) * (1 / 100) = 8 + i / 100 := by
    push_cast
    ring
  rw [hl, hr, show 800 - 1 = (799 : ℕ) by decide, hz i h]
  exact band_box_pair _ _ _

/-- At every frequency the transform of the normalized main test
is the square of the centered real sum divided by the grid energy.
In particular any sign change of the real sum gives a spectral zero. -/
theorem ShortRow.Valid.band_square {w : ShortRow} (hw : w.Valid) (hl : w.s * w.n = 1600)
    (hz : ∀ i < 800, w.fine (799 - i) = w.fine (800 + i)) (t : ℝ) :
    (splineAngularFourier w.mainTest t).re = bandCosine w.fine t ^ 2 / (1 / 100 * w.W) := by
  rw [ShortRow.mainTest, grid_correlation_fourier (by norm_num only), hw.energy, hl,
    band_staircase hz, Complex.ofReal_re, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]

end PseudoPrime.PrimeTestBounds.MillerRabin
