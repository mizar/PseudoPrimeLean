/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMassCover
public import PseudoPrime.PrimeTestBounds.MillerRabin.StaircaseCorrelation

/-! # Signed autocorrelations for FixedShort cells -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- For a nonzero staircase, the Fourier transform of its normalized
autocorrelation is a squared norm divided by positive energy. The heights
may have either sign. -/
theorem grid_fourier_nonneg {N : ℕ} {h : ℝ} (hh : 0 < h) {c : ℕ → ℝ}
    (hc : 0 < ∑ i ∈ Finset.range N, c i ^ 2) (t : ℝ) :
    0 ≤ (splineAngularFourier (gridCorrelation N h c) t).re := by
  rw [grid_correlation_fourier hh, Complex.ofReal_re]
  exact div_nonneg (sq_nonneg _) (mul_pos hh hc).le

/-- A finite signed mass comparison for a real staircase implies the
uniform comparison at height L. The end of the support fixes the last term
and the autocorrelation supplies normalization and inverse-square decay. -/
theorem signedMassAbove_of_grid {L X h : ℝ} {N M : ℕ} {c : ℕ → ℝ} (hh : 0 < h)
    (hc : 0 < ∑ i ∈ Finset.range N, c i ^ 2) (hm : 0 < M) (hs : N * h ≤ Real.log M)
    (hb :
      2 * L + 3 * compactEvenGamma (gridCorrelation N h c) <
        signedPairMass (gridCorrelation N h c) X M) :
    SignedMassAbove L X := by
  obtain ⟨K, hk, hf⟩ := grid_correlation_fourier_decay hh hc
  refine
    ⟨gridCorrelation N h c, N * h, K, M, grid_correlation_even N h c,
      grid_correlation_continuous N h c, grid_correlation_compact hh c,
      grid_correlation_origin h hc, fun _ hx ↦ grid_correlation_zero hh c hx.le, ?_, hk, hf,
      grid_fourier_nonneg hh hc, hb⟩
  intro m h
  have ht := Real.log_le_log (Nat.cast_pos.mpr hm) (Nat.cast_le.mpr h)
  exact grid_correlation_zero hh c ((hs.trans ht).trans (le_abs_self _))

/-- A staircase verified at a single cutoff X and upper log height b
covers every input of the cell when X is admissible at a. The stored
certificate only needs the inequalities at the two endpoints. -/
theorem fixedShort_grid_cell {a b L X h : ℝ} {N M : ℕ} {c : ℕ → ℝ} (ha : 0 < a)
    (hx : X ≤ fixedShortCutoff a) (hh : 0 < h) (hc : 0 < ∑ i ∈ Finset.range N, c i ^ 2) (hm : 0 < M)
    (hs : N * h ≤ Real.log M)
    (hb :
      2 * b + 3 * compactEvenGamma (gridCorrelation N h c) <
        signedPairMass (gridCorrelation N h c) X M)
    (hl : a ≤ L) (hu : L ≤ b) : SignedMassAbove L (fixedShortCutoff L) := by
  exact (signedMassAbove_of_grid hh hc hm hs hb).cell ha hl hu hx

end PseudoPrime.PrimeTestBounds.MillerRabin
