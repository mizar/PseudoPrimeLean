/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBand
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLowBeforeBand

/-! # The main autocorrelation test on an exceptional interval -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

namespace ShortRow

/-- The symmetric extension of the row test used by the explicit formula. -/
noncomputable def mainTest (a : ShortRow) : ℝ → ℝ :=
  gridCorrelation (a.s * a.n) (1 / 100) a.fine

/-- A triple comparison with budget D bounds the zero mass by 2L-D.
The main test remains fixed, so its spectrum can be used to exclude gaps. -/
theorem LowBound.band {a : ShortRow} {m : ℕ} {D : ℝ} (h : a.LowBound 3 m D) (L : ℝ) :
    BandTest a.mainTest L m (2 * L - D) := by
  obtain ⟨ha, hl, hr, v, T, hv, ht, hm⟩ := h
  obtain ⟨he, hc, hs, h0, hn, R, K, hR, hK, hF, _⟩ := ha.low_test hl
  refine ⟨he, hc, hs, R, K, _, hR, hn, hK, hF, ?_⟩
  have hg : compactEvenGamma a.mainTest ≤ (a.G : ℝ) / a.W :=
    (le_div_iff₀ (Nat.cast_pos.mpr ha.positive : (0 : ℝ) < a.W)).mpr
      (by
        rw [mul_comm]; exact ha.gamma)
  have hm' := hm.trans_le (ha.low_mass hl hr hv ht)
  rw [Nat.cast_ofNat, trace_mass_three] at hm'
  unfold mainTest at hg ⊢
  rw [h0]
  linarith only [hg, hm']

end ShortRow

/-- At cutoff 800 the last ordinary comparison supplies the main test
on the first band. Its upper bound grows with slope two from 70.18113. -/
theorem first_band_main (hrh : RiemannHypothesis) (L : ℝ) :
    BandTest lowRow25.mainTest L 800 (2 * L - 2 * 70.18113) := by
  have h : lowRow25.LowBound 3 800 (2 * 70.18113) := by
    apply low_25_bound_3 hrh
    rw [low_25_score_800]
    norm_num only
  exact h.band L

end PseudoPrime.PrimeTestBounds.MillerRabin
