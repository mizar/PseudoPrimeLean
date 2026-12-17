/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortUniformCell
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortFirstBand
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBandScores

/-! # Two residual spectral comparisons in the first band -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem gap_800 (hrh : RiemannHypothesis)
    (h : BandAux lowRow25.mainTest 70.18113 70.24533 800 0.1284) :
    UniformCell 70.18113 70.24533 := by
  have hx : (↑(800 : ℕ) : ℝ) ≤ fixedShortCutoff 70.18113 := by
    have h := fixedShort_at_rat (a := 7018113 / 100000) (m := 800) (by norm_num only)
      4 (by decide +kernel)
    norm_num only at h ⊢
    exact h
  refine BandAux.uniform (C := 0.1284) (m := 800) ?_ (by norm_num only) (by norm_num only) hx
    (low_25_bound_3 hrh ?_) first_band_spectrum (by norm_num only)
  · exact h
  · rw [low_25_score_800]
    norm_num only

private theorem step_809 (hrh : RiemannHypothesis) :
    UniformCell 70.24533 70.32 := by
  have hx : (↑(809 : ℕ) : ℝ) ≤ fixedShortCutoff 70.24533 := by
    have h := fixedShort_at_rat (a := 7024533 / 100000) (m := 809) (by norm_num only)
      4 (by decide +kernel)
    norm_num only at h ⊢
    exact h
  refine UniformCell.of_score (by norm_num only) hx (low_25_bound_3 hrh ?_)
  rw [low_25_score_809]
  norm_num only

private theorem step_811 (hrh : RiemannHypothesis) :
    UniformCell 70.32 70.6733 := by
  have hx : (↑(811 : ℕ) : ℝ) ≤ fixedShortCutoff 70.32 := by
    have h := fixedShort_at_rat (a := 7032000 / 100000) (m := 811) (by norm_num only)
      4 (by decide +kernel)
    norm_num only at h ⊢
    exact h
  refine UniformCell.of_score (by norm_num only) hx (low_25_bound_3 hrh ?_)
  rw [low_25_score_811]
  norm_num only

private theorem gap_811 (hrh : RiemannHypothesis)
    (h : BandAux lowRow25.mainTest 70.6733 70.67381 811 0.00102) :
    UniformCell 70.6733 70.67381 := by
  have hx : (↑(811 : ℕ) : ℝ) ≤ fixedShortCutoff 70.6733 := by
    have h := fixedShort_at_rat (a := 7067330 / 100000) (m := 811) (by norm_num only)
      4 (by decide +kernel)
    norm_num only at h ⊢
    exact h
  refine BandAux.uniform (C := 0.00102) (m := 811) ?_ (by norm_num only) (by norm_num only) hx
    (low_25_bound_3 hrh ?_) first_band_spectrum (by norm_num only)
  · exact h
  · rw [low_25_score_811]
    norm_num only

private theorem step_821 (hrh : RiemannHypothesis) :
    UniformCell 70.67381 70.8 := by
  have hx : (↑(821 : ℕ) : ℝ) ≤ fixedShortCutoff 70.67381 := by
    have h := fixedShort_at_rat (a := 7067381 / 100000) (m := 821) (by norm_num only)
      4 (by decide +kernel)
    norm_num only at h ⊢
    exact h
  refine UniformCell.of_score (by norm_num only) hx (low_25_bound_3 hrh ?_)
  rw [low_25_score_821]
  norm_num only

private theorem step_823 (hrh : RiemannHypothesis) :
    UniformCell 70.8 71 := by
  have hx : (↑(823 : ℕ) : ℝ) ≤ fixedShortCutoff 70.8 := by
    have h := fixedShort_at_rat (a := 7080000 / 100000) (m := 823) (by norm_num only)
      4 (by decide +kernel)
    norm_num only at h ⊢
    exact h
  refine UniformCell.of_score (by norm_num only) hx (low_25_bound_3 hrh ?_)
  rw [low_25_score_823]
  norm_num only

private theorem step_829 (hrh : RiemannHypothesis) :
    UniformCell 71 71.4 := by
  have hx : (↑(829 : ℕ) : ℝ) ≤ fixedShortCutoff 71 := by
    have h := fixedShort_at_rat (a := 7100000 / 100000) (m := 829) (by norm_num only)
      4 (by decide +kernel)
    norm_num only at h ⊢
    exact h
  refine UniformCell.of_score (by norm_num only) hx (low_25_bound_3 hrh ?_)
  rw [low_25_score_829]
  norm_num only

private theorem step_839 (hrh : RiemannHypothesis) :
    UniformCell 71.4 71.81 := by
  have hx : (↑(839 : ℕ) : ℝ) ≤ fixedShortCutoff 71.4 := by
    have h := fixedShort_at_rat (a := 7140000 / 100000) (m := 839) (by norm_num only)
      4 (by decide +kernel)
    norm_num only at h ⊢
    exact h
  refine UniformCell.of_score (by norm_num only) hx (low_25_bound_3 hrh ?_)
  rw [low_25_score_839]
  norm_num only

private theorem step_853 (hrh : RiemannHypothesis) :
    UniformCell 71.81 72.02 := by
  have hx : (↑(853 : ℕ) : ℝ) ≤ fixedShortCutoff 71.81 := by
    have h := fixedShort_at_rat (a := 7181000 / 100000) (m := 853) (by norm_num only)
      4 (by decide +kernel)
    norm_num only at h ⊢
    exact h
  refine UniformCell.of_score (by norm_num only) hx (low_25_bound_3 hrh ?_)
  rw [low_25_score_853]
  norm_num only

private theorem step_859 (hrh : RiemannHypothesis) :
    UniformCell 72.02 72.2 := by
  have hx : (↑(859 : ℕ) : ℝ) ≤ fixedShortCutoff 72.02 := by
    have h := fixedShort_at_rat (a := 7202000 / 100000) (m := 859) (by norm_num only)
      4 (by decide +kernel)
    norm_num only at h ⊢
    exact h
  refine UniformCell.of_score (by norm_num only) hx (low_25_bound_3 hrh ?_)
  rw [low_25_score_859]
  norm_num only

private theorem step_863 (hrh : RiemannHypothesis) :
    UniformCell 72.2 72.7 := by
  have hx : (↑(863 : ℕ) : ℝ) ≤ fixedShortCutoff 72.2 := by
    have h := fixedShort_at_rat (a := 7220000 / 100000) (m := 863) (by norm_num only)
      4 (by decide +kernel)
    norm_num only at h ⊢
    exact h
  refine UniformCell.of_score (by norm_num only) hx (low_25_bound_3 hrh ?_)
  rw [low_25_score_863]
  norm_num only

private theorem step_877 (hrh : RiemannHypothesis) :
    UniformCell 72.7 72.9 := by
  have hx : (↑(877 : ℕ) : ℝ) ≤ fixedShortCutoff 72.7 := by
    have h := fixedShort_at_rat (a := 7270000 / 100000) (m := 877) (by norm_num only)
      4 (by decide +kernel)
    norm_num only at h ⊢
    exact h
  refine UniformCell.of_score (by norm_num only) hx (low_25_bound_3 hrh ?_)
  rw [low_25_score_877]
  norm_num only

private theorem step_881 (hrh : RiemannHypothesis) :
    UniformCell 72.9 73.194 := by
  have hx : (↑(881 : ℕ) : ℝ) ≤ fixedShortCutoff 72.9 := by
    have h := fixedShort_at_rat (a := 7290000 / 100000) (m := 881) (by norm_num only)
      4 (by decide +kernel)
    norm_num only at h ⊢
    exact h
  refine UniformCell.of_score (by norm_num only) hx (low_25_bound_3 hrh ?_)
  rw [low_25_score_881]
  norm_num only

/-- Within the first exceptional interval, the exact corrected cutoff
leaves two spectral comparisons. The other eleven pieces have strictly
positive triple margins. The nonuniform tests cover the entire interval. -/
theorem fixedShort_two_gaps (hrh : RiemannHypothesis)
    (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis)
    (h1 : BandAux lowRow25.mainTest 70.18113 70.24533 800 0.1284)
    (h2 : BandAux lowRow25.mainTest 70.6733 70.67381 811 0.00102) :
    LowInterval 24.5 73.194 := by
  have h := gap_800 hrh h1
  have h := h.join (step_809 hrh)
  have h := h.join (step_811 hrh)
  have h := h.join (gap_811 hrh h2)
  have h := h.join (step_821 hrh)
  have h := h.join (step_823 hrh)
  have h := h.join (step_829 hrh)
  have h := h.join (step_839 hrh)
  have h := h.join (step_853 hrh)
  have h := h.join (step_859 hrh)
  have h := h.join (step_863 hrh)
  have h := h.join (step_877 hrh)
  have h := h.join (step_881 hrh)
  exact fixedShort_first_band hrh fun n hn ho hl hu ht ↦ h n hn ho hl hu ht hg

end PseudoPrime.PrimeTestBounds.MillerRabin
