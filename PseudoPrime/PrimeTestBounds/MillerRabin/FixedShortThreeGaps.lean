/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortUniformCell
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortSecondCenter
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLow34B
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLow34Tail

/-! # Uniform comparisons for the second exceptional interval -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem gap_1401 (hrh : RiemannHypothesis)
    (h : BandAux lowRow34.mainTest 88.67645 88.67777 1401 0.00264) :
    UniformCell 88.67645 88.67777 := by
  have hx : (↑(1401 : ℕ) : ℝ) ≤ fixedShortCutoff 88.67645 := by
    have h := fixedShort_at_rat (a := 8867645 / 100000) (m := 1401) (by norm_num only)
      4 (by decide +kernel)
    norm_num only at h ⊢
    exact h
  refine BandAux.uniform (C := 0.00264) (m := 1401) ?_ (by norm_num only)
    (by norm_num only) hx (low_34_budget_3 hrh ?_) second_band_spectrum (by norm_num only)
  · exact h
  · rw [low_34_score_1401]
    norm_num only

private theorem step_1409 (hrh : RiemannHypothesis) :
    UniformCell 88.67777 88.87414 := by
  have hx : (↑(1409 : ℕ) : ℝ) ≤ fixedShortCutoff 88.67777 := by
    have h := fixedShort_at_rat (a := 8867777 / 100000) (m := 1409) (by norm_num only)
      4 (by decide +kernel)
    norm_num only at h ⊢
    exact h
  refine UniformCell.of_score (by norm_num only) hx (low_34_budget_3 hrh ?_)
  rw [low_34_score_1409]
  norm_num only

private theorem gap_1409 (hrh : RiemannHypothesis)
    (h : BandAux lowRow34.mainTest 88.87414 89.05285 1409 0.35742) :
    UniformCell 88.87414 89.05285 := by
  have hx : (↑(1409 : ℕ) : ℝ) ≤ fixedShortCutoff 88.87414 := by
    have h := fixedShort_at_rat (a := 8887414 / 100000) (m := 1409) (by norm_num only)
      4 (by decide +kernel)
    norm_num only at h ⊢
    exact h
  refine BandAux.uniform (C := 0.35742) (m := 1409) ?_ (by norm_num only)
    (by norm_num only) hx (low_34_budget_3 hrh ?_) second_band_spectrum (by norm_num only)
  · exact h
  · rw [low_34_score_1409]
    norm_num only

private theorem step_1423 (hrh : RiemannHypothesis) :
    UniformCell 89.05285 89.06984 := by
  have hx : (↑(1423 : ℕ) : ℝ) ≤ fixedShortCutoff 89.05285 := by
    have h := fixedShort_at_rat (a := 8905285 / 100000) (m := 1423) (by norm_num only)
      4 (by decide +kernel)
    norm_num only at h ⊢
    exact h
  refine UniformCell.of_score (by norm_num only) hx (low_34_budget_3 hrh ?_)
  rw [low_34_score_1423]
  norm_num only

private theorem gap_1423 (hrh : RiemannHypothesis)
    (h : BandAux lowRow34.mainTest 89.06984 89.15966 1423 0.17964) :
    UniformCell 89.06984 89.15966 := by
  have hx : (↑(1423 : ℕ) : ℝ) ≤ fixedShortCutoff 89.06984 := by
    have h := fixedShort_at_rat (a := 8906984 / 100000) (m := 1423) (by norm_num only)
      4 (by decide +kernel)
    norm_num only at h ⊢
    exact h
  refine BandAux.uniform (C := 0.17964) (m := 1423) ?_ (by norm_num only)
    (by norm_num only) hx (low_34_budget_3 hrh ?_) second_band_spectrum (by norm_num only)
  · exact h
  · rw [low_34_score_1423]
    norm_num only

private theorem step_1427 (hrh : RiemannHypothesis) :
    UniformCell 89.15966 89.25 := by
  have hx : (↑(1427 : ℕ) : ℝ) ≤ fixedShortCutoff 89.15966 := by
    have h := fixedShort_at_rat (a := 8915966 / 100000) (m := 1427) (by norm_num only)
      4 (by decide +kernel)
    norm_num only at h ⊢
    exact h
  refine UniformCell.of_score (by norm_num only) hx (low_34_budget_3 hrh ?_)
  rw [low_34_score_1427]
  norm_num only

private theorem step_1429 (hrh : RiemannHypothesis) :
    UniformCell 89.25 89.4 := by
  have hx : (↑(1429 : ℕ) : ℝ) ≤ fixedShortCutoff 89.25 := by
    have h := fixedShort_at_rat (a := 8925000 / 100000) (m := 1429) (by norm_num only)
      4 (by decide +kernel)
    norm_num only at h ⊢
    exact h
  refine UniformCell.of_score (by norm_num only) hx (low_34_budget_3 hrh ?_)
  rw [low_34_score_1429]
  norm_num only

private theorem step_1433 (hrh : RiemannHypothesis) :
    UniformCell 89.4 89.6 := by
  have hx : (↑(1433 : ℕ) : ℝ) ≤ fixedShortCutoff 89.4 := by
    have h := fixedShort_at_rat (a := 8940000 / 100000) (m := 1433) (by norm_num only)
      4 (by decide +kernel)
    norm_num only at h ⊢
    exact h
  refine UniformCell.of_score (by norm_num only) hx (low_34_budget_3 hrh ?_)
  rw [low_34_score_1433]
  norm_num only

private theorem step_1439 (hrh : RiemannHypothesis) :
    UniformCell 89.6 89.8 := by
  have hx : (↑(1439 : ℕ) : ℝ) ≤ fixedShortCutoff 89.6 := by
    have h := fixedShort_at_rat (a := 8960000 / 100000) (m := 1439) (by norm_num only)
      4 (by decide +kernel)
    norm_num only at h ⊢
    exact h
  refine UniformCell.of_score (by norm_num only) hx (low_34_budget_3 hrh ?_)
  rw [low_34_score_1439]
  norm_num only

private theorem step_1447 (hrh : RiemannHypothesis) :
    UniformCell 89.8 89.892 := by
  have hx : (↑(1447 : ℕ) : ℝ) ≤ fixedShortCutoff 89.8 := by
    have h := fixedShort_at_rat (a := 8980000 / 100000) (m := 1447) (by norm_num only)
      4 (by decide +kernel)
    norm_num only at h ⊢
    exact h
  refine UniformCell.of_score (by norm_num only) hx (low_34_budget_3 hrh ?_)
  rw [low_34_score_1447]
  norm_num only

/-- All uniform triples in the second band are covered by three
spectral comparisons together with ordinary signed tests elsewhere. -/
theorem second_band_uniform (hrh : RiemannHypothesis)
    (h1 : BandAux lowRow34.mainTest 88.67645 88.67777 1401 0.00264)
    (h2 : BandAux lowRow34.mainTest 88.87414 89.05285 1409 0.35742)
    (h3 : BandAux lowRow34.mainTest 89.06984 89.15966 1423 0.17964) :
    UniformCell 88.67645 89.892 := by
  have h := gap_1401 hrh h1
  have h := h.join (step_1409 hrh)
  have h := h.join (gap_1409 hrh h2)
  have h := h.join (step_1423 hrh)
  have h := h.join (gap_1423 hrh h3)
  have h := h.join (step_1427 hrh)
  have h := h.join (step_1429 hrh)
  have h := h.join (step_1433 hrh)
  have h := h.join (step_1439 hrh)
  exact h.join (step_1447 hrh)

end PseudoPrime.PrimeTestBounds.MillerRabin
