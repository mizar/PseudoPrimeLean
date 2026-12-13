/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.LLS.GammaCheckpoint1000Sharp
public import PseudoPrime.LLS.GammaCheckpoint35000
public import PseudoPrime.LLS.RiemannOneSidedCheckpoint
public import PseudoPrime.LLS.GaussianGammaPrefixTransfer

/-! # Propagation of the sharp seed to the retained Gaussian prefixes -/

@[expose] public section

namespace PseudoPrime.LLS

/-- Under RH, the Gamma prefix at every cutoff at least 35000
is at least `704 / 125`. Transport the certified seed with the ordered
error budget and use monotonicity. -/
theorem gamma_prefix35000_seeded_strong (hRH : RiemannHypothesis) {b : ℝ} (hb : 35000 ≤ b) :
    (704 / 125 : ℝ) ≤
      ∑ m ∈ Finset.Ioc 0 ⌊b⌋₊, AnalyticNumberTheory.Gamma.gammaResolventMangoldtWeight m := by
  have h :=
    gamma_prefix_lower_from_seed100 (b := 35000) (E := 3 / 40) hRH (by norm_num only)
      (sharp_seed_boundary hRH) (gamma_boundary35000_upper hRH) gammaEulerTailErrorBudget_le_seed100
  have hc :
    (704 / 125 : ℝ) ≤
      ∑ m ∈ Finset.Ioc 0 ⌊(35000 : ℝ)⌋₊,
        AnalyticNumberTheory.Gamma.gammaResolventMangoldtWeight m := by
    linarith only [h]
  have hm :=
    AnalyticNumberTheory.Gamma.gamma_euler_prefix_lower_mono (c := 704 / 125) (Nat.floor_mono hb)
      (by
        norm_num only [Rat.cast_div, Rat.cast_ofNat]
        simpa only [Nat.floor_ofNat] using hc)
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at hm
  exact hm

/-- The weaker prefix bound at cutoff 35000 follows from the strengthened estimate. -/
theorem gamma_prefix35000_seeded (hRH : RiemannHypothesis) {b : ℝ} (hb : 35000 ≤ b) :
    (11263 / 2000 : ℝ) ≤
      ∑ m ∈ Finset.Ioc 0 ⌊b⌋₊, AnalyticNumberTheory.Gamma.gammaResolventMangoldtWeight m :=
  (show (11263 / 2000 : ℝ) ≤ 704 / 125 by norm_num only).trans
    (gamma_prefix35000_seeded_strong hRH hb)

/-- Under RH, the Gaussian prefix at every cutoff at least 35000
is at least `2992 / 625`. Transfer the strengthened Gamma prefix
using the proved comparison factor `17 / 20`. -/
theorem gaussian_prefix35000_seeded_strong (hRH : RiemannHypothesis) {b : ℝ} (hb : 35000 ≤ b) :
    (2992 / 625 : ℝ) ≤ ∑ n ∈ Finset.Ioc 0 ⌊b⌋₊, Analysis.gaussianResolventMangoldtWeight n := by
  have hg := gamma_prefix35000_seeded_strong hRH hb
  have hs :=
    Finset.sum_le_sum (s := Finset.Ioc 0 ⌊b⌋₊) (fun n _ ↦ gaussian_gamma_mangoldt_weight_le n)
  rw [← Finset.mul_sum] at hs
  have hm := mul_le_mul_of_nonneg_left hg (by norm_num only : (0 : ℝ) ≤ 17 / 20)
  linarith only [hm, hs]

/-- The weaker prefix bound at cutoff 35000 follows from the strengthened estimate. -/
theorem gaussian_prefix35000_seeded (hRH : RiemannHypothesis) {b : ℝ} (hb : 35000 ≤ b) :
    (191471 / 40000 : ℝ) ≤ ∑ n ∈ Finset.Ioc 0 ⌊b⌋₊, Analysis.gaussianResolventMangoldtWeight n :=
  (show (191471 / 40000 : ℝ) ≤ 2992 / 625 by norm_num only).trans
    (gaussian_prefix35000_seeded_strong hRH hb)

/-- Under RH, the Gamma prefix at every cutoff at least 50000
is at least `5757 / 1000`. Transport the certified seed with the ordered
error budget and use monotonicity. -/
theorem gamma_prefix50000_seeded_strong (hRH : RiemannHypothesis) {b : ℝ} (hb : 50000 ≤ b) :
    (5757 / 1000 : ℝ) ≤
      ∑ m ∈ Finset.Ioc 0 ⌊b⌋₊, AnalyticNumberTheory.Gamma.gammaResolventMangoldtWeight m := by
  have h :=
    gamma_prefix_lower_from_seed100 (b := 50000) (E := 3 / 40) hRH (by norm_num only)
      (sharp_seed_boundary hRH) (boundary50000_refined hRH) gammaEulerTailErrorBudget_le_seed100
  have hc :
    (5757 / 1000 : ℝ) ≤
      ∑ m ∈ Finset.Ioc 0 ⌊(50000 : ℝ)⌋₊,
        AnalyticNumberTheory.Gamma.gammaResolventMangoldtWeight m := by
    linarith only [h]
  have hm :=
    AnalyticNumberTheory.Gamma.gamma_euler_prefix_lower_mono (c := 5757 / 1000) (Nat.floor_mono hb)
      (by
        norm_num only [Rat.cast_div, Rat.cast_ofNat]
        simpa only [Nat.floor_ofNat] using hc)
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at hm
  exact hm

/-- The weaker prefix bound at cutoff 50000 follows from the strengthened estimate. -/
theorem gamma_prefix50000_seeded (hRH : RiemannHypothesis) {b : ℝ} (hb : 50000 ≤ b) :
    (28783 / 5000 : ℝ) ≤
      ∑ m ∈ Finset.Ioc 0 ⌊b⌋₊, AnalyticNumberTheory.Gamma.gammaResolventMangoldtWeight m :=
  (show (28783 / 5000 : ℝ) ≤ 5757 / 1000 by norm_num only).trans
    (gamma_prefix50000_seeded_strong hRH hb)

/-- Under RH, the Gaussian prefix at every cutoff at least 50000
is at least `97869 / 20000`. Transfer the strengthened Gamma prefix
using the proved comparison factor `17 / 20`. -/
theorem gaussian_prefix50000_seeded_strong (hRH : RiemannHypothesis) {b : ℝ} (hb : 50000 ≤ b) :
    (97869 / 20000 : ℝ) ≤ ∑ n ∈ Finset.Ioc 0 ⌊b⌋₊, Analysis.gaussianResolventMangoldtWeight n := by
  have hg := gamma_prefix50000_seeded_strong hRH hb
  have hs :=
    Finset.sum_le_sum (s := Finset.Ioc 0 ⌊b⌋₊) (fun n _ ↦ gaussian_gamma_mangoldt_weight_le n)
  rw [← Finset.mul_sum] at hs
  have hm := mul_le_mul_of_nonneg_left hg (by norm_num only : (0 : ℝ) ≤ 17 / 20)
  linarith only [hm, hs]

/-- The weaker prefix bound at cutoff 50000 follows from the strengthened estimate. -/
theorem gaussian_prefix50000_seeded (hRH : RiemannHypothesis) {b : ℝ} (hb : 50000 ≤ b) :
    (489311 / 100000 : ℝ) ≤ ∑ n ∈ Finset.Ioc 0 ⌊b⌋₊, Analysis.gaussianResolventMangoldtWeight n :=
  (show (489311 / 100000 : ℝ) ≤ 97869 / 20000 by norm_num only).trans
    (gaussian_prefix50000_seeded_strong hRH hb)

end PseudoPrime.LLS
