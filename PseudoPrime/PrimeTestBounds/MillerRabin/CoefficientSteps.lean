/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.HasRejectingPrime
public import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianWitnessCutoff
public import PseudoPrime.AnalyticNumberTheory.GRH.Definition
import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianThroughMiddle
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterStair679
import all PseudoPrime.PrimeTestBounds.MillerRabin.GaussianCompressedCutoff
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Finite Miller–Rabin bounds for coefficients from 0.250 to 0.270 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Entry i uses the coefficient (250 + i) / 1000 in the quadratic witness cutoff. -/
@[expose]
public def mrStepCoefficient (i : Fin 21) : ℚ :=
  (250 + i.val : ℕ) / 1000

/-- Entry i certifies the coefficient mrStepCoefficient i through this inclusive upper
endpoint for the natural logarithm of the input. -/
@[expose]
public def mrStepEndpoint (i : Fin 21) : ℚ :=
  ![679.09025, 692.75, 731.75, 775.75, 827.75, 875.75, 947.75, 1011.75, 1091.75, 1187.75, 1299.75,
      1443.75, 1635.75, 1827.75, 2131.75, 2514.05574, 3136.05773, 4164.44804, 6190.74819, 8000,
      245354]
    i

/-- Check the squared multiplier for every cell beginning below the endpoint,
using exact rational arithmetic. -/
private def stepCellCheck (i : Fin 21) (row : CutoffRow) : Bool :=
  decide
    ((row.leftNum : ℚ) / row.leftDen < mrStepEndpoint i →
      ((row.scaleNum : ℚ) / row.scaleDen / 2) ^ 2 ≤ mrStepCoefficient i)

/-- Every compressed cell used by an interior entry passes the coefficient comparison. -/
private theorem step_cells_checked :
    ∀ i : Fin 21, 0 < i.val → i.val < 20 → rows.all (stepCellCheck i) = true := by decide +kernel

/-- Express the real cast of the table coefficient as a quotient of natural numbers. -/
private theorem step_coeff_cast (i : Fin 21) :
    (mrStepCoefficient i : ℝ) = ((250 + i.val : ℕ) : ℝ) / 1000 := by
  simp only [mrStepCoefficient, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat]

/-- The quarter-square bound can be weakened to every coefficient in the table. -/
private theorem quarter_le_step (i : Fin 21) : (1 / 4 : ℝ) ≤ mrStepCoefficient i := by
  rw [step_coeff_cast]
  have hi : (250 : ℝ) ≤ ((250 + i.val : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right 250 i.val
  linarith only [hi]

/-- Soundness of the rational comparison for a cell used by an interior entry.
A cell starting at the upper endpoint need not be inspected because the previous cell
includes that endpoint. -/
private theorem step_cell_scale_le {i : Fin 21} (hi₀ : 0 < i.val) (hi₂₀ : i.val < 20) {j : Fin 166}
    (hleft : gaussianCompressedLeft j < (mrStepEndpoint i : ℝ)) :
    (gaussianCompressedScale j / 2) ^ 2 ≤ (mrStepCoefficient i : ℝ) := by
  have hm : rowAt j ∈ rows := List.get_mem rows _
  have hRow := of_decide_eq_true (List.all_eq_true.mp (step_cells_checked i hi₀ hi₂₀) _ hm)
  have hl : ((rowAt j).leftNum : ℚ) / (rowAt j).leftDen < mrStepEndpoint i := by
    apply (Rat.cast_lt (K := ℝ)).mp
    simpa only [Rat.cast_div, Rat.cast_natCast, gaussianCompressedLeft] using hleft
  simpa only [Rat.cast_pow, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat,
    gaussianCompressedScale] using (Rat.cast_le (K := ℝ)).mpr (hRow hl)

/-- The squared multiplier in a checked cell bounds the prime cutoff at any logarithm. -/
private theorem step_cell_cutoff_le {i : Fin 21} (hi₀ : 0 < i.val) (hi₂₀ : i.val < 20) {j : Fin 166}
    {L : ℝ} (hleft : gaussianCompressedLeft j < L) (hU : L ≤ (mrStepEndpoint i : ℝ)) :
    (gaussianCompressedScale j * L / 2) ^ 2 ≤ (mrStepCoefficient i : ℝ) * L ^ 2 := by
  rw [show gaussianCompressedScale j * L / 2 = gaussianCompressedScale j / 2 * L by ring, mul_pow]
  exact mul_le_mul_of_nonneg_right (step_cell_scale_le hi₀ hi₂₀ (hleft.trans_le hU)) (sq_nonneg L)

/-- Through coefficient 0.264 the certified prefix ends inside the compressed cells. -/
private theorem step_endpoint_before_bridge :
    ∀ i : Fin 21, i.val < 15 → mrStepEndpoint i ≤ 9055 / 4 := by decide +kernel

/-- For the affine bridge entries, check the endpoint and squared normalized radius
using rational arithmetic. -/
private theorem step_bridge_checked :
    ∀ i : Fin 21,
      15 ≤ i.val →
        i.val < 20 →
        mrStepEndpoint i ≤ 8000 ∧
          (519674 / 1000000 - (123 / 10) / mrStepEndpoint i) ^ 2 ≤ mrStepCoefficient i := by
  decide +kernel

/-- The normalized affine K131 radius increases on the bridge. Its comparison
at the certified endpoint therefore bounds the cutoff throughout the prefix. -/
private theorem step_bridge_cutoff_le {i : Fin 21} (h₁₅ : 15 ≤ i.val) (h₂₀ : i.val < 20) {L : ℝ}
    (hL : 9055 / 4 ≤ L) (hU : L ≤ (mrStepEndpoint i : ℝ)) :
    gaussianBridgeScale L ^ 2 ≤ (mrStepCoefficient i : ℝ) * L ^ 2 := by
  have hL₀ : 0 < L := (by norm_num only : (0 : ℝ) < 9055 / 4).trans_le hL
  have hr :
    (519674 / 1000000 - (123 / 10) / (mrStepEndpoint i : ℝ)) ^ 2 ≤ (mrStepCoefficient i : ℝ) := by
    simpa only [Rat.cast_pow, Rat.cast_sub, Rat.cast_div, Rat.cast_ofNat] using
      (Rat.cast_le (K := ℝ)).mpr (step_bridge_checked i h₁₅ h₂₀).2
  have hquot := div_le_div_of_nonneg_left (show (0 : ℝ) ≤ 123 / 10 by norm_num only) hL₀ hU
  have hnonneg : 0 ≤ 519674 / 1000000 - (123 / 10 : ℝ) / L := by
    have h :=
      div_le_div_of_nonneg_left (show (0 : ℝ) ≤ 123 / 10 by norm_num only)
        (by norm_num only : (0 : ℝ) < 9055 / 4) hL
    linarith only [h]
  rw [gaussianBridgeScale,
    show (519674 / 1000000 : ℝ) * L - 123 / 10 = (519674 / 1000000 - (123 / 10) / L) * L by
      rw [sub_mul, div_mul_cancel₀ _ hL₀.ne'],
    mul_pow]
  exact
    mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ hnonneg (sub_le_sub_left hquot _) 2).trans hr)
      (sq_nonneg L)

/-- The compressed cells and the affine bridge give a uniform witness above the
quarter-bound range through each interior table entry. -/
private theorem step_uniform_witness {i : Fin 21} (hi₀ : 0 < i.val) (hi₂₀ : i.val < 20) {n : ℕ}
    (hn : 1 < n) (ho : Odd n) (hu : UniformKorseltTriple n)
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hL : 679.09025 < Real.log n)
    (hU : Real.log n ≤ (mrStepEndpoint i : ℝ)) :
    HasRejectingPrime n ((mrStepCoefficient i : ℝ) * Real.log n ^ 2) := by
  by_cases hc : Real.log n ≤ 9055 / 4
  · exact
      uniform_gaussian_cells hn ho hu hGRH
        ((by norm_num only : (2657 / 4 : ℝ) ≤ 679.09025).trans_lt hL) hc
        (fun _ hj ↦ step_cell_cutoff_le hi₀ hi₂₀ hj hU)
  have h₁₅ : 15 ≤ i.val := by
    by_contra h
    have he : (mrStepEndpoint i : ℝ) ≤ 9055 / 4 := by
      simpa only [Rat.cast_div, Rat.cast_ofNat] using
        (Rat.cast_le (K := ℝ)).mpr (step_endpoint_before_bridge i (lt_of_not_ge h))
    exact hc (hU.trans he)
  have he : (mrStepEndpoint i : ℝ) ≤ 8000 := by exact_mod_cast (step_bridge_checked i h₁₅ hi₂₀).1
  have hb := (lt_of_not_ge hc).le
  exact
    (uniform_k131_gaussian_witness hn ho hu hGRH ⟨hb, hU.trans he⟩).mono
      (step_bridge_cutoff_le h₁₅ hi₂₀ hb hU)

/-- Under GRH, for each of the 21 coefficients from 0.250 to 0.270, any odd
composite greater than one through the corresponding inclusive logarithmic endpoint
has a prime rejecting base at most the quadratic cutoff, floored below by two.
The proof joins the quarter, compressed Gaussian, affine K131, and middle ranges. -/
public theorem mr_step_witness (i : Fin 21) {n : ℕ} (hn : 1 < n) (ho : Odd n) (hc : ¬n.Prime)
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis)
    (hU : Real.log n ≤ (mrStepEndpoint i : ℝ)) :
    HasRejectingPrime n (max 2 ((mrStepCoefficient i : ℝ) * Real.log n ^ 2)) := by
  have hquarter :=
    max_le_max_left (2 : ℝ)
      (mul_le_mul_of_nonneg_right (quarter_le_step i) (sq_nonneg (Real.log n)))
  by_cases hL : Real.log n ≤ 679.09025
  · exact (quarter_witness_to67909025 hn ho hc hGRH hL).mono hquarter
  by_cases hu : UniformKorseltTriple n
  · have hi₀ : 0 < i.val := by
      by_contra h
      have hi : i = 0 := Fin.ext (Nat.eq_zero_of_not_pos h)
      subst i
      have he : mrStepEndpoint 0 = 679.09025 := by decide +kernel
      rw [he] at hU
      exact hL (by simpa only [Rat.cast_ofScientific] using hU)
    by_cases hi₂₀ : i.val < 20
    · exact
        (step_uniform_witness hi₀ hi₂₀ hn ho hu hGRH (lt_of_not_ge hL) hU).mono (le_max_right _ _)
    have hi : i = 20 := Fin.ext (le_antisymm (Nat.le_of_lt_succ i.isLt) (le_of_not_gt hi₂₀))
    subst i
    have he : mrStepEndpoint 20 = 245354 := by decide +kernel
    have hc' : (0.2699999999 : ℝ) ≤ mrStepCoefficient 20 := by
      have h : (0.2699999999 : ℚ) ≤ mrStepCoefficient 20 := by decide +kernel
      simpa only [Rat.cast_ofScientific] using (Rat.cast_le (K := ℝ)).mpr h
    rw [he, Rat.cast_ofNat] at hU
    exact
      (witness_2699999999_to245354 hn ho hc hGRH hU).mono
        (max_le_max_left _ (mul_le_mul_of_nonneg_right hc' (sq_nonneg _)))
  exact (quarter_nonuniform_witness hn ho hc hu hGRH).mono hquarter

/-- Under GRH, testing all prime bases through the cutoff for a table entry characterizes
odd primes greater than one up to that entry's inclusive logarithmic endpoint.
Composite inputs use the corresponding witness theorem. -/
public theorem mr_step_prime_criterion (i : Fin 21) {n : ℕ} (hn : 1 < n) (ho : Odd n)
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis)
    (hU : Real.log n ≤ (mrStepEndpoint i : ℝ)) :
    (∀ p : ℕ,
        p.Prime →
          (p : ℝ) ≤ max 2 ((mrStepCoefficient i : ℝ) * Real.log n ^ 2) →
          PrimeTest.StrongMillerRabinPass n (p : ZMod n)) ↔
      n.Prime := by
  refine ⟨fun hall ↦ Classical.byContradiction fun hc ↦ ?_, fun hp p hp' hbound ↦ ?_⟩
  · obtain ⟨p, hp, hb, hf⟩ := mr_step_witness i hn ho hc hGRH hU
    exact hf (hall p hp hb)
  have hn' : ((250 + i.val : ℕ) : ℝ) ≤ 270 := by
    exact_mod_cast Nat.add_le_add_left (Nat.le_of_lt_succ i.isLt) 250
  have hi : (mrStepCoefficient i : ℝ) ≤ 1 := by
    rw [step_coeff_cast]
    linarith only [hn']
  exact
    prime_pass_of_log_sq ho hp hp'
      (hbound.trans (max_le_max_left _ (mul_le_of_le_one_left (sq_nonneg _) hi)))

/-- The quadratic Taylor lower bound for the exponential suffices to separate
each tabulated coefficient from the Gaussian ratio at its certified endpoint. -/
private theorem step_gaussian_checked :
    ∀ i : Fin 21,
      let U := mrStepEndpoint i
      let x := (U / 11000) ^ 2
      663 ≤ U ∧
        mrStepCoefficient i < 9090 / 33659 ∧
        53 / 4 < (9090 / 33659 - mrStepCoefficient i) * U * (1 + x + x ^ 2 / 2) := by
  decide +kernel

/-- At each tabulated logarithmic endpoint, the certified quadratic cutoff is strictly below
the Gaussian cutoff. A rational exponential lower bound converts the finite comparison to a
strict inequality between the real cutoffs. -/
public theorem mr_step_lt_gaussian (i : Fin 21) :
    let U := (mrStepEndpoint i : ℝ)
    max 2 ((mrStepCoefficient i : ℝ) * U ^ 2) < gaussianWitnessCutoff U := by
  intro U
  let x := (U / 11000) ^ 2
  obtain ⟨hU, hc, hgap⟩ := step_gaussian_checked i
  have hU' : 663 ≤ U := (Rat.cast_le (K := ℝ)).mpr hU
  have hU₀ : 0 < U := (by norm_num only : (0 : ℝ) < 663).trans_le hU'
  have hc' : (mrStepCoefficient i : ℝ) < 9090 / 33659 := by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).mpr hc
  have hgap' :
    (53 / 4 : ℝ) < (9090 / 33659 - (mrStepCoefficient i : ℝ)) * U * (1 + x + x ^ 2 / 2) := by
    simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_sub, Rat.cast_mul, Rat.cast_add,
      Rat.cast_one, Rat.cast_pow, U, x] using (Rat.cast_lt (K := ℝ)).mpr hgap
  have hm := mul_pos (sub_pos.mpr hc') hU₀
  have he := Real.quadratic_le_exp_of_nonneg (sq_nonneg (U / 11000))
  have hd :=
    (div_lt_iff₀ (Real.exp_pos x)).mpr (hgap'.trans_le (mul_le_mul_of_nonneg_left he hm.le))
  rw [div_eq_mul_inv, ← Real.exp_neg] at hd
  have hquad := mul_lt_mul_of_pos_left hd hU₀
  have hl : (2 : ℝ) ≤ (1 / 4) * U ^ 2 := by
    have hp := pow_le_pow_left₀ (by norm_num only : (0 : ℝ) ≤ 663) hU' 2
    linarith only [hp]
  rw [max_eq_right (hl.trans (mul_le_mul_of_nonneg_right (quarter_le_step i) (sq_nonneg U))),
    gaussianCutoff_eq_quadratic hU']
  nlinarith only [hquad]

end PseudoPrime.PrimeTestBounds.MillerRabin
