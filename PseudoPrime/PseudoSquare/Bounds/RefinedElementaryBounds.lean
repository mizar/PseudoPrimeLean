/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

import PseudoPrime.LLS.PreciseSavingScaleBounds
import PseudoPrime.PseudoSquare.Bounds.PreciseSavingJacobiBounds
public import PseudoPrime.PseudoSquare.Bounds.ElementaryOmegaFinal

/-! # The refined elementary envelope for least quadratic witnesses -/

@[expose] public section

namespace PseudoPrime.PseudoSquare

/-- The refined root log(4n)+(24/5)log(log(4n))+2.
The precise elementary bound has a smaller additive constant and implies this estimate.
Its square is the uniform real radius for least quadratic witnesses. -/
noncomputable def refinedElementaryRoot (n : ℕ) : ℝ :=
  Real.log (4 * (n : ℝ)) + (24 / 5 : ℝ) * Real.log (Real.log (4 * (n : ℝ))) + 2

/-- The square of the refined elementary root, defined for every natural input.
For inputs at least three it absorbs the finite witness bound 31 and the large-input LLS bound.
It is used for pointwise witnesses and their finite maxima. -/
noncomputable def refinedElementaryRadius (n : ℕ) : ℝ :=
  (refinedElementaryRoot n) ^ 2

/-- For n≥3 the refined elementary root exceeds 172/25.
Lower bounds for log(12) and log(2) give a uniform positive root.
Its square exceeds 31, so existing small-input witnesses fit the refined envelope. -/
theorem refinedElementaryRoot_gt {n : ℕ} (hn : 3 ≤ n) :
    (172 / 25 : ℝ) < refinedElementaryRoot n := by
  have h12 : (12 : ℝ) ≤ 4 * n := by
    have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith only [hnR]
  have hlog12 : (2 : ℝ) < Real.log 12 := by
    rw [show (12 : ℝ) = 2 ^ (2 : ℕ) * 3 by norm_num only,
      Real.log_mul (by norm_num only) (by norm_num only), Real.log_pow]
    norm_num only [Nat.cast_ofNat] at ⊢
    linarith only [Real.log_two_gt_d9, Real.log_three_gt_d9]
  have hl : (2 : ℝ) < Real.log (4 * (n : ℝ)) :=
    hlog12.trans_le (Real.log_le_log (by norm_num only) h12)
  have hll := Real.log_lt_log (by norm_num only : (0 : ℝ) < 2) hl
  unfold refinedElementaryRoot
  linarith only [hl, hll, Real.log_two_gt_d9]

/-- For 3≤n≤B the refined elementary root is nondecreasing.
Apply logarithmic monotonicity twice on positive arguments and add the terms.
This transfers pointwise bounds to the common endpoint of a finite maximum. -/
theorem refinedElementaryRoot_mono {n B : ℕ} (hn : 3 ≤ n) (hnB : n ≤ B) :
    refinedElementaryRoot n ≤ refinedElementaryRoot B := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le (by norm_num only : (0 : ℕ) < 3) hn)
  have hmul : (4 * (n : ℝ)) ≤ 4 * B :=
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hnB) (by norm_num only)
  have hl := Real.log_le_log (mul_pos (by norm_num only) hn0) hmul
  have hnR : (3 : ℝ) ≤ n := Nat.cast_le.mpr hn
  have hln : 0 < Real.log (4 * (n : ℝ)) := Real.log_pos (by nlinarith only [hnR])
  have hll := Real.log_le_log hln hl
  unfold refinedElementaryRoot
  linarith only [hl, hll]

/-- Under GRH the least negative Jacobi witness of an odd nonsquare n ≥ 750
lies within the refined elementary radius. Apply the precise-saving bound
at level 4n and increase the additive constant from 7031/5000 to two.
This supplies the large-input branch of the cumulative bound. -/
theorem negOneWitness_le_refinedElementary_large_GRH {n : ℕ} (hn : Odd n) (hns : ¬IsSquare n)
    (hn750 : 750 ≤ n) (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis)
    (hw : (NumberTheory.primeNegOneWitnessSet n).Nonempty) :
    (NumberTheory.primeNegOneWitness n hw : ℝ) ≤ refinedElementaryRadius n := by
  have hq : 3000 ≤ 4 * n := Nat.mul_le_mul_left 4 hn750
  have hpos : 0 ≤ LLS.preciseSavingRadiusRoot (4 * n) :=
    (show 0 ≤ Real.log (4 * n : ℕ) by linarith only [Analysis.eight_lt_log_level hq]).trans
      (le_add_of_nonneg_right (le_max_left _ _))
  have hroot : LLS.preciseElementaryRoot (4 * n) ≤ refinedElementaryRoot n := by
    simp only [LLS.preciseElementaryRoot, refinedElementaryRoot, Nat.cast_mul, Nat.cast_ofNat]
    exact add_le_add le_rfl (by norm_num only)
  exact
    (leastWitness_le_preciseSaving hn hns hn750 hGRH hw).trans
      (pow_le_pow_left₀ hpos ((LLS.preciseSavingRoot_le_elementary hn hn750).trans hroot) 2)

/-- Under GRH, every odd nonsquare n≥3 has its least negative Jacobi witness
within the refined elementary radius. Inputs below 750 reuse the existing bound 31;
larger inputs use the precise-saving theorem. This is the full pointwise input to the maximum. -/
theorem primeNegOneWitness_le_refinedElementaryRadius {n : ℕ} (hn3 : 3 ≤ n) (hn : Odd n)
    (hns : ¬IsSquare n) (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis)
    (hw : (NumberTheory.primeNegOneWitnessSet n).Nonempty) :
    (NumberTheory.primeNegOneWitness n hw : ℝ) ≤ refinedElementaryRadius n := by
  by_cases hn750 : 750 ≤ n
  · exact negOneWitness_le_refinedElementary_large_GRH hn hns hn750 hGRH hw
  · have hs : (NumberTheory.primeNegOneWitness n hw : ℝ) ≤ 31 :=
      Nat.cast_le.mpr (smallNegOneWitnessBound n hn hns (Nat.lt_of_not_ge hn750))
    have hb := refinedElementaryRoot_gt hn3
    have hr : (31 : ℝ) ≤ refinedElementaryRadius n := by
      unfold refinedElementaryRadius
      nlinarith only [hb]
    exact hs.trans hr

/-- Under GRH and B≥3, QNeOne(B)≤QNegOne(B), and QNegOne(B) is within the
refined elementary radius. Bound each admissible input, use root monotonicity,
and lift the pointwise real estimates through the finite supremum.
This proves the global quadratic envelope with additive constant two. -/
theorem refined_elementary_formula_real {B : ℕ} (hB : 3 ≤ B)
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) :
    QNeOne B ≤ QNegOne B ∧ (QNegOne B : ℝ) ≤ refinedElementaryRadius B := by
  refine ⟨QNeOne_le_QNegOne B, QNegOne_cast_le_of_forall (sq_nonneg _) ?_⟩
  intro n hn
  have ha := NumberTheory.mem_admissibleFinset_iff.mp hn
  have hn1 : n ≠ 1 := by
    intro he
    exact ha.not_isSquare (he.symm ▸ (show IsSquare (1 : ℕ) from ⟨1, rfl⟩))
  have hn3 : 3 ≤ n := by
    obtain ⟨k, hk⟩ := ha.odd
    have hk0 : 0 < k := by
      by_contra hh
      have hz := Nat.eq_zero_of_not_pos hh
      apply hn1
      rw [hk, hz]
      norm_num only
    rw [hk]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.succ_le_of_lt hk0)) 1
  have hb :=
    primeNegOneWitness_le_refinedElementaryRadius hn3 ha.odd ha.not_isSquare hGRH
      (NumberTheory.primeNegOneWitnessSet_nonempty_of_odd_nonsquare ha.odd ha.not_isSquare)
  have hr := refinedElementaryRoot_mono hn3 ha.le
  have h0 : 0 ≤ refinedElementaryRoot n :=
    (by norm_num only : (0 : ℝ) ≤ 172 / 25).trans (refinedElementaryRoot_gt hn3).le
  have hB0 : 0 ≤ refinedElementaryRoot B :=
    (by norm_num only : (0 : ℝ) ≤ 172 / 25).trans (refinedElementaryRoot_gt hB).le
  exact hb.trans ((sq_le_sq₀ h0 hB0).mpr hr)

/-- Under GRH and B≥3, the maximum least negative Jacobi witness is at most
(log(4B)+(24/5)log(log(4B))+2)², and it bounds the non-one witness maximum.
Unfold the refined radius in the real maximum theorem. This is the explicit public envelope. -/
theorem refined_elementary_formula_explicit {B : ℕ} (hB : 3 ≤ B)
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) :
    QNeOne B ≤ QNegOne B ∧
      (QNegOne B : ℝ) ≤
        (Real.log (4 * (B : ℝ)) + (24 / 5 : ℝ) * Real.log (Real.log (4 * (B : ℝ))) + 2) ^ 2 := by
  exact refined_elementary_formula_real hB hGRH

/-- Under GRH, every odd nonsquare n≥3 has an odd prime with Jacobi value −1
at most (log(4n)+(24/5)log(log(4n))+2)².
Take the least negative witness and use the full pointwise refined envelope.
This is the explicit prime-existence form of the improved global quadratic bound. -/
theorem exists_negOneWitness_le_refined_elementary
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) {n : ℕ} (hn3 : 3 ≤ n)
    (hn : Odd n) (hns : ¬IsSquare n) :
    ∃ p : ℕ,
      p.Prime ∧
        Odd p ∧
        (p : ℝ) ≤
          (Real.log (4 * (n : ℝ)) + (24 / 5 : ℝ) * Real.log (Real.log (4 * (n : ℝ))) + 2) ^ 2 ∧
        jacobiSym n p = -1 := by
  let hw := NumberTheory.primeNegOneWitnessSet_nonempty_of_odd_nonsquare hn hns
  have hb := primeNegOneWitness_le_refinedElementaryRadius hn3 hn hns hGRH hw
  have hm := NumberTheory.primeNegOneWitness_mem n hw
  exact ⟨NumberTheory.primeNegOneWitness n hw, hm.1, hm.2.1, hb, hm.2.2⟩

/-- Under GRH, every odd nonsquare has an odd-prime Jacobi witness equal to negative one,
bounded by the refined elementary radius. Oddness and nonsquareness imply `3 ≤ n`,
so the existing pointwise existence theorem applies without an extra lower-bound hypothesis. -/
theorem exists_neg_one_witness_of_odd (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis)
    {n : ℕ} (hn : Odd n) (hns : ¬IsSquare n) :
    ∃ p : ℕ,
      p.Prime ∧
        Odd p ∧
        (p : ℝ) ≤
          (Real.log (4 * (n : ℝ)) + (24 / 5 : ℝ) * Real.log (Real.log (4 * (n : ℝ))) + 2) ^ 2 ∧
        jacobiSym n p = -1 :=
  exists_negOneWitness_le_refined_elementary hGRH
    (Nat.succ_le_of_lt
      (Nat.lt_of_le_of_ne
        (Nat.succ_le_of_lt (Nat.lt_of_le_of_ne hn.pos (Ne.symm (fun h ↦ hns (h ▸ ⟨1, rfl⟩)))))
        (Ne.symm (fun h ↦ (of_decide_eq_true rfl : ¬Odd (2 : ℕ)) (h ▸ hn)))))
    hn hns

end PseudoPrime.PseudoSquare
