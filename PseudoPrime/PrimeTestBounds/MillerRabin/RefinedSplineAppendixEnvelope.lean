/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineClipEnvelope
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineClipEnvelope
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineTranslatedRatio
import all PseudoPrime.PrimeTestBounds.MillerRabin.SplineEnvelope
import all PseudoPrime.PrimeTestBounds.MillerRabin.SplineTailComparison
import Mathlib.Tactic.Ring
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Tactic.Linarith

/-! # Appendix A translated envelope and its finite prime-power sum -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The Appendix A envelope with the thirty-two selected refined cells and
physical translation `155 / 10^8`. -/
noncomputable def refinedAppendixEnvelope (u : ℝ) : ℝ :=
  refinedSplineClipKernel refinedGainCells.toFinset (155 / 10 ^ 8) u

/-- The exponential moment of the assembled Appendix A envelope. This is the
mass that occurs in the explicit formula for the envelope's prime-power sum. -/
noncomputable def refinedAppendixMass : ℝ :=
  ∫ u : ℝ, Real.exp (-u / 2) * refinedAppendixEnvelope u

/-- The Appendix A envelope vanishes strictly below the left endpoint of
its translated support. -/
theorem refined_appendix_envelope_zero_left {u : ℝ} (hu : u < 155 / 10 ^ 8 - 13 / 2) :
    refinedAppendixEnvelope u = 0 := by
  exact refined_spline_clip_kernel_zero (Or.inl (by linarith only [hu]))

/-- A cell with nonnegative controls is clipped by multiplying the entire
cubic by `-1/3`. Here the subcell is the whole unit interval. -/
private theorem whole_clip_of_nonneg {j : ℕ} {a b c d : ℤ}
    (hc : refinedSplineControls j = (a, b, c, d)) (ha : 0 ≤ a) (hb : 0 ≤ b) (hcc : 0 ≤ c)
    (hd : 0 ≤ d) (t : ℝ) :
    refinedSplineClipSubcell j 0 1 t =
      -(cubicBernstein a b c d t / (6 * 10240 * (10 ^ 15) ^ 2)) / 3 := by
  have hclip (x : ℝ) (hx : 0 ≤ x) : splineLowerControl x = -x / 3 := by
    unfold splineLowerControl
    exact min_eq_right (by linarith only [hx])
  simp only [refinedSplineClipSubcell, hc, cubicBlossom, sub_zero, sub_self, zero_mul, mul_zero,
    one_mul, mul_one, zero_add, add_zero, hclip _ (Int.cast_nonneg_iff.mpr ha),
    hclip _ (Int.cast_nonneg_iff.mpr hb), hclip _ (Int.cast_nonneg_iff.mpr hcc),
    hclip _ (Int.cast_nonneg_iff.mpr hd), cubicBernstein]
  ring

/-- Between the last unsplit knot and the translated origin, all four
controls are positive and the envelope is exactly minus one third of
the translated convolution. -/
theorem refined_appendix_envelope_before_origin {u : ℝ} (hu₀ : 155 / 10 ^ 8 - 1 / 10240 ≤ u)
    (hu₁ : u < 0)
    (hcontrols :
      refinedSplineControls 66559 =
        (63133706173457548083536370178480405, 63135521918439741270570670135080546,
          63137337658093746726095595679475616, 63139153392409262845109844402159978)) :
    refinedAppendixEnvelope u = -refinedSplineTranslatedKernel (155 / 10 ^ 8) u / 3 := by
  let z : ℝ := 10240 * (u - 155 / 10 ^ 8 + 13 / 2)
  let s := z - 66559
  have hz₀ : (66559 : ℝ) ≤ z := by
    dsimp only [z]; linarith only [hu₀]
  have hz₁ : z < (66560 : ℝ) := by
    dsimp only [z]; linarith only [hu₁]
  have hz : z ∈ Set.Ico (0 : ℝ) 578560 :=
    ⟨(by norm_num only : (0 : ℝ) ≤ 66559).trans hz₀, hz₁.trans (by norm_num only)⟩
  have hj : ⌊z⌋₊ = 66559 :=
    (Nat.floor_eq_iff hz.1).mpr
      (by
        norm_num only [Nat.cast_ofNat]; exact ⟨hz₀, hz₁⟩)
  have hs₀ : 0 ≤ s := sub_nonneg.mpr hz₀
  have hs₁ : s < 1 := by
    dsimp only [s]; linarith only [hz₁]
  have hf : 66559 ∉ refinedGainCells.toFinset := by
    rw [List.mem_toFinset]
    decide +kernel
  have hv := integral_refined_spline_cell (by decide : 66559 < 578560) hs₀ hs₁.le
  rw [hcontrols] at hv
  dsimp only at hv
  have hx : ((66559 : ℕ) + (s : ℝ)) / 10240 - 13 / 2 = u - 155 / 10 ^ 8 := by
    norm_num only [s, z, Nat.cast_ofNat]
    ring
  rw [hx] at hv
  unfold refinedAppendixEnvelope refinedSplineClipKernel refinedSplineTranslatedKernel
  rw [ite_eq_right hu₁.not_ge]
  change (if z ∈ Set.Ico (0 : ℝ) 578560 then _ else 0) = _
  rw [ite_eq_left hz]
  dsimp only
  rw [hj, ite_eq_right hf]
  simp only [Nat.cast_one, one_mul]
  change refinedSplineClipSubcell 66559 (⌊s⌋₊ / (1 : ℝ)) ((⌊s⌋₊ + 1 : ℝ) / 1) (s - ⌊s⌋₊) = _
  simp only [Nat.floor_eq_zero.mpr hs₁, Nat.cast_zero, zero_add, div_one, sub_zero]
  rw [whole_clip_of_nonneg hcontrols (by decide) (by decide) (by decide) (by decide), hv]

/-- The exact jump removed at the origin in the zeta test. -/
noncomputable def refinedAppendixJump : ℝ :=
  4 / 3 * refinedSplineTranslatedKernel (155 / 10 ^ 8) 0

/-- At zero the jump-corrected value agrees with the negative-side formula
established on the last unsplit cell. -/
theorem refined_appendix_jump_matches :
    refinedAppendixEnvelope 0 - refinedAppendixJump =
      -refinedSplineTranslatedKernel (155 / 10 ^ 8) 0 / 3 := by
  rw [refinedAppendixEnvelope, refined_spline_clip_kernel_eq le_rfl, refinedAppendixJump]
  ring

/-- The boundary controls bound the actual Appendix A jump by the
constant used in the Chebyshev error term. -/
theorem refined_appendix_jump_bounds
    (hcontrols :
      refinedSplineControls 66559 =
        (63133706173457548083536370178480405, 63135521918439741270570670135080546,
          63137337658093746726095595679475616, 63139153392409262845109844402159978)) :
    0 < refinedAppendixJump ∧ refinedAppendixJump < 1.371 := by
  have hzero : (0 : ℝ) - 155 / 10 ^ 8 = -(155 / 10 ^ 8 : ℝ) := zero_sub _
  simpa only [refinedAppendixJump, refinedSplineTranslatedKernel, hzero] using
    refined_translated_jump_bounds hcontrols

/-- The rational evaluation at the same boundary gives a tighter jump cap
for scalar comparisons close to the maximum error. -/
theorem refined_appendix_jump_sharp
    (hcontrols :
      refinedSplineControls 66559 =
        (63133706173457548083536370178480405, 63135521918439741270570670135080546,
          63137337658093746726095595679475616, 63139153392409262845109844402159978)) :
    0 < refinedAppendixJump ∧ refinedAppendixJump < 1.37021 := by
  simpa only [refinedAppendixJump, refinedSplineTranslatedKernel, zero_sub] using
    refined_translated_jump_sharp hcontrols

/-- Remove the right-sided exponential with the same height as the
Appendix A jump. The remainder is the function used in the zeta test. -/
noncomputable def refinedAppendixRemainder (u : ℝ) : ℝ :=
  refinedAppendixEnvelope u - if 0 ≤ u then refinedAppendixJump * Real.exp (-u / 2) else 0

/-- The two formulas immediately to the left and right of zero match
after subtraction of the one-sided exponential. -/
theorem continuousAt_refined_appendix_remainder_zero
    (hcontrols :
      refinedSplineControls 66559 =
        (63133706173457548083536370178480405, 63135521918439741270570670135080546,
          63137337658093746726095595679475616, 63139153392409262845109844402159978)) :
    ContinuousAt refinedAppendixRemainder 0 := by
  let F := refinedSplineTranslatedKernel (155 / 10 ^ 8)
  let L (u : ℝ) := -F u / 3
  let R (u : ℝ) := F u - refinedAppendixJump * Real.exp (-u / 2)
  have hF : Continuous F := by
    unfold F refinedSplineTranslatedKernel
    exact continuous_refined_self_convolution.comp (continuous_id.sub continuous_const)
  have hL : Continuous L := hF.neg.div_const _
  have hExp : Continuous (fun u : ℝ ↦ Real.exp (-u / 2)) :=
    Real.continuous_exp.comp ((continuous_id : Continuous (fun u : ℝ ↦ u)).neg.div_const 2)
  have hR : Continuous R := hF.sub (continuous_const.mul hExp)
  have hpatch : Continuous (fun u : ℝ ↦ if 0 ≤ u then R u else L u) :=
    hR.if_le hL continuous_const continuous_id
      (fun u hu ↦ by
        have hu0 : u = 0 := hu.symm
        subst u
        dsimp only [R, L, F]
        rw [neg_zero, zero_div, Real.exp_zero, mul_one]
        simpa only [refinedAppendixEnvelope, refined_spline_clip_kernel_eq le_rfl] using
          refined_appendix_jump_matches)
  apply hpatch.continuousAt.congr
  filter_upwards [Ioi_mem_nhds (show (155 / 10 ^ 8 - 1 / 10240 : ℝ) < 0 by norm_num only)] with u hu
  by_cases hp : 0 ≤ u
  · simp only [ite_eq_left hp, R, F, refinedAppendixRemainder, refinedAppendixEnvelope,
      refined_spline_clip_kernel_eq hp]
  · simp only [ite_eq_right hp, refinedAppendixRemainder, sub_zero, L, F,
      refined_appendix_envelope_before_origin hu.le (lt_of_not_ge hp) hcontrols]

/-- After removing the specified jump, the Appendix A envelope is continuous
on the real line. Closed parent cells cover the negative range up to the
last knot, and the last negative piece has the exact linear clipping formula. -/
theorem continuous_refined_appendix_remainder
    (hcontrols :
      refinedSplineControls 66559 =
        (63133706173457548083536370178480405, 63135521918439741270570670135080546,
          63137337658093746726095595679475616, 63139153392409262845109844402159978)) :
    Continuous refinedAppendixRemainder := by
  let e : ℝ := 155 / 10 ^ 8
  let knots (j : ℕ) : ℝ := (j : ℝ) / 10240 - 13 / 2 + e
  let F := refinedSplineTranslatedKernel e
  have hF : Continuous F := by
    unfold F refinedSplineTranslatedKernel
    exact continuous_refined_self_convolution.comp (continuous_id.sub continuous_const)
  have hmono : Monotone knots := fun j k h ↦ by
    have hc : (j : ℝ) ≤ k := Nat.cast_le.mpr h
    dsimp only [knots]
    linarith only [hc]
  have hl : knots 0 = e - 13 / 2 := by norm_num only [knots, Nat.cast_zero]
  have hr : knots 66559 = e - 1 / 10240 := by norm_num only [knots, Nat.cast_ofNat]
  have hrneg : knots 66559 < 0 := by
    rw [hr]; norm_num only [e]
  have hlneg : knots 0 < 0 := (hmono (Nat.zero_le _)).trans_lt hrneg
  have hparent (j : ℕ) (hj : j < 66559) :
    ContinuousOn refinedAppendixEnvelope (Set.Icc (knots j) (knots (j + 1))) := by
    have hright : ((j : ℝ) + 1) / 10240 - 13 / 2 + e < 0 := by
      simpa only [knots, Nat.cast_succ] using (hmono (Nat.succ_le_of_lt hj)).trans_lt hrneg
    change ContinuousOn (refinedSplineClipKernel refinedGainCells.toFinset e) _
    simpa only [knots, Nat.cast_succ] using
      (continuousOn_refined_spline_clip_physical (fine := refinedGainCells.toFinset)
        (Nat.lt_trans hj (by decide : 66559 < 578560)) hright)
  have hmiddle : ContinuousOn refinedAppendixRemainder (Set.Icc (knots 0) (knots 66559)) :=
    (continuousOn_of_adjacent_intervals hmono hparent).congr
      (fun u hu ↦ by
        have huneg := hu.2.trans_lt hrneg
        rw [refinedAppendixRemainder, ite_eq_right huneg.not_ge, sub_zero])
  have hleftzero : refinedAppendixEnvelope (knots 0) = 0 := by
    let n : ℕ := if 0 ∈ refinedGainCells.toFinset then 128 else 1
    have hn : 0 < n := by
      by_cases hf : 0 ∈ refinedGainCells.toFinset <;> norm_num only [n, hf, ite_true, ite_false]
    have hcoord : ((↑(0 : ℕ) : ℝ) + (↑(0 : ℕ) : ℝ) / n) / 10240 - 13 / 2 + e = knots 0 := by
      norm_num only [knots, Nat.cast_zero, zero_div, add_zero]
    have heq :=
      refined_spline_clip_kernel_at_left (fine := refinedGainCells.toFinset) (e := e) (j := 0) (k :=
        0) (n := n) (by decide : 0 < 578560) rfl hn
        (by
          rw [hcoord]; exact hlneg)
    dsimp only at heq
    rw [hcoord] at heq
    unfold refinedAppendixEnvelope
    rw [heq,
      refined_spline_translated_kernel_zero
        (Or.inl
          (by
            rw [hl]; linarith only)),
      splineLowerControl, neg_zero, zero_div, min_self]
  have hlow : ContinuousOn refinedAppendixRemainder (Set.Iic (knots 0)) := by
    refine (continuous_const : Continuous (fun _ : ℝ ↦ (0 : ℝ))).continuousOn.congr (fun u hu ↦ ?_)
    have huneg := hu.trans_lt hlneg
    rw [refinedAppendixRemainder, ite_eq_right huneg.not_ge, sub_zero]
    rcases lt_or_eq_of_le hu with hlt | heq
    · apply refined_appendix_envelope_zero_left
      rw [hl] at hlt
      exact hlt
    · rw [heq]
      exact hleftzero
  have hlast : ContinuousOn refinedAppendixRemainder (Set.Icc (knots 66559) 0) := by
    refine (hF.neg.div_const 3).continuousOn.congr (fun u hu ↦ ?_)
    rcases lt_or_eq_of_le hu.2 with hlt | heq
    · have hup := hu.1
      rw [hr] at hup
      rw [refinedAppendixRemainder, ite_eq_right hlt.not_ge, sub_zero,
        refined_appendix_envelope_before_origin hup hlt hcontrols]
      rfl
    · subst u
      simp only [refinedAppendixRemainder, ite_eq_left le_rfl, neg_zero, zero_div, Real.exp_zero,
        mul_one, refined_appendix_jump_matches]
      rfl
  have hplus : ContinuousOn refinedAppendixRemainder (Set.Ici (0 : ℝ)) := by
    have hExp : Continuous (fun u : ℝ ↦ Real.exp (-u / 2)) :=
      Real.continuous_exp.comp ((continuous_id : Continuous (fun u : ℝ ↦ u)).neg.div_const 2)
    have hR : Continuous (fun u : ℝ ↦ F u - refinedAppendixJump * Real.exp (-u / 2)) :=
      hF.sub (continuous_const.mul hExp)
    refine hR.continuousOn.congr (fun u hu ↦ ?_)
    have hu' : (0 : ℝ) ≤ u := hu
    simp only [refinedAppendixRemainder, ite_eq_left hu', refinedAppendixEnvelope,
      refined_spline_clip_kernel_eq hu, F, e]
  have hprefix : ContinuousOn refinedAppendixRemainder (Set.Iic (knots 66559)) := by
    rw [← Set.Iic_union_Icc_eq_Iic (hmono (Nat.zero_le _))]
    exact (continuousOn_union_iff_of_isClosed isClosed_Iic isClosed_Icc).mpr ⟨hlow, hmiddle⟩
  have hminus : ContinuousOn refinedAppendixRemainder (Set.Iic 0) := by
    rw [← Set.Iic_union_Icc_eq_Iic hrneg.le]
    exact (continuousOn_union_iff_of_isClosed isClosed_Iic isClosed_Icc).mpr ⟨hprefix, hlast⟩
  apply continuousOn_univ.mp
  rw [← Set.Iic_union_Ici]
  exact (continuousOn_union_iff_of_isClosed isClosed_Iic isClosed_Ici).mpr ⟨hminus, hplus⟩

/-- Reflect the continuous remainder at the logarithmic cutoff, giving
the even real test function used in the zeta explicit formula. -/
noncomputable def refinedAppendixZetaTest (S y : ℝ) : ℝ :=
  refinedAppendixRemainder (S - |y|)

/-- The zeta test is continuous once the boundary controls certify
the correction at the origin of the translated envelope. -/
theorem continuous_refined_appendix_zeta_test (S : ℝ)
    (hcontrols :
      refinedSplineControls 66559 =
        (63133706173457548083536370178480405, 63135521918439741270570670135080546,
          63137337658093746726095595679475616, 63139153392409262845109844402159978)) :
    Continuous (refinedAppendixZetaTest S) :=
  (continuous_refined_appendix_remainder hcontrols).comp (continuous_const.sub continuous_abs)

/-- Reflection makes the Appendix A test even. -/
theorem refined_appendix_zeta_test_even (S : ℝ) : Function.Even (refinedAppendixZetaTest S) := by
  intro y
  simp only [refinedAppendixZetaTest, abs_neg]

/-- The translated left support bound gives compact support for the
reflected test, including when the logarithmic cutoff lies below the support. -/
theorem compact_support_refined_appendix_zeta_test (S : ℝ) :
    HasCompactSupport (refinedAppendixZetaTest S) := by
  let R := S + 13 / 2 - 155 / 10 ^ 8
  apply HasCompactSupport.intro (K := Set.Icc (-R) R) isCompact_Icc
  intro y hy
  have habs : R < |y| := lt_of_not_ge fun h ↦ hy (abs_le.mp h)
  have hleft : S - |y| < 155 / 10 ^ 8 - 13 / 2 := by
    dsimp only [R] at habs
    linarith only [habs]
  have hneg := hleft.trans (by norm_num only : (155 / 10 ^ 8 - 13 / 2 : ℝ) < 0)
  rw [refinedAppendixZetaTest, refinedAppendixRemainder, refined_appendix_envelope_zero_left hleft,
    ite_eq_right hneg.not_ge, sub_zero]

/-- At a positive prime-power argument the separated exponential contributes
exactly a Mangoldt term divided by `sqrt X` when the argument is at most `X`. -/
theorem refined_appendix_prime_term_split {X : ℝ} (hX : 0 < X) {m : ℕ} (hm : 0 < m) :
    let u := Real.log X - Real.log m
    let w := (ArithmeticFunction.vonMangoldt m : ℝ) / Real.sqrt m
    w * refinedAppendixEnvelope u =
      w * refinedAppendixRemainder u +
        if (m : ℝ) ≤ X then
          refinedAppendixJump * (ArithmeticFunction.vonMangoldt m : ℝ) / Real.sqrt X
        else 0 := by
  let u := Real.log X - Real.log m
  let w := (ArithmeticFunction.vonMangoldt m : ℝ) / Real.sqrt m
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hu : 0 ≤ u ↔ (m : ℝ) ≤ X := sub_nonneg.trans (Real.log_le_log_iff hm' hX)
  have hweight : Real.exp (-u / 2) = Real.sqrt m / Real.sqrt X := by
    rw [show -u / 2 = Real.log m * (1 / 2) - Real.log X * (1 / 2) by
        dsimp only [u]; ring,
      Real.exp_sub, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hm',
      Real.rpow_def_of_pos hX]
  change
    w * refinedAppendixEnvelope u =
      w * refinedAppendixRemainder u +
        if (m : ℝ) ≤ X then
          refinedAppendixJump * (ArithmeticFunction.vonMangoldt m : ℝ) / Real.sqrt X
        else 0
  by_cases h : (m : ℝ) ≤ X
  · simp only [refinedAppendixRemainder, ite_eq_left (hu.mpr h), ite_eq_left h, hweight]
    have hc :
      w * (refinedAppendixJump * (Real.sqrt m / Real.sqrt X)) =
        refinedAppendixJump * (ArithmeticFunction.vonMangoldt m : ℝ) / Real.sqrt X := by
      dsimp only [w]
      calc
        _ =
            refinedAppendixJump * (ArithmeticFunction.vonMangoldt m : ℝ) / Real.sqrt X *
              (Real.sqrt m / Real.sqrt m) :=
          by ring
        _ = _ := by rw [div_self (Real.sqrt_pos.mpr hm').ne', mul_one]
    rw [mul_sub, hc, sub_add_cancel]
  · simp only [refinedAppendixRemainder, ite_eq_right (fun hz ↦ h (hu.mp hz)), ite_eq_right h,
      sub_zero, add_zero]

/-- The support bound permits the Appendix A prime-power sum to be evaluated
over finitely many positive integers, with an explicit truncation. -/
theorem refined_appendix_tsum_eq_sum (S : ℝ) :
    (∑' m : ℕ,
        (ArithmeticFunction.vonMangoldt m / Real.sqrt m) *
          refinedAppendixEnvelope (S - Real.log m)) =
      ∑ m ∈ Finset.Ioc 0 ⌊Real.exp (S + 13 / 2 - 155 / 10 ^ 8)⌋₊,
        (ArithmeticFunction.vonMangoldt m / Real.sqrt m) *
          refinedAppendixEnvelope (S - Real.log m) := by
  apply tsum_eq_sum
  intro m hm
  by_cases hzero : m = 0
  · subst m
    rw [ArithmeticFunction.map_zero, zero_div, zero_mul]
  · have hpos := Nat.pos_of_ne_zero hzero
    have hgt : ⌊Real.exp (S + 13 / 2 - 155 / 10 ^ 8)⌋₊ < m :=
      lt_of_not_ge (fun hle ↦ hm (Finset.mem_Ioc.mpr ⟨hpos, hle⟩))
    have hx := (Nat.floor_lt' hzero).mp hgt
    have hlog := (Real.lt_log_iff_exp_lt (Nat.cast_pos.mpr hpos)).mpr hx
    rw [refined_appendix_envelope_zero_left (by linarith only [hlog]), mul_zero]

/-- At a positive cutoff the entire envelope sum splits into the remainder
sum on its support and the exact Chebyshev jump contribution. -/
theorem refined_appendix_sum_split {X : ℝ} (hX : 0 < X) :
    (∑' m : ℕ,
        (ArithmeticFunction.vonMangoldt m / Real.sqrt m) *
          refinedAppendixEnvelope (Real.log X - Real.log m)) =
      (∑ m ∈ Finset.Ioc 0 ⌊Real.exp (Real.log X + 13 / 2 - 155 / 10 ^ 8)⌋₊,
          (ArithmeticFunction.vonMangoldt m / Real.sqrt m) *
            refinedAppendixRemainder (Real.log X - Real.log m)) +
        refinedAppendixJump * Chebyshev.psi X / Real.sqrt X := by
  let M := Finset.Ioc 0 ⌊Real.exp (Real.log X + 13 / 2 - 155 / 10 ^ 8)⌋₊
  have hcut : ⌊X⌋₊ ≤ ⌊Real.exp (Real.log X + 13 / 2 - 155 / 10 ^ 8)⌋₊ := by
    apply Nat.floor_mono
    calc
      X = Real.exp (Real.log X) := (Real.exp_log hX).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith only)
  have hfilter : M.filter (fun m : ℕ ↦ (m : ℝ) ≤ X) = Finset.Ioc 0 ⌊X⌋₊ := by
    ext m
    simp only [M, Finset.mem_filter, Finset.mem_Ioc, ← Nat.le_floor_iff hX.le]
    exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.trans hcut⟩, h.2⟩⟩
  rw [refined_appendix_tsum_eq_sum]
  calc
    _ =
        ∑ m ∈ M,
          ((ArithmeticFunction.vonMangoldt m / Real.sqrt m) *
              refinedAppendixRemainder (Real.log X - Real.log m) +
            if (m : ℝ) ≤ X then
              refinedAppendixJump * (ArithmeticFunction.vonMangoldt m : ℝ) / Real.sqrt X
            else 0) :=
      Finset.sum_congr rfl
        (fun m hm ↦ refined_appendix_prime_term_split hX (Finset.mem_Ioc.mp hm).1)
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter, hfilter, ← Finset.sum_div, ← Finset.mul_sum]
      rfl

/-- At a positive integer the reflection agrees with the remainder at
the logarithmic argument of the prime-power sum. -/
theorem refined_appendix_zeta_test_nat_log (S : ℝ) {m : ℕ} (hm : 0 < m) :
    refinedAppendixZetaTest S (Real.log m) = refinedAppendixRemainder (S - Real.log m) := by
  rw [refinedAppendixZetaTest, abs_of_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr hm))]

/-- Below the left support endpoint both the envelope and the correction vanish. -/
theorem refined_appendix_remainder_zero_left {u : ℝ} (hu : u < 155 / 10 ^ 8 - 13 / 2) :
    refinedAppendixRemainder u = 0 := by
  have hneg := hu.trans (by norm_num only : (155 / 10 ^ 8 - 13 / 2 : ℝ) < 0)
  rw [refinedAppendixRemainder, refined_appendix_envelope_zero_left hu, ite_eq_right hneg.not_ge,
    sub_zero]

/-- The reflected test has the same finite prime-power cutoff
as the original Appendix A envelope. -/
theorem refined_appendix_zeta_tsum_eq_sum (S : ℝ) :
    (∑' m : ℕ,
        (ArithmeticFunction.vonMangoldt m / Real.sqrt m) * refinedAppendixZetaTest S (Real.log m)) =
      ∑ m ∈ Finset.Ioc 0 ⌊Real.exp (S + 13 / 2 - 155 / 10 ^ 8)⌋₊,
        (ArithmeticFunction.vonMangoldt m / Real.sqrt m) *
          refinedAppendixRemainder (S - Real.log m) := by
  let M := Finset.Ioc 0 ⌊Real.exp (S + 13 / 2 - 155 / 10 ^ 8)⌋₊
  calc
    _ =
        ∑ m ∈ M,
          (ArithmeticFunction.vonMangoldt m / Real.sqrt m) *
            refinedAppendixZetaTest S (Real.log m) :=
      by
      apply tsum_eq_sum
      intro m hm
      by_cases hzero : m = 0
      · subst m
        rw [ArithmeticFunction.map_zero, zero_div, zero_mul]
      · have hpos := Nat.pos_of_ne_zero hzero
        have hgt : ⌊Real.exp (S + 13 / 2 - 155 / 10 ^ 8)⌋₊ < m :=
          lt_of_not_ge (fun hle ↦ hm (Finset.mem_Ioc.mpr ⟨hpos, hle⟩))
        have hlog :=
          (Real.lt_log_iff_exp_lt (Nat.cast_pos.mpr hpos)).mpr ((Nat.floor_lt' hzero).mp hgt)
        rw [refined_appendix_zeta_test_nat_log S hpos,
          refined_appendix_remainder_zero_left (by linarith only [hlog]), mul_zero]
    _ = _ :=
      Finset.sum_congr rfl
        (fun m hm ↦ by rw [refined_appendix_zeta_test_nat_log S (Finset.mem_Ioc.mp hm).1])

/-- In the exact jump decomposition the remainder term is the prime
sum of the even zeta test itself. -/
theorem refined_appendix_sum_split_zeta {X : ℝ} (hX : 0 < X) :
    (∑' m : ℕ,
        (ArithmeticFunction.vonMangoldt m / Real.sqrt m) *
          refinedAppendixEnvelope (Real.log X - Real.log m)) =
      (∑' m : ℕ,
          (ArithmeticFunction.vonMangoldt m / Real.sqrt m) *
            refinedAppendixZetaTest (Real.log X) (Real.log m)) +
        refinedAppendixJump * Chebyshev.psi X / Real.sqrt X := by
  rw [refined_appendix_zeta_tsum_eq_sum, refined_appendix_sum_split hX]

/-- Beyond the right support endpoint the remainder is exactly the
negative of the exponential removed at the origin. -/
theorem refined_appendix_remainder_exp_right {u : ℝ} (hu : 51 ≤ u) :
    refinedAppendixRemainder u = -refinedAppendixJump * Real.exp (-u / 2) := by
  have hpos := (by norm_num only : (0 : ℝ) ≤ 51).trans hu
  have hzero : refinedAppendixEnvelope u = 0 :=
    refined_spline_clip_kernel_zero (Or.inr (by linarith only [hu] : 50 ≤ u - 155 / 10 ^ 8))
  rw [refinedAppendixRemainder, ite_eq_left hpos, hzero, zero_sub, neg_mul]

/-- The removed exponential accounts exactly for the weighted
right-hand tail of the remainder above a logarithmic cutoff of at least 51. -/
theorem refined_appendix_remainder_tail {S : ℝ} (hS : 51 ≤ S) :
    (∫ u in Set.Ioi S, Real.exp (-u / 2) * refinedAppendixRemainder u) =
      -refinedAppendixJump * Real.exp (-S) := by
  have he :
    (∫ u in Set.Ioi S, Real.exp (-u / 2) * refinedAppendixRemainder u) =
      ∫ u in Set.Ioi S, -refinedAppendixJump * Real.exp (-u) := by
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
    intro u hu
    change Real.exp (-u / 2) * refinedAppendixRemainder u = -refinedAppendixJump * Real.exp (-u)
    rw [refined_appendix_remainder_exp_right (hS.trans hu.le), mul_left_comm, ← Real.exp_add,
      show -u / 2 + -u / 2 = -u by ring]
  rw [he, MeasureTheory.integral_const_mul, integral_exp_neg_Ioi]

/-- If every prime through the cutoff passes for a uniform Korselt triple,
the Appendix A noncharacter sum is a lower bound for the actual signed
prime-power sum at the support cutoff. -/
theorem refined_appendix_sum_le_signed {n p q r : ℕ} [NeZero p] [NeZero q] [NeZero r] [NeZero n]
    [Fact p.Prime] [Fact q.Prime] [Fact r.Prime] [Fact (2 < p)] [Fact (2 < q)] [Fact (2 < r)]
    (hn : 1 < n) (ho : Odd n) (hu : UniformKorseltTriple n) (hprod : n = p * q * r) (hp : Odd p)
    (hq : Odd q) (hr : Odd r) {X : ℝ} (hX : 0 < X)
    (hpass : ∀ l : ℕ, l.Prime → (l : ℝ) ≤ X → PrimeTest.StrongMillerRabinPass n (l : ZMod n)) :
    (∑' m : ℕ,
        (ArithmeticFunction.vonMangoldt m / Real.sqrt m) *
          refinedAppendixEnvelope (Real.log X - Real.log m)) ≤
      ∑ m ∈ Finset.Ioc 0 ⌊Real.exp (Real.log X + 13 / 2 - 155 / 10 ^ 8)⌋₊,
        (ArithmeticFunction.vonMangoldt m / Real.sqrt m) *
          (splinePairTrace hp hq hr m *
            refinedSplineTranslatedKernel (155 / 10 ^ 8) (Real.log X - Real.log m)) := by
  rw [refined_appendix_tsum_eq_sum]
  exact
    refined_spline_ukt_sum_ge_envelope hn ho hu hprod hp hq hr hX _ refinedGainCells.toFinset
      (155 / 10 ^ 8) hpass (fun _ hm ↦ (Finset.mem_Ioc.mp hm).1)

end PseudoPrime.PrimeTestBounds.MillerRabin
