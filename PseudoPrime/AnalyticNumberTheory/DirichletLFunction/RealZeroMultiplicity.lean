/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.DirichletLFunction.ZeroCounting
import PseudoPrime.AnalyticNumberTheory.DirichletLFunction.CompletedZeroPole
import PseudoPrime.AnalyticNumberTheory.DirichletLFunction.RealPairedEuler
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.MainIntegral

/-! # Multiplicity of real zeros near one for a fixed character -/

namespace PseudoPrime.AnalyticNumberTheory.DirichletLFunction

/-- For the shift `1 + 1 / (4 log T)`, regularize the zeta logarithmic
derivative by its pole. The remainder is bounded by the absolute value of
the Euler–Mascheroni constant plus one for sufficiently large `T`. -/
private theorem zeta_shift_budget_eventually :
    ∀ᶠ T : ℕ in Filter.atTop,
      let σ := (1 : ℝ) + (1 / 4) / Real.log T
      1 < σ ∧ σ ≤ 2 ∧
        -(logDeriv riemannZeta (σ : ℂ)).re ≤
          4 * Real.log T + |Real.eulerMascheroniConstant| + 1 := by
  let σ : ℕ → ℝ := fun T ↦ 1 + (1 / 4) / Real.log T
  have hlog := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hη := ((tendsto_inv_atTop_zero : Filter.Tendsto (fun t : ℝ ↦ t⁻¹)
    Filter.atTop (nhds 0)).comp hlog).const_mul (1 / 4)
  have hto : Filter.Tendsto σ Filter.atTop (nhds 1) := by
    simpa only [σ, div_eq_mul_inv, Function.comp_apply, add_zero, mul_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).add hη
  have hwithin : ∀ᶠ T : ℕ in Filter.atTop, σ T ∈ Set.Ioi 1 :=
    (hlog.eventually_gt_atTop 0).mono fun T hT ↦
      lt_add_of_pos_right 1 (div_pos (by norm_num only : (0 : ℝ) < 1 / 4) hT)
  have hto' := tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within σ hto hwithin
  have hζ := (RiemannZeta.tendsto_logDeriv_zeta_add_inv_sub_one.comp hto').eventually
    (eventually_gt_nhds (sub_lt_self Real.eulerMascheroniConstant (zero_lt_one' ℝ)))
  filter_upwards [hζ, hwithin, hlog.eventually_ge_atTop 1] with T hz hσ hT
  have hlogpos : 0 < Real.log T := zero_lt_one.trans_le hT
  have hσ₂ : σ T ≤ 2 := by
    have hη₁ := (div_le_iff₀ hlogpos).mpr (show (1 / 4 : ℝ) ≤ 1 * Real.log T by
      rw [one_mul]
      exact (by norm_num only : (1 / 4 : ℝ) ≤ 1).trans hT)
    change 1 + (1 / 4 : ℝ) / Real.log T ≤ 2
    linarith only [hη₁]
  have hi : (σ T - 1)⁻¹ = 4 * Real.log T := by
    dsimp only [σ]
    rw [add_sub_cancel_left, inv_div]
    ring
  change Real.eulerMascheroniConstant - 1 <
    (logDeriv riemannZeta ((σ T : ℝ) : ℂ)).re + (σ T - 1)⁻¹ at hz
  rw [hi] at hz
  exact ⟨hσ, hσ₂, by linarith only [hz, neg_abs_le Real.eulerMascheroniConstant]⟩

/-- A real zero within `1 / (16 L)` of one contributes at least `3 L`
at the test point `1 + 1 / (4 L)`, for positive `L`. -/
private theorem close_real_pole_lower {L x : ℝ}
    (hL : 0 < L) (hx : x < 1) (hclose : 1 - (1 / 16) / L ≤ x) :
    3 * L ≤ 1 / (1 + (1 / 4) / L - x) := by
  have hden := sub_pos.mpr (hx.trans
    (lt_add_of_pos_right 1 (div_pos (by norm_num only : (0 : ℝ) < 1 / 4) hL)))
  have hgap : 1 + (1 / 4) / L - x ≤ (5 / 16) / L := by
    rw [show (5 / 16 : ℝ) = 1 / 4 + 1 / 16 by norm_num only, add_div]
    linarith only [hclose]
  apply (le_div_iff₀ hden).2
  calc
    _ ≤ (3 * L) * ((5 / 16) / L) :=
      mul_le_mul_of_nonneg_left hgap (mul_nonneg (by norm_num only) hL.le)
    _ = 3 * (((5 / 16) / L) * L) := by ring
    _ = 3 * (5 / 16) := by rw [div_mul_cancel₀ _ hL.ne']
    _ ≤ 1 := by norm_num only

/-- Uniformly over primitive nonprincipal characters of modulus at most `T`,
a finite set of real zeros within `1 / (16 log T)` of one has total analytic
multiplicity at most one for sufficiently large `T`. The paired Euler sum
bounds the ordinary logarithmic derivative by a single zeta pole. -/
private theorem eventually_real_zero_mass_le_one :
    ∀ᶠ T : ℕ in Filter.atTop, ∀ q : ℕ, ∀ [NeZero q], 2 ≤ q → q ≤ T →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → χ ≠ 1 → ∀ S : Finset ℂ,
        (∀ ρ ∈ S, χ.completedLFunction ρ = 0 ∧ ρ.im = 0 ∧
          1 - (1 / 16) / Real.log T ≤ ρ.re) →
        (∑ ρ ∈ S, analyticOrderNatAt χ.completedLFunction ρ) ≤ 1 := by
  let B := 4 + 109 * (Real.log 4 + 1) + 54 * (Real.log 2 + 1) + |Real.eulerMascheroniConstant| + 1
  have hlog := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [zeta_shift_budget_eventually, hlog.eventually_gt_atTop B,
    hlog.eventually_ge_atTop 1] with T hζ hbig hT
  intro q _ hq hqT χ hp hn S hS
  let L := Real.log T
  let σ := 1 + (1 / 4 : ℝ) / L
  have hL : 0 < L := zero_lt_one.trans_le hT
  have hχ := neg_real_logDeriv_pair_nonneg χ hζ.1
  rw [DirichletCharacter.LFunction_modOne_eq] at hχ
  have hup := ordinary_zero_poles_at_ordinate hq hp hn (inv_ne_one.mpr hn)
    (show 1 < (σ : ℂ).re by rw [Complex.ofReal_re]; exact hζ.1)
    (show (σ : ℂ).re ≤ 2 by rw [Complex.ofReal_re]; exact hζ.2.1)
    S (fun ρ hρ ↦ ⟨(hS ρ hρ).1, (Complex.ofReal_im _).trans (hS ρ hρ).2.1.symm⟩)
  simp only [Complex.ofReal_re, Complex.ofReal_im, abs_zero, mul_zero, zero_add] at hup
  have hqlog : Real.log q ≤ L :=
    Real.log_le_log (Nat.cast_pos.mpr (zero_lt_two.trans_le hq)) (Nat.cast_le.mpr hqT)
  have hz := hζ.2.2
  have hbudget :
      (∑ ρ ∈ S, (analyticOrderNatAt χ.completedLFunction ρ : ℝ) * (1 / (σ - ρ.re))) ≤
        5 * L + B := by
    change -(logDeriv riemannZeta (σ : ℂ)).re ≤
      4 * L + |Real.eulerMascheroniConstant| + 1 at hz
    dsimp only [B]
    linarith only [hup, hχ, hz, hqlog]
  have hlower :
      (∑ ρ ∈ S, (analyticOrderNatAt χ.completedLFunction ρ : ℝ)) * (3 * L) ≤
        ∑ ρ ∈ S, (analyticOrderNatAt χ.completedLFunction ρ : ℝ) * (1 / (σ - ρ.re)) := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun ρ hρ ↦
      mul_le_mul_of_nonneg_left
        (close_real_pole_lower hL (completedLFunction_zero_re_lt_one hn (hS ρ hρ).1)
          (hS ρ hρ).2.2) (Nat.cast_nonneg _)
  by_contra h
  have htwo : (2 : ℝ) ≤ (∑ ρ ∈ S, (analyticOrderNatAt χ.completedLFunction ρ : ℝ)) := by
    rw [← Nat.cast_sum]
    exact_mod_cast (Nat.succ_le_of_lt (lt_of_not_ge h))
  have hm := (mul_le_mul_of_nonneg_right htwo (mul_nonneg (by norm_num only) hL.le)).trans
    (hlower.trans hbudget)
  change B < L at hbig
  linarith only [hm, hbig]

/-- For sufficiently large `T`, each primitive nonprincipal character of
modulus at most `T` has at most one completed real zero occurrence in
`[1 - 1 / (16 log T), 1]`, counting analytic multiplicity.
Restrict the finite zero-sum bound to the height-zero rectangle. -/
public theorem eventually_real_slice_card_le_one :
    ∀ᶠ T : ℕ in Filter.atTop, ∀ q : ℕ, ∀ [NeZero q], 2 ≤ q → q ≤ T →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → ∀ hn : χ ≠ 1,
        (completedZeroMultiplicityOccurrences χ hn ((1 - (1 / 16) / Real.log T : ℝ) : ℂ) 1).card ≤
          1 := by
  have hlog := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_real_zero_mass_le_one, hlog.eventually_ge_atTop 0] with T hmass hT
  intro q _ hq hqT χ hp hn
  let σ := 1 - (1 / 16 : ℝ) / Real.log T
  have hσ : σ ≤ 1 := sub_le_self _ (div_nonneg (by norm_num only) hT)
  have hcount : completedMultiplicityCount χ hn (σ : ℂ) 1 ≤ 1 := by
    unfold completedMultiplicityCount
    have h := hmass q hq hqT χ hp hn (completedZerosInRectangle χ hn (σ : ℂ) 1) ?_
    · exact_mod_cast h
    intro ρ hρ
    obtain ⟨hbox, hzero⟩ := (mem_completedZerosInRectangle_iff (hχ := hn)).mp hρ
    rw [completedRectangleBox, Rectangle.rectangleClosedBox, Complex.mem_reProdIm] at hbox
    simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im,
      Set.uIcc_of_le hσ, Set.uIcc_self, Set.mem_singleton_iff] at hbox
    exact ⟨hzero, hbox.2, hbox.1.1⟩
  rw [completedMultiplicityCount_eq_card] at hcount
  exact_mod_cast hcount

end PseudoPrime.AnalyticNumberTheory.DirichletLFunction
