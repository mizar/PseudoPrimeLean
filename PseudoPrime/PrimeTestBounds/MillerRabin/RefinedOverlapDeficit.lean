/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedMiddlePrimeSum
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedMiddlePrimeUpper
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedMiddleOverlapMass
import PseudoPrime.PrimeTestBounds.MillerRabin.SplineSignedFourier
import PseudoPrime.AnalyticNumberTheory.Arithmetic.ReciprocalMangoldtIntervalRH
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # A piecewise bound for the low-cutoff correlation deficit -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Height caps for the four ranges of the correlation overlap. The
integration domain shrinks at logarithmic arguments 24, 25, and 26. -/
private noncomputable def overlapHeight (u : ℝ) : ℝ :=
  if u < 24 then 3.36 else if u < 25 then 2.52 else if u < 26 then 1.21 else 0.06

/-- The certified weighted masses bound the height of the correlation on
each of the four ranges beginning at 23. -/
private theorem overlap_height_bound {u : ℝ} (hu : 23 ≤ u) :
    Real.exp (u / 2) * |refinedSplineCorrelation u| ≤ overlapHeight u := by
  unfold overlapHeight
  split
  · exact refined_mid_corr_height_of_mass refined_mid_overlap_mass_certified hu
  rename_i h24
  obtain ⟨hm24, hm25, hm26⟩ := refined_overlap_prefix_masses
  split
  · have h := refined_corr_height_on_prefix hu (by linarith only [le_of_not_gt h24]) hm24
    exact h.trans_eq (by norm_num only)
  rename_i h25
  split
  · have h := refined_corr_height_on_prefix hu (by linarith only [le_of_not_gt h25]) hm25
    exact h.trans_eq (by norm_num only)
  rename_i h26
  have h := refined_corr_height_on_prefix hu (by linarith only [le_of_not_gt h26]) hm26
  exact h.trans_eq (by norm_num only)

/-- Prepending a constant upper bound to a decreasing function preserves
the order across the step. -/
private theorem overlap_step_antitone {edge cap : ℝ} {f : ℝ → ℝ} (hf : Antitone f)
    (hcap : ∀ u, f u ≤ cap) : Antitone (fun u ↦ if u < edge then cap else f u) := by
  intro a b hab
  change (if b < edge then cap else f b) ≤ (if a < edge then cap else f a)
  by_cases ha : a < edge
  · rw [ite_eq_left ha]
    split
    · exact le_rfl
    · exact hcap b
  rw [ite_eq_right ha, ite_eq_right (not_lt_of_ge ((le_of_not_gt ha).trans hab))]
  exact hf hab

/-- The caps decrease as the correlation argument increases. -/
private theorem overlap_height_antitone : Antitone overlapHeight := by
  unfold overlapHeight
  apply overlap_step_antitone
  · apply overlap_step_antitone
    · exact overlap_step_antitone (fun _ _ _ ↦ le_rfl) (fun _ ↦ by norm_num only)
    · intro u
      split <;> norm_num only
  · intro u
    split_ifs <;> norm_num only

/-- On one interval, multiply the upper bound for the reciprocal Mangoldt
sum by the height cap at its left endpoint. -/
private theorem overlap_interval_le (hRH : RiemannHypothesis) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hlog : 23 ≤ Real.log a) (hbLog : Real.log b ≤ 28.25) :
    (∑ m ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊,
        (4 / 3 * overlapHeight (Real.log m)) * (ArithmeticFunction.vonMangoldt m / (m : ℝ))) ≤
      (4 / 3 * overlapHeight (Real.log a)) * (Real.log b - Real.log a + 0.002) := by
  have hC : 0 ≤ 4 / 3 * overlapHeight (Real.log a) := by
    apply mul_nonneg (by norm_num only)
    unfold overlapHeight
    split_ifs <;> norm_num only
  have hM :=
    (abs_lt.mp
        (AnalyticNumberTheory.Arithmetic.reciprocal_mangoldt_interval_error hRH ha hab hlog
          hbLog)).2
  have hsum :
    (∑ m ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, ArithmeticFunction.vonMangoldt m / (m : ℝ)) ≤
      Real.log b - Real.log a + 0.002 := by
    linarith only [hM]
  apply le_trans _ (mul_le_mul_of_nonneg_left hsum hC)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro m hm
  have hfloor := (Finset.mem_Ioc.mp hm).1
  have hm₀ : 0 < m := (Nat.zero_le _).trans_lt hfloor
  have hlogm := Real.log_le_log ha ((Nat.floor_lt' hm₀.ne').mp hfloor).le
  exact
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (overlap_height_antitone hlogm) (by norm_num only))
      (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _))

/-- Under RH and the all-pass hypothesis on a uniform Korselt triple, at
logarithmic cutoffs between 23.5 and 24 the correlation deficit contributes
at most 15 to the upper prime sum. The four intervals reuse the existing
overlap height ticks and the reciprocal Mangoldt bound. -/
public theorem refined_corr_deficit_le_fifteen {n p q r : ℕ} [NeZero n] [NeZero p] [NeZero q]
    [NeZero r] [Fact p.Prime] [Fact q.Prime] [Fact r.Prime] [Fact (2 < p)] [Fact (2 < q)]
    [Fact (2 < r)] (hRH : RiemannHypothesis) (hn : 1 < n) (ho : Odd n) (hu : UniformKorseltTriple n)
    (hprod : n = p * q * r) (hp : Odd p) (hq : Odd q) (hr : Odd r) {X : ℝ} (hX : 0 < X)
    (hS : 23.5 ≤ Real.log X) (hU : Real.log X ≤ 24)
    (hpass : ∀ l : ℕ, l.Prime → (l : ℝ) ≤ X → PrimeTest.StrongMillerRabinPass n (l : ZMod n)) :
    2 * refinedMidCorrDeficit hp hq hr ≤ 15 := by
  let f (m : ℕ) :=
    (4 / 3 * overlapHeight (Real.log m)) * (ArithmeticFunction.vonMangoldt m / (m : ℝ))
  have h :=
    refined_mid_corr_deficit_weighted hn ho hu hprod hp hq hr hX hpass
      (fun u hu' ↦ overlap_height_bound (by linarith only [hS, hu'.1]))
  change refinedMidCorrDeficit hp hq hr ≤ ∑ m ∈ Finset.Ioc ⌊X⌋₊ ⌊Real.exp (113 / 4)⌋₊, f m at h
  have h₁ : X ≤ Real.exp 24 := by
    rw [← Real.exp_log hX]; exact Real.exp_le_exp.mpr hU
  have h₂ : Real.exp 24 ≤ Real.exp 25 := Real.exp_le_exp.mpr (by norm_num only)
  have h₃ : Real.exp 25 ≤ Real.exp 26 := Real.exp_le_exp.mpr (by norm_num only)
  have h₄ : Real.exp 26 ≤ Real.exp (113 / 4) := Real.exp_le_exp.mpr (by norm_num only)
  have e₁ := Nat.floor_mono h₁
  have e₂ := Nat.floor_mono h₂
  have e₃ := Nat.floor_mono h₃
  have e₄ := Nat.floor_mono h₄
  rw [← Finset.sum_Ioc_consecutive f (e₁.trans (e₂.trans e₃)) e₄, ←
    Finset.sum_Ioc_consecutive f (e₁.trans e₂) e₃, ← Finset.sum_Ioc_consecutive f e₁ e₂] at h
  have hm₁ :=
    overlap_interval_le hRH hX h₁ (by linarith only [hS])
      (by
        rw [Real.log_exp]; norm_num only)
  have hm₂ :=
    overlap_interval_le hRH (Real.exp_pos _) h₂
      (by
        rw [Real.log_exp]; norm_num only)
      (by
        rw [Real.log_exp]; norm_num only)
  have hm₃ :=
    overlap_interval_le hRH (Real.exp_pos _) h₃
      (by
        rw [Real.log_exp]; norm_num only)
      (by
        rw [Real.log_exp]; norm_num only)
  have hm₄ :=
    overlap_interval_le hRH (Real.exp_pos _) h₄
      (by
        rw [Real.log_exp]; norm_num only)
      (by
        rw [Real.log_exp]; norm_num only)
  have hcap := overlap_height_antitone hS
  have hfirst :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcap (by norm_num only : (0 : ℝ) ≤ 4 / 3))
      (by
        rw [Real.log_exp]; linarith only [hU] : 0 ≤ Real.log (Real.exp 24) - Real.log X + 0.002)
  have hm₁' := hm₁.trans hfirst
  simp only [Real.log_exp] at hm₁' hm₂ hm₃ hm₄
  rw [show overlapHeight 23.5 = 3.36 by norm_num only [overlapHeight, ite_true]] at hm₁'
  rw [show overlapHeight 24 = 2.52 by norm_num only [overlapHeight, ite_true, ite_false]] at hm₂
  rw [show overlapHeight 25 = 1.21 by norm_num only [overlapHeight, ite_true, ite_false]] at hm₃
  rw [show overlapHeight 26 = 0.06 by norm_num only [overlapHeight, ite_false]] at hm₄
  dsimp only [f] at h
  linarith only [h, hm₁', hm₂, hm₃, hm₄, hS]

end PseudoPrime.PrimeTestBounds.MillerRabin
