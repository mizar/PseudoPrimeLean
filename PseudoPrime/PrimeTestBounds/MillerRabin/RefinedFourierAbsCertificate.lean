/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module
public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineFourierBounds
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineFourierBounds

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedAbsBlock
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedAbsBlock
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineSamples

/-! # Interpreting the numerical Fourier certificate -/

public section
namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- A nonnegative height stays nonnegative and decreases under the rounded decay step.
The drop controls twice the endpoint height sum, up to one rounding allowance. -/
private theorem rounded_decay_step {a : ℤ} (ha : 0 ≤ a) :
    let b := refinedRoundQuotient (40959 * a) 40961
    0 ≤ b ∧ b ≤ a ∧ 2 * (a + b) ≤ 81922 * (a - b) + 40961 := by
  dsimp only
  let b := refinedRoundQuotient (40959 * a) 40961
  have he := abs_le.mp (refined_round_error_le (40959 * a) (d := 40961) (by decide))
  simp only [Int.cast_mul, Int.cast_ofNat, Nat.cast_ofNat] at he
  have haQ : (0 : ℚ) ≤ (a : ℚ) := by exact_mod_cast ha
  have h₁ : (-1 : ℚ) < (b : ℚ) := by linarith only [he.1, haQ]
  have h₂ : (b : ℚ) < (a : ℚ) + 1 := by linarith only [he.2, haQ]
  have h₁Z : (-1 : ℤ) < b := by exact_mod_cast h₁
  have h₂Z : b < a + 1 := by exact_mod_cast h₂
  refine ⟨Int.add_one_le_iff.mpr h₁Z, Int.lt_add_one_iff.mp h₂Z, ?_⟩
  have hbQ : (b : ℚ) ≤ (a : ℚ) := Int.cast_le.mpr (Int.lt_add_one_iff.mp h₂Z)
  have h₃ : 2 * ((a : ℚ) + (b : ℚ)) ≤ 81922 * ((a : ℚ) - (b : ℚ)) + 40961 := by
    linarith only [he.2, hbQ]
  exact_mod_cast h₃

/-- Apply the rounded decay inequalities to an interior cell or to the final drop to zero. -/
private theorem spline_decay_step {i : ℕ} (hi : 66561 ≤ i) (hend : i + 1 ≤ 289280)
    (ha : 0 ≤ refinedSplineSample i) :
    0 ≤ refinedSplineSample (i + 1) ∧ refinedSplineSample (i + 1) ≤ refinedSplineSample i ∧
      2 * (refinedSplineSample i + refinedSplineSample (i + 1)) ≤
        81922 * (refinedSplineSample i - refinedSplineSample (i + 1)) + 40961 := by
  rcases lt_or_eq_of_le hend with h | h
  · rw [refined_spline_sample_decay hi h]
    exact rounded_decay_step ha
  · rw [h, refined_spline_end_zero]
    exact ⟨le_rfl, ha, by linarith only [ha]⟩

/-- Sum the decay inequalities over consecutive cells starting at a nonnegative height.
The height drops telescope in both the variation identity and the absolute height bound. -/
private theorem refined_abs_decay_bounds {i n : ℕ} (hi : 66561 ≤ i) (hend : i + n ≤ 289280)
    (ha : 0 ≤ refinedSplineSample i) :
    let p := refinedAbsBlock i (refinedSplineSample i) n
    p.1 = refinedSplineSample i - refinedSplineSample (i + n) ∧
      2 * p.2.1 ≤
        81922 * (refinedSplineSample i - refinedSplineSample (i + n)) + 40961 * (n : ℤ) := by
  dsimp only
  induction n generalizing i with
  | zero =>
    simp only [refinedAbsBlock, sub_self, Nat.cast_zero, mul_zero, add_zero, le_rfl, and_self]
  | succ n ih =>
    have hend' : i + 1 + n ≤ 289280 := (Nat.add_right_comm i 1 n).symm ▸ hend
    obtain ⟨hb, hab, hs⟩ := spline_decay_step hi ((Nat.le_add_right _ _).trans hend') ha
    obtain ⟨hv, hm⟩ := ih (hi.trans (Nat.le_succ i)) hend' hb
    rw [refinedAbsBlock, refined_abs_next_eq]
    dsimp only
    rw [abs_of_nonpos (sub_nonpos.mpr hab), abs_of_nonneg ha, abs_of_nonneg hb, hv,
      Nat.add_right_comm i 1 n, Nat.cast_succ]
    rw [Nat.add_right_comm i 1 n] at hm
    have hc : refinedSplineSample (i + (n + 1)) = refinedSplineSample (i + n + 1) :=
      congrArg refinedSplineSample (Nat.add_assoc i n 1).symm
    rw [hc]
    constructor
    · rw [neg_sub]
      exact sub_add_sub_cancel (refinedSplineSample i) (refinedSplineSample (i + 1))
        (refinedSplineSample (i + n + 1))
    · linarith only [hs, hm]

/-- Evaluate the terminal drop and the rounding allowance on the entire decay region. -/
private theorem refined_abs_tail_bounds :
    (refinedAbsBlock 66561 304696347018533 222719).1 = 304696347018533 ∧
    2 * (refinedAbsBlock 66561 304696347018533 222719).2.1 ≤ 24961334149575053385 := by
  have hstart : 0 ≤ refinedSplineSample 66561 :=
    refined_spline_bridge.symm ▸ (by decide : (0 : ℤ) ≤ 304696347018533)
  have h := refined_abs_decay_bounds (i := 66561) (n := 222719) le_rfl (by decide) hstart
  change _ ∧ _ at h
  rw [show 66561 + 222719 = 289280 by decide, refined_spline_bridge,
    refined_spline_end_zero] at h
  exact h

/-- Bound the variation and the absolute heights of the whole grid from the checked prefix
and the telescoping bounds for the remaining cells. -/
private theorem refined_fourier_totals_of_prefix
    (hv : (refinedAbsBlock 0 0 66561).1 ≤ 1735303652981467)
    (hs : (refinedAbsBlock 0 0 66561).2.1 ≤ 56946532925212473307) :
    refinedSplineVariation ≤ 2040000000000000 ∧
      refinedSplineAbsHeights ≤ 69427200000000000000 := by
  have hp : (refinedAbsBlock 0 0 66561).2.2 = 304696347018533 := by
    have he := congrArg (fun p : ℤ × ℤ × ℤ ↦ p.2.2) (refined_abs_block_eq 0 66561)
    simpa only [refined_spline_start_zero, Nat.zero_add, refined_spline_bridge] using he
  have hjoin := refined_abs_block_append 0 66561 222719 0
  dsimp only at hjoin
  rw [Nat.zero_add, hp] at hjoin
  have hwhole := refined_abs_block_eq 0 289280
  rw [refined_spline_start_zero] at hwhole
  have hV := congrArg (fun p : ℤ × ℤ × ℤ ↦ p.1) hwhole
  have hA := congrArg (fun p : ℤ × ℤ × ℤ ↦ p.2.1) hwhole
  simp only [Nat.zero_add] at hV hA
  change (refinedAbsBlock 0 0 289280).1 = refinedSplineVariation at hV
  change (refinedAbsBlock 0 0 289280).2.1 = refinedSplineAbsHeights at hA
  rw [hjoin] at hV hA
  dsimp only at hV hA
  rw [refined_abs_tail_bounds.1] at hV
  have hV' : refinedSplineVariation ≤ 2040000000000000 := by
    rw [← hV]
    linarith only [hv]
  have hA' : refinedSplineAbsHeights ≤ 69427200000000000000 := by
    rw [← hA]
    linarith only [hs, refined_abs_tail_bounds.2]
  exact ⟨hV', hA'⟩

/-- Given upper bounds on both absolute totals through the bridge, obtain Fourier
decay with coefficient 7.44 at every real frequency by bounding the remaining cells
analytically. The numerical certificate can stop at the bridge. -/
theorem refined_correlation_decay_of_prefix
    (hv : (refinedAbsBlock 0 0 66561).1 ≤ 1735303652981467)
    (hs : (refinedAbsBlock 0 0 66561).2.1 ≤ 56946532925212473307) :
    ∀ t : ℝ, ‖splineAngularFourier refinedSplineCorrelation t‖ ≤ 7.44 / (1 / 4 + t ^ 2) := by
  obtain ⟨hV', hA'⟩ := refined_fourier_totals_of_prefix hv hs
  apply refined_correlation_decay_of_bounds
  · intro t
    refine (refined_fourier_le_abs_heights t).trans ?_
    have h : (refinedSplineAbsHeights : ℝ) ≤ 69427200000000000000 := by exact_mod_cast hA'
    linarith only [h]
  · intro t
    refine (refined_fourier_le_variation t).trans ?_
    have h : (refinedSplineVariation : ℝ) ≤ 2040000000000000 := by exact_mod_cast hV'
    linarith only [h]

end PseudoPrime.PrimeTestBounds.MillerRabin
