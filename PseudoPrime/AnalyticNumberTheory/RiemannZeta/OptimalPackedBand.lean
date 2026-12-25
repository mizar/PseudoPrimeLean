/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalPhaseMove

/-! # Transferring phase bounds from centers to zeros -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- The finite phase input consists of distinct positive critical-line
zeros, a reciprocal lower bound, a height budget D and a uniform signed
phase estimate. No assertion of simplicity or completeness is required. -/
@[expose]
def BandData {n : ℕ} (g : Fin n → ℝ) (A B M P D : ℝ) : Prop :=
  StrictMono g ∧
    (∀ i, 0 < g i) ∧
    (∀ i, riemannZeta (((1 / 2 : ℝ) : ℂ) + (g i : ℂ) * Complex.I) = 0) ∧
    M ≤ (∑ i, 2 / g i) ∧ (∑ i, 2 * g i) ≤ D ∧ ∀ z : ℝ, A ≤ z → z ≤ B → |zeroHeadPhase g z| ≤ P

/-- Numerical requirements on n center ordinates. Their boxes of
radius 10^(-6) are ordered and contain actual critical-line zeros.
The upper endpoints control the mass lower bound and curvature,
and the lower endpoints control the displacement loss. -/
@[expose]
def PhaseBoxes {n : ℕ} (r : Fin n → ℝ) (M D : ℝ) : Prop :=
  (∀ i, 14 ≤ r i) ∧
    (∀ i j, i < j → r i + 0.000001 < r j - 0.000001) ∧
    (∀ i,
      ∃ g : ℝ, |g - r i| ≤ 0.000001 ∧ riemannZeta (((1 / 2 : ℝ) : ℂ) + (g : ℂ) * Complex.I) = 0) ∧
    M ≤ (∑ i, 2 / (r i + 0.000001)) ∧
    (∑ i, 2 * (r i + 0.000001)) ≤ D ∧ (∑ i, 2 / (r i - 0.000001)) ≤ 7.428

/-- Transfer the uniform phase estimate for the centers to an
ordered list of actual zeros in their boxes. The phase budget P
includes the displacement over the entire interval [a,b]. -/
theorem band_of_phase_boxes {n : ℕ} {r : Fin n → ℝ} {a b M D P C : ℝ} (hb : PhaseBoxes r M D)
    (ha : 0 ≤ a) (hp : C + 0.000001 * (b + 1) * 7.428 ≤ P)
    (hc : ∀ v, a ≤ v → v ≤ b → |zeroHeadPhase r v| ≤ C) :
    ∃ g : Fin n → ℝ, BandData g a b M P D := by
  obtain ⟨hr, hs, hz, hm, hd, hu⟩ := hb
  choose g hg he using hz
  have hl (i) : 0 < r i - 0.000001 := by linarith only [hr i]
  have h₁ (i) : r i - 0.000001 ≤ g i := by linarith only [(abs_le.mp (hg i)).1]
  have h₂ (i) : g i ≤ r i + 0.000001 := by linarith only [(abs_le.mp (hg i)).2]
  have hpos (i) := (hl i).trans_le (h₁ i)
  refine ⟨g, fun i j h ↦ (h₂ i).trans_lt ((hs i j h).trans_le (h₁ j)), hpos, he, ?_, ?_, ?_⟩
  · exact
      hm.trans (Finset.sum_le_sum fun i _ ↦ div_le_div_of_nonneg_left zero_le_two (hpos i) (h₂ i))
  · exact (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (h₂ i) zero_le_two).trans hd
  · intro v hv ht
    have hu' := phase_centers_move (v := v) hr hl h₁ hg hu
    rw [abs_of_nonneg (ha.trans hv)] at hu'
    have hw := abs_add_le (zeroHeadPhase g v - zeroHeadPhase r v) (zeroHeadPhase r v)
    rw [sub_add_cancel] at hw
    linarith only [hw, hu', hc v hv ht, hp, ht]

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
