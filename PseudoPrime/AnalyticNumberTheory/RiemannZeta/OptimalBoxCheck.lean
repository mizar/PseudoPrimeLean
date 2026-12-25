/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalPackedBand

/-! # Rational bounds for the mass and separation of the boxes -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Rounding down to twelve decimal places keeps denominator
growth bounded when thousands of reciprocal masses are added. -/
@[expose]
def phaseFloor (q : ℚ) : ℚ :=
  (⌊q * 10 ^ 12⌋ : ℤ) / (10 ^ 12 : ℚ)

/-- The two rational endpoints enclose q with width 10^(-12). -/
private theorem phase_floor_bounds (q : ℚ) : phaseFloor q ≤ q ∧ q ≤ phaseFloor q + 1 / 10 ^ 12 := by
  rw [phaseFloor, ← add_div, div_le_iff₀ (by norm_num only : (0 : ℚ) < 10 ^ 12),
    le_div_iff₀ (by norm_num only : (0 : ℚ) < 10 ^ 12)]
  exact ⟨Int.floor_le _, (Int.lt_floor_add_one _).le⟩

/-- Check the adjacent gaps, lower bound on ordinates, two total
masses and curvature using rational data. Subtracting twice the radius
per index reduces interval separation to strict monotonicity. -/
@[expose]
def phaseBoxCheck {n : ℕ} (r : Fin (n + 1) → ℚ) (M D : ℚ) : Bool :=
  let f := fun i ↦ r i - i.val * (2 / 1000000 : ℚ)
  decide
    ((∀ i, 14 ≤ r i) ∧
      (∀ i : Fin n, f i.castSucc < f i.succ) ∧
      M ≤ (∑ i, phaseFloor (2 / (r i + 1 / 1000000))) ∧
      (∑ i, 2 * (r i + 1 / 1000000)) ≤ D ∧
      (∑ i, (phaseFloor (2 / (r i - 1 / 1000000)) + 1 / 10 ^ 12)) ≤ 7428 / 1000)

/-- Adjacent comparisons of the shifted centers imply strict
separation for every ordered pair of radius 10^(-6) boxes. -/
private theorem phase_box_gaps {n : ℕ} {r : Fin (n + 1) → ℚ}
    (h : StrictMono (fun i ↦ r i - i.val * (2 / 1000000 : ℚ))) {i j : Fin (n + 1)} (hij : i < j) :
    (r i : ℝ) + 0.000001 < (r j : ℝ) - 0.000001 := by
  have ht := (Rat.cast_lt (K := ℝ)).mpr (h hij)
  have hu := (Nat.cast_le (α := ℝ)).mpr (show i.val + 1 ≤ j.val from hij)
  simp only [Rat.cast_sub, Rat.cast_mul, Rat.cast_natCast, Rat.cast_div, Rat.cast_ofNat] at ht
  rw [Nat.cast_add, Nat.cast_one] at hu
  linarith only [ht, hu]

/-- All scalar conditions in the zero boxes follow from the
rational test. Only existence of one zero inside each box remains. -/
theorem phase_boxes_of_check {n : ℕ} {r : Fin (n + 1) → ℚ} {M D : ℚ}
    (h : phaseBoxCheck r M D = true)
    (hz :
      ∀ i,
        ∃ g : ℝ,
          |g - (r i : ℝ)| ≤ 0.000001 ∧ riemannZeta (((1 / 2 : ℝ) : ℂ) + (g : ℂ) * Complex.I) = 0) :
    PhaseBoxes (fun i ↦ (r i : ℝ)) M D := by
  simp only [phaseBoxCheck, decide_eq_true_eq] at h
  obtain ⟨hr, hs, hm, hd, hu⟩ := h
  refine
    ⟨fun i ↦ ?_, fun _ _ hlt ↦ phase_box_gaps (Fin.strictMono_iff_lt_succ.mpr hs) hlt, hz, ?_, ?_,
      ?_⟩
  · simpa only [Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr (hr i)
  · have ht :=
      hm.trans (Finset.sum_le_sum fun i _ ↦ (phase_floor_bounds (2 / (r i + 1 / 1000000))).1)
    have he := (Rat.cast_le (K := ℝ)).mpr ht
    norm_num only [Rat.cast_sum, Rat.cast_div, Rat.cast_add, Rat.cast_one, Rat.cast_ofNat] at he ⊢
    exact he
  · have he := (Rat.cast_le (K := ℝ)).mpr hd
    norm_num only [Rat.cast_sum, Rat.cast_mul, Rat.cast_div, Rat.cast_add, Rat.cast_one,
      Rat.cast_ofNat] at he ⊢
    exact he
  · have ht :=
      (Finset.sum_le_sum fun i _ ↦ (phase_floor_bounds (2 / (r i - 1 / 1000000))).2).trans hu
    have he := (Rat.cast_le (K := ℝ)).mpr ht
    norm_num only [Rat.cast_sum, Rat.cast_div, Rat.cast_sub, Rat.cast_one, Rat.cast_ofNat] at he ⊢
    exact he

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
