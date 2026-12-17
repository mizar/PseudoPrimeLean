/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortArcRat

/-! # Endpoint certificates for the complete moving intervals -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- At mesh index k, height A is admissible and R bounds the exponential
at half the cut. Adjacent cells share this endpoint certificate. -/
def ArcPoint (k : ℕ) (A R : ℚ) : Prop :=
  100 ≤ A ∧ Real.exp ((k : ℝ) / 100 / 2) ≤ R ∧ Real.exp (k / 100) ≤ (A : ℝ) ^ 2 * fixedShortCoeff A

/-- Check the half exponential by its reciprocal and the height
coefficient by a rational logarithm bound at the indicated scale. -/
theorem arc_point (k : ℕ) (A R : ℚ) (j : ℕ) (ha : 100 ≤ A) (hr : 0 ≤ R)
    (he : (gammaScale : ℚ) ≤ R * (tailRatio k).1)
    (hc :
      Analysis.rationalLogIntervalCheck (1 + A / (5569 / 1000)) j 32 0
          ((2713 / 10000 - R ^ 2 / A ^ 2) * A / (361 / 125)) =
        true) :
    ArcPoint k A R := by
  have h :=
    (arc_grid_exp k 0 R le_rfl hr
        (by
          rw [zero_mul]; exact Nat.cast_nonneg _)
        he).2
  exact ⟨ha, h, arc_cutoff (lt_of_lt_of_le (by norm_num only) ha) j h hc⟩

/-- Constant rational price valid for every cut on a full mesh cell.
Use the finite psi bound up to knot 1381, then the RH logarithm floors
on the two higher moving ranges. -/
def arcPrice (k : ℕ) : ℚ :=
  let b := ((k : ℚ) + 1) / 100
  let c : ℚ := if 1666 ≤ k then 2812 / 1000 else if 1543 ≤ k then 2736 / 1000 else 2734 / 1000
  if k ≤ 1380 then -(179 / 250) else -(b * (b - 4 * c + 81 / 10) / (25132 / 1000))

/-- On a full moving cell, choose the finite or RH bound according
to the left index. No pointwise check is needed inside the cell. -/
theorem arc_price_le (hrh : RiemannHypothesis) {k : ℕ} (hk : 1210 ≤ k) (hc : k ≤ 1380 ∨ 1540 ≤ k)
    {t : ℝ} (ht : t ∈ Set.Icc ((k : ℝ) / 100) (((k : ℝ) + 1) / 100)) :
    (arcPrice k : ℝ) ≤ correctedPsiError t := by
  unfold arcPrice
  dsimp only
  split
  · next h =>
      have hl : (1210 : ℝ) ≤ k := by exact_mod_cast hk
      have hu : (k : ℝ) ≤ 1380 := by exact_mod_cast h
      norm_num only
      exact
        (le_of_eq (by norm_num only : -(179 / 250 : ℝ) = -0.716)).trans
          (corrected_million (by linarith only [hl, ht.1]) (by linarith only [hu, ht.2]))
  · next h =>
      have hl : (1540 : ℝ) ≤ k := by exact_mod_cast hc.resolve_left h
      apply le_trans _ (corrected_cell hrh (by linarith only [hl]) ht.1 ht.2)
      have ha : 16.66 ≤ (k : ℝ) / 100 ↔ 1666 ≤ k := by
        rw [le_div_iff₀ (by norm_num only), show (16.66 : ℝ) * 100 = ↑(1666 : ℕ) by norm_num only]
        exact Nat.cast_le
      have hb : 15.43 ≤ (k : ℝ) / 100 ↔ 1543 ≤ k := by
        rw [le_div_iff₀ (by norm_num only), show (15.43 : ℝ) * 100 = ↑(1543 : ℕ) by norm_num only]
        exact Nat.cast_le
      apply le_of_eq
      simp only [fixedPsiLogFloor, ha, hb]
      split
      · push_cast
        norm_num only
      · split <;> push_cast <;> norm_num only

end PseudoPrime.PrimeTestBounds.MillerRabin
