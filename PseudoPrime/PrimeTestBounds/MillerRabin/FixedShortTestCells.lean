/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLowTests

/-! # Propagating the low character tests across a closed interval -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Enlarging the cutoff only replaces a minimum by its first entry.
This holds for every real multiplier and every signed test. -/
theorem trace_mass_mono (r : ℝ) (f : ℝ → ℝ) (N : ℕ) {X Y : ℝ} (hx : X ≤ Y) :
    traceMass r X f N ≤ traceMass r Y f N := by
  apply Finset.sum_le_sum
  intro m _
  unfold directTrace
  by_cases hm : (m.minFac : ℝ) ≤ X
  · rw [ite_eq_left hm, ite_eq_left (hm.trans hx)]
  rw [ite_eq_right hm]
  split
  · exact min_le_left _ _
  · exact le_rfl

/-- A single-character test at an upper height and lower cutoff works
throughout the corresponding rectangle by monotonicity of the trace. -/
theorem SingleMassAbove.weaken {b : ℕ} {L U X Y : ℝ} (h : SingleMassAbove b U X) (hl : L ≤ U)
    (hx : X ≤ Y) : SingleMassAbove b L Y := by
  obtain ⟨f, N, hf, hm⟩ := h
  exact ⟨f, N, hf, lt_of_le_of_lt (by linarith only [hl]) (hm.trans_le (trace_mass_mono 1 f N hx))⟩

/-- A family test can also be reused at every lower height and larger
cutoff, since the multiplier is nonnegative. -/
theorem FamilyMassAbove.weaken {b : ℕ} {L U X Y : ℝ} (h : FamilyMassAbove b U X) (hl : L ≤ U)
    (hx : X ≤ Y) : FamilyMassAbove b L Y := by
  obtain ⟨f, N, hf, hm⟩ := h
  exact
    ⟨f, N, hf,
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by linarith only [hl]) (Nat.cast_nonneg b))
        (hm.trans_le (trace_mass_mono b f N hx))⟩

/-- A checked low interval for odd inputs above one, allowing either ordinary
tests or the band tests together with their uniform witness. -/
def LowInterval (a b : ℝ) : Prop :=
  ∀ n : ℕ,
    1 < n →
      Odd n →
        a ≤ Real.log n →
          Real.log n ≤ b →
            let L := Real.log n
            let X := fixedShortCutoff L
            (SingleMassAbove 3 L X ∧ SignedMassAbove L X) ∨
              (SingleMassAbove 4 L X ∧
                FamilyMassAbove 4 L X ∧ (UniformKorseltTriple n → HasRejectingPrime n X))

/-- One pair of ordinary comparisons covers the cell using the left
endpoint for the prime cutoff and the right for both conductor terms. -/
theorem LowInterval.regular {a b X : ℝ} (ha : 0 < a) (hx : X ≤ fixedShortCutoff a)
    (h1 : SingleMassAbove 3 b X) (h3 : SignedMassAbove b X) : LowInterval a b := by
  intro n _ _ hl hu
  exact
    Or.inl
      ⟨h1.weaken hu (hx.trans (fixedShortCutoff_mono ha (ha.trans_le hl) hl)), h3.cell ha hl hu hx⟩

/-- In a band cell, only the nonuniform inputs use the two comparisons
with split index four. The uniform witness may depend on the input. -/
theorem LowInterval.band {a b X : ℝ} (ha : 0 < a) (hx : X ≤ fixedShortCutoff a)
    (h1 : SingleMassAbove 4 b X) (h4 : FamilyMassAbove 4 b X)
    (hw :
      ∀ n : ℕ,
        1 < n →
          Odd n →
          a ≤ Real.log n →
          Real.log n ≤ b →
          UniformKorseltTriple n → HasRejectingPrime n (fixedShortCutoff (Real.log n))) :
    LowInterval a b := by
  intro n hn ho hl hu
  have hc := hx.trans (fixedShortCutoff_mono ha (ha.trans_le hl) hl)
  exact Or.inr ⟨h1.weaken hu hc, h4.weaken hu hc, hw n hn ho hl hu⟩

/-- Join two closed cells with no gap. The cells need not use the same
tests or split index. -/
theorem LowInterval.join {a b c : ℝ} (h : LowInterval a b) (k : LowInterval b c) :
    LowInterval a c := by
  intro n hn ho hl hu
  rcases le_total (Real.log n) b with hx | hx
  · exact h n hn ho hl hx
  · exact k n hn ho hx hu

end PseudoPrime.PrimeTestBounds.MillerRabin
