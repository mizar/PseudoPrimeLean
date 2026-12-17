/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortEntry
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortCoveredMesh
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBoxSpan
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortGainSlice

/-! # Fixed intervals inside the direct prefix -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- A common tail correction d and scale z for a test w. After
the direct score is evaluated, the same correction works at every
admissible cutoff in the initial range. -/
def EntryBudget (w : ShortRow) (d : ℤ) (z : ℕ) : Prop :=
  ∀ (m : ℕ) (D : ℤ),
    2000 ≤ m → directScore w 3 m = D → ∀ B : ℝ, 2 * B < ((D : ℝ) + d) / z → SignedMassAbove B m

/-- Recover the score at a smaller cutoff by removing the gains of
the newly uncovered bases from a known score at the larger cutoff. -/
theorem entry_back {w : ShortRow} {m n : ℕ} {D E F : ℤ} (h : directScore w 3 n = D) (hm : m ≤ n)
    (hg : directGain w m n = E) (hf : D = F + 4 * E) : directScore w 3 m = F := by
  rw [direct_score_step _ _ hm, hg, hf] at h
  exact add_right_cancel h

/-- Transfer a direct score at m and a rational height interval to
the corrected cutoff, using its lower bound at the left endpoint. -/
theorem EntryBudget.span {w : ShortRow} {d D : ℤ} {z m : ℕ} (h : EntryBudget w d z)
    (hp : directScore w 3 m = D) (A B : ℚ) (s : ℕ) (hm : 2000 ≤ m) (hA : 0 < A)
    (hcut :
      Analysis.rationalLogIntervalCheck (1 + A / (5569 / 1000)) s 32 0
          ((2713 / 10000 - m / A ^ 2) * A / (361 / 125)) =
        true)
    (hb : 2 * B < ((D : ℚ) + d) / z) : MassSpan SignedMassAbove A B := by
  have hs := h m D hm hp B (by exact_mod_cast hb)
  have hpA : 0 < (A : ℝ) := Rat.cast_pos.mpr hA
  have hx : (m : ℝ) ≤ fixedShortCutoff A := by
    have hlog := (Analysis.rationalLogIntervalCheck_sound hcut).2
    push_cast at hlog
    have hh : (m : ℝ) / (A : ℝ) ^ 2 ≤ fixedShortCoeff A := by
      unfold fixedShortCoeff
      rw [show (5.569 : ℝ) = 5569 / 1000 by norm_num only, le_sub_comm, div_mul_eq_mul_div,
        div_le_iff₀ hpA]
      linarith only [hlog]
    apply le_trans _ (le_max_right _ _)
    rw [mul_comm]
    exact (div_le_iff₀ (sq_pos_of_pos hpA)).mp (hh.trans (le_max_right _ _))
  intro L hl' hu
  exact hs.cell hpA hl' hu hx

end PseudoPrime.PrimeTestBounds.MillerRabin
