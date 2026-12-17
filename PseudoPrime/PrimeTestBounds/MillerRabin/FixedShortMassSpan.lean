/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortRowBudget
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortTestCells

/-! # Independent covers for the two ordinary low comparisons -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- On the closed interval from a to b, the comparison P holds at
the corrected cutoff for every log height. Single and triple tests can
use different partitions of the same range. -/
def MassSpan (P : ℝ → ℝ → Prop) (a b : ℝ) : Prop :=
  ∀ L : ℝ, a ≤ L → L ≤ b → P L (fixedShortCutoff L)

/-- Join adjacent closed comparisons by splitting at their common endpoint. -/
theorem MassSpan.join {P : ℝ → ℝ → Prop} {a b c : ℝ} (h : MassSpan P a b) (k : MassSpan P b c) :
    MassSpan P a c := by
  intro L hl hu
  rcases le_total L b with ht | ht
  · exact h L hl ht
  exact k L ht hu

/-- Pair independently certified spans. The tests may use different
rows, prime cutoffs and intermediate endpoints. -/
theorem LowInterval.of_spans {a b : ℝ} (h : MassSpan (SingleMassAbove 3) a b)
    (k : MassSpan SignedMassAbove a b) : LowInterval a b := by
  intro n _ _ hl hu
  exact Or.inl ⟨h _ hl hu, k _ hl hu⟩

variable {u : ShortRow} {m w : ℕ} {d x : ℤ}

/-- One score at the left cutoff proves the single comparison through b
using the upper endpoint for the level budget and an upper bound on log 3. -/
theorem RowBudget.single (h : RowBudget u 1 d w) (hx : directScore u 1 m = x) (a b : ℚ) (j : ℕ)
    (ha : 0 < a)
    (hc :
      Analysis.rationalLogIntervalCheck (1 + a / (5569 / 1000)) j 16 0
          ((2713 / 10000 - m / a ^ 2) * a / (361 / 125)) =
        true)
    (hs : (b + 10986122888 / 10000000000) / 2 < ((x : ℚ) + d) / w) :
    MassSpan (SingleMassAbove 3) a b := by
  have hp : (0 : ℝ) < a := Rat.cast_pos.mpr ha
  have hb : u.LowBound 1 m (((b : ℝ) + Real.log 3) / 2) := by
    apply h
    rw [hx]
    have H := (Rat.cast_lt (K := ℝ)).mpr hs
    push_cast at H
    linarith only [H, Real.log_three_lt_d9]
  intro L hl hu
  exact
    (hb.single (b := 3)).weaken hu
      ((fixedShort_at_rat ha j hc).trans (fixedShortCutoff_mono hp (hp.trans_le hl) hl))

/-- The triple comparison uses the exact budget 2b. Only its own
prime cutoff and score are needed, independently of the single test. -/
theorem RowBudget.triple (h : RowBudget u 3 d w) (hx : directScore u 3 m = x) (a b : ℚ) (j : ℕ)
    (ha : 0 < a)
    (hc :
      Analysis.rationalLogIntervalCheck (1 + a / (5569 / 1000)) j 16 0
          ((2713 / 10000 - m / a ^ 2) * a / (361 / 125)) =
        true)
    (hs : 2 * b < ((x : ℚ) + d) / w) : MassSpan SignedMassAbove a b := by
  have hb : u.LowBound 3 m (2 * (b : ℝ)) := by
    apply h
    rw [hx]
    have H := (Rat.cast_lt (K := ℝ)).mpr hs
    push_cast at H
    exact H
  intro L hl hu
  exact hb.triple.cell (Rat.cast_pos.mpr ha) hl hu (fixedShort_at_rat ha j hc)

end PseudoPrime.PrimeTestBounds.MillerRabin
