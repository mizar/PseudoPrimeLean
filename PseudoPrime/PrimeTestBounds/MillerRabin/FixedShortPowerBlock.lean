/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortPowerPoint

/-! # Partial sums of recovered power contributions -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- A rational lower bound for extra signed mass on the half-open
integer interval (a,b]. Ordered endpoints permit concatenation. -/
def PowerBlock (w : ShortRow) (a b : ℕ) (q : ℚ) : Prop :=
  a ≤ b ∧ (q : ℝ) ≤ ∑ n ∈ Finset.Ioc a b, powerCredit w.test n

/-- Empty blocks start the accumulation at any cutoff. -/
theorem PowerBlock.start (w : ShortRow) (a : ℕ) : PowerBlock w a a 0 := by
  exact ⟨le_rfl, by rw [Rat.cast_zero, Finset.Ioc_self, Finset.sum_empty]⟩

/-- Concatenate two blocks and check their total in rational arithmetic. -/
theorem PowerBlock.join {w : ShortRow} {a b c : ℕ} {q r : ℚ} (h : PowerBlock w a b q)
    (h' : PowerBlock w b c r) (s : ℚ) (hs : s ≤ q + r) : PowerBlock w a c s := by
  refine ⟨h.1.trans h'.1, (Rat.cast_le.mpr hs).trans ?_⟩
  rw [Rat.cast_add, ← Finset.sum_Ioc_consecutive _ h.1 h'.1]
  exact add_le_add h.2 h'.2

/-- Extend to a strictly larger power. Nonnegativity allows skipping
all intermediate integers, regardless of their factorization. -/
theorem PowerBlock.step {w : ShortRow} {a b c : ℕ} {q r : ℚ} (h : PowerBlock w a b q)
    (hc : (r : ℝ) ≤ powerCredit w.test c) (hbc : b < c) (s : ℚ) (hs : s ≤ q + r) :
    PowerBlock w a c s := by
  refine h.join (b := b) (c := c) (r := r) ⟨hbc.le, hc.trans ?_⟩ s hs
  exact
    Finset.single_le_sum (f := powerCredit w.test) (fun n _ ↦ powerCredit_nonneg w.test n)
      (Finset.mem_Ioc.mpr ⟨hbc, le_rfl⟩)

/-- A finite prefix lower bound remains valid at any larger integer. -/
theorem PowerBlock.extend {w : ShortRow} {a b c : ℕ} {q : ℚ} (h : PowerBlock w a b q) (hc : b ≤ c) :
    PowerBlock w a c q := by
  exact
    h.join (r := 0)
      ⟨hc, by
        rw [Rat.cast_zero]
        exact Finset.sum_nonneg fun n _ ↦ powerCredit_nonneg w.test n⟩
      q (add_zero q).ge

end PseudoPrime.PrimeTestBounds.MillerRabin
