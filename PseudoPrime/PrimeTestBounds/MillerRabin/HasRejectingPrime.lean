/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTest.MillerRabin.Decomposition
public import Mathlib.Basic.Real.Basic

/-! # Prime Miller–Rabin witnesses with a real cutoff -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- A prime Miller–Rabin rejecting base up to the given real cutoff. -/
@[expose]
def HasRejectingPrime (n : ℕ) (cutoff : ℝ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ (p : ℝ) ≤ cutoff ∧ ¬PrimeTest.StrongMillerRabinPass n (p : ZMod n)

/-- Increasing the cutoff preserves a prime rejecting witness. -/
theorem HasRejectingPrime.mono {n : ℕ} {x y : ℝ} (h : HasRejectingPrime n x) (hxy : x ≤ y) :
    HasRejectingPrime n y := by
  obtain ⟨p, hp, hb, hf⟩ := h
  exact ⟨p, hp, hb.trans hxy, hf⟩

end PseudoPrime.PrimeTestBounds.MillerRabin
