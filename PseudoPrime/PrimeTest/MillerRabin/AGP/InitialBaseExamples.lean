/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.NumberTheory.CarmichaelNumber
public import PseudoPrime.PrimeTest.MillerRabin.Decomposition

/-! # Carmichael examples with exact initial Miller–Rabin passing intervals -/

public section

namespace PseudoPrime.PrimeTest.MillerRabin.AGP

/-- A finite Boolean check certifies the whole initial interval and its first rejecting base. -/
private theorem checked_initial_bases {n B : ℕ}
    (hp : ∀ a ∈ Finset.Icc (1 : ℕ) B, PrimeTest.strongMillerRabinWithBase n a = true)
    (hr : PrimeTest.strongMillerRabinWithBase n (B + 1) = false) :
    (∀ a ∈ Finset.Icc (1 : ℕ) B, PrimeTest.StrongMillerRabinPass n (a : ZMod n)) ∧
      ¬PrimeTest.StrongMillerRabinPass n ((B + 1 : ℕ) : ZMod n) := by
  refine ⟨fun a ha ↦ PrimeTest.strongMillerRabinWithBase_eq_true_iff_pass.mp (hp a ha), ?_⟩
  intro h
  exact
    Bool.false_ne_true (hr.symm.trans (PrimeTest.strongMillerRabinWithBase_eq_true_iff_pass.mpr h))

/-- The Carmichael number 561 passes all bases through 1 and rejects base 2. -/
theorem initial_bases_561 :
    Nat.IsCarmichael 561 ∧
      (∀ a ∈ Finset.Icc (1 : ℕ) 1, PrimeTest.StrongMillerRabinPass 561 (a : ZMod 561)) ∧
      ¬PrimeTest.StrongMillerRabinPass 561 (2 : ZMod 561) := by
  refine
    ⟨Nat.isCarmichael_561, checked_initial_bases (B := 1) (by decide +kernel) (by decide +kernel)⟩

/-- The Carmichael number 15841 passes all bases through 2 and rejects base 3. -/
theorem initial_bases_15841 :
    Nat.IsCarmichael 15841 ∧
      (∀ a ∈ Finset.Icc (1 : ℕ) 2, PrimeTest.StrongMillerRabinPass 15841 (a : ZMod 15841)) ∧
      ¬PrimeTest.StrongMillerRabinPass 15841 (3 : ZMod 15841) := by
  refine ⟨?_, checked_initial_bases (B := 2) (by decide +kernel) (by decide +kernel)⟩
  apply Nat.isCarmichael_iff_korselt_primeFactorsList.mpr
  have hf : Nat.primeFactorsList 15841 = [7, 31, 73] := by decide +kernel
  rw [hf]
  norm_num only [List.mem_cons, List.not_mem_nil, List.nodup_cons, List.nodup_nil, forall_eq_or_imp,
    forall_eq, or_false, not_false_eq_true, and_true]

/-- The Carmichael number 3215031751 passes all bases through 10 and rejects base 11. -/
theorem initial_bases_3215031751 :
    Nat.IsCarmichael 3215031751 ∧
      (∀ a ∈ Finset.Icc (1 : ℕ) 10,
        PrimeTest.StrongMillerRabinPass 3215031751 (a : ZMod 3215031751)) ∧
      ¬PrimeTest.StrongMillerRabinPass 3215031751 (11 : ZMod 3215031751) := by
  refine ⟨?_, checked_initial_bases (B := 10) (by decide +kernel) (by decide +kernel)⟩
  apply Nat.isCarmichael_iff_korselt_primeFactorsList.mpr
  have hf : Nat.primeFactorsList 3215031751 = [151, 751, 28351] := by decide +kernel
  rw [hf]
  norm_num only [List.mem_cons, List.not_mem_nil, List.nodup_cons, List.nodup_nil, forall_eq_or_imp,
    forall_eq, or_false, not_false_eq_true, and_true]

end PseudoPrime.PrimeTest.MillerRabin.AGP
