/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTest.MillerRabin.AGP.LegendreSignature
public import PseudoPrime.PrimeTest.MillerRabin.Computation.RejectCertificate

/-! # A Carmichael counterexample to the signature-product condition -/

public section

namespace PseudoPrime.PrimeTest.MillerRabin.AGP

/-- The Carmichael number 8911 has Jacobi symbol +1 at base two but fails
the strong test there. Its three local signs are +1, -1, -1, so their product
cannot replace the common-sign hypothesis in the subset construction. -/
theorem mixed_signs_8911 :
    Nat.IsCarmichael 8911 ∧
      jacobiSym 2 8911 = 1 ∧
      jacobiSym 2 7 = 1 ∧
      jacobiSym 2 19 = -1 ∧
      jacobiSym 2 67 = -1 ∧ ¬PrimeTest.StrongMillerRabinPass 8911 (2 : ZMod 8911) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Nat.isCarmichael_iff_korselt_primeFactorsList]
    have hf : Nat.primeFactorsList 8911 = [7, 19, 67] := by decide +kernel
    rw [hf]
    norm_num only [List.mem_cons, List.not_mem_nil, List.nodup_cons, List.nodup_nil,
      forall_eq_or_imp, forall_eq, or_false, not_false_eq_true, and_true]
  · norm_num only
  · norm_num only
  · norm_num only
  · norm_num only
  · exact
      PrimeTest.mrCertificateRejectData_sound (a := 2) (s := 1) (d := 4455) (by decide)
        (by decide +kernel)

end PseudoPrime.PrimeTest.MillerRabin.AGP
