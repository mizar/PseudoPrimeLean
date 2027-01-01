/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTest.BigNat.Lucas
public import PseudoPrime.PrimeTest.StrongLucas.Fast

/-!
# Ordinary BPSW with the leading-bit Lucas implementation

Compare the odd-input PQ evaluator with the strong flag in the shared scan.
The selected parameters avoid any need for an even-input fallback.
-/

@[expose] public section

namespace PseudoPrime.PrimeTest.BigNat

/-- On odd n with a Jacobi-minus-one discriminant, the leading-bit implementation used
by ordinary BPSW returns the strong flag of the shared evaluator. The index is n+1, so
the power-of-two split in the two procedures agrees. This avoids the even-input fallback. -/
theorem pq_flag {n : ℕ} (ho : Odd n) (p : LucasParams) (hj : jacobiSym p.D n = -1) :
    strongLucasWithPQ n p.P p.Q = (lucasStrengthenedState n p.D p.P p.Q).strongOk := by
  simp only [strongLucasWithPQ, lucasStrengthenedState, lucasStrengthenedScan_strong,
    strongLucasOddPart, strongLucasTwoAdicExponent, lucasProbablePrimeIndex_of_jacobi_eq_neg_one hj,
    leading_eq n ho, Nat.divMaxPow, padicValNat]

/-- The leading-bit implementation therefore implements the strong predicate at selected
parameters on odd n. The UVQ invariant and the finite V scan give the two alternatives. -/
theorem pq_iff {n : ℕ} (ho : Odd n) (p : LucasParams) (hj : jacobiSym p.D n = -1) :
    strongLucasWithPQ n p.P p.Q = true ↔ IsStrongLucasProbablePrime n p := by
  rw [pq_flag ho p hj]
  simp only [lucasStrengthenedState, lucasUVQ_eq n ho, lucasUVQSpec, lucasStrengthenedScan_strong,
    Bool.or_eq_true, beq_iff_eq, lucasVScan_spec, IsStrongLucasProbablePrime, List.mem_range]

end PseudoPrime.PrimeTest.BigNat
