/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTest.MillerRabin.Decomposition
public import PseudoPrime.LLS.Theorem11S1Subgroup
public import PseudoPrime.PrimeTest.MillerRabin.WitnessBound
public import PseudoPrime.PrimeTest.MillerRabin.Composite

/-! # Even-parity savings for prime Miller–Rabin witness bounds -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- For every odd n>1, minus one passes the canonical strong test at j=0.
The odd residual exponent preserves minus one and the two-adic exponent is positive.
This forces any character trivial on passing residues to be even. -/
theorem strongMillerRabinPass_neg_one {n : ℕ} (hn : 1 < n) (ho : Odd n) :
    PrimeTest.StrongMillerRabinPass n (-1) := by
  have hd := PrimeTest.odd_sub_canonical_decomp hn ho
  refine Or.inr ⟨0, hd.1, ?_⟩
  rw [pow_zero, one_mul, hd.2.1.neg_one_pow]

end PseudoPrime.PrimeTestBounds.MillerRabin
