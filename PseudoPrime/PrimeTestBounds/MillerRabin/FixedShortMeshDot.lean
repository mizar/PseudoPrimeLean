/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMesh
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMesh

/-! # Reusing all direct mesh digits for signed knot evaluations -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private def directDomain : Finset (ℕ ⊕ ℕ × ℕ) :=
  ((Finset.range 179872).filter Nat.Prime).disjSum directPowers

private def onDomain {R : Type*} (f : ℕ → ℕ → R) : ℕ ⊕ ℕ × ℕ → R :=
  Sum.elim (fun p ↦ f p 1) (fun x ↦ f x.2 x.1)

private theorem sum_domain {R : Type*} [AddCommMonoid R] (f : ℕ → ℕ → R) :
    directPairs f = ∑ i ∈ directDomain, onDomain f i := by
  rw [directPairs, ← direct_prime_sum, directDomain, Finset.sum_disjSum]
  rfl

private theorem summary_domain :
    ∑ i ∈ directDomain, (onDomain directRecord i).summary 0 = meshData := by
  rw [← direct_summary_eq, directSummary, sum_domain]
  apply Finset.sum_congr rfl
  intro i _
  cases i <;> rfl

/-- The total rounding allowance of the 16459 certified splits is
independent of the tested row. Project the verified batch totals. -/
theorem direct_error_total :
    directPairs (fun p e ↦ ((directRecord p e).err : ℤ)) = 16394915082 := by
  have he := congrArg (fun z : ℤ × ℤ × ℤ ↦ z.2.2) summary_domain
  simp only [Prod.snd_sum, DirectSplit.summary, mesh_totals.2] at he
  rw [sum_domain, ← he]
  apply Finset.sum_congr rfl
  intro i _
  cases i <;> rfl

/-- Read the coefficient of each mesh knot from the shared integer.
No lower or upper bound on the signed sequence is needed. -/
def meshDot (f : ℕ → ℤ) : ℤ :=
  ∑ j ∈ Finset.range 38721, meshData.2.1 / (2 ^ 96 : ℤ) ^ j % (2 ^ 96) * f j

/-- A single dot product with the certified digits accounts for both
endpoints of all 16459 records. The total weight rules out carries. -/
theorem direct_mesh_dot (f : ℕ → ℤ) :
    directPairs (fun p e ↦ (directRecord p e).dot f) = meshDot f := by
  have hc := congrArg Prod.fst summary_domain
  have hv := congrArg (fun z : ℤ × ℤ × ℤ ↦ z.2.1) summary_domain
  simp only [Prod.fst_sum, DirectSplit.summary, mesh_totals.1] at hc
  simp only [Prod.snd_sum, Prod.fst_sum, DirectSplit.summary] at hv
  have ht := direct_batch_dot (hc.trans_lt (by decide)) hv f
  simp only [Nat.zero_add] at ht
  rw [sum_domain, meshDot, ← ht]
  apply Finset.sum_congr rfl
  intro i _
  cases i <;> rfl

end PseudoPrime.PrimeTestBounds.MillerRabin
