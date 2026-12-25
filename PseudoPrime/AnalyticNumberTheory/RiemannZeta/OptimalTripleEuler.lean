/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalPrimeSlots

/-! # Finite Euler product bound for the triple sum -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- The contribution of one prime at one of four possible slots.
Only the selected axis contributes, and the absent slot costs one. -/
private noncomputable def slotTerm (a b c : ℝ) (p : ℕ) (j : Fin 4) : ℝ :=
  (if j = 1 then primeAxis 2 a p else 1) * (if j = 2 then primeAxis 2 b p else 1) *
    (if j = 3 then primeAxis 1 c p else 1)

/-- Nonnegativity allows extension from the image of the triples
to every assignment of slots in the finite product. -/
private theorem slot_nonneg (a b c : ℝ) (p : ℕ) (j : Fin 4) : 0 ≤ slotTerm a b c p j := by
  have h (k : ℕ) (u : ℝ) : 0 ≤ primeAxis k u p :=
    mul_nonneg (pow_nonneg (sieve_beta_nonneg p) k) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  unfold slotTerm
  exact
    mul_nonneg (mul_nonneg (ite_nonneg (h _ _) zero_le_one) (ite_nonneg (h _ _) zero_le_one))
      (ite_nonneg (h _ _) zero_le_one)

/-- The prime-local factor of the Euler product for the two
arithmetic sums, with a common squarefree restriction on all axes. -/
@[expose]
noncomputable def sieveEulerFactor (a b c : ℝ) (p : ℕ) : ℝ :=
  1 + sieveBeta p ^ 2 * ((p : ℝ) ^ (-a) + (p : ℝ) ^ (-b)) + sieveBeta p * (p : ℝ) ^ (-c)

/-- Expand the local factor as the sum over its four slots. -/
private theorem slot_sum (a b c : ℝ) (p : ℕ) :
    sieveEulerFactor a b c p = ∑ j : Fin 4, slotTerm a b c p j := by
  rw [Fin.sum_univ_four]
  norm_num only [slotTerm, primeAxis, sieveEulerFactor, Fin.reduceEq, ite_true, ite_false]
  ring

/-- Reassembling the prime slots of a supported squarefree triple
gives its original summand, with no multiplicity. -/
private theorem slot_product {g r l : ℕ} (hs : Squarefree (g * r * l)) {t : Finset ℕ}
    (hg : g.primeFactors ⊆ t) (hr : r.primeFactors ⊆ t) (hl : l.primeFactors ⊆ t) (a b c : ℝ) :
    (∏ p ∈ t, slotTerm a b c p (primeSlot g r l p)) = tripleFactor a b c g r l := by
  obtain ⟨_, ht, h₃⟩ := Nat.squarefree_mul_iff.mp hs
  obtain ⟨_, h₁, h₂⟩ := Nat.squarefree_mul_iff.mp ht
  simp only [slotTerm, (prime_slot_iff hs _).1, (prime_slot_iff hs _).2.1,
    (prime_slot_iff hs _).2.2, Finset.prod_mul_distrib, prime_axis_product h₁ hg,
    prime_axis_product h₂ hr, prime_axis_product h₃ hl, triple_factor_axes hs]

/-- Embed a finite family of supported triples in the expansion
of the finite Euler product. The unused slot assignments have
nonnegative weight, so the comparison is one-sided. -/
private theorem slot_sum_bound {s : Finset (ℕ × ℕ × ℕ)} {t : Finset ℕ}
    (hs :
      ∀ j ∈ s,
        Squarefree (j.1 * j.2.1 * j.2.2) ∧
          j.1.primeFactors ⊆ t ∧ j.2.1.primeFactors ⊆ t ∧ j.2.2.primeFactors ⊆ t)
    (a b c : ℝ) :
    (∑ j ∈ s, tripleFactor a b c j.1 j.2.1 j.2.2) ≤ ∏ p ∈ t, sieveEulerFactor a b c p := by
  classical
  let e := fun (j : ℕ × ℕ × ℕ) (p : ℕ) (_ : p ∈ t) ↦ primeSlot j.1 j.2.1 j.2.2 p
  simp only [slot_sum, Finset.prod_sum]
  apply Finset.sum_le_sum_of_injOn e
  · intro j hj k hk he
    obtain ⟨h₁, hg, hr, hl⟩ := hs j hj
    obtain ⟨h₂, hu, hv, hw⟩ := hs k hk
    exact
      prime_slot_injective h₁ h₂ hg hr hl hu hv hw fun p hp ↦
        congrArg (fun f : (p : ℕ) → p ∈ t → Fin 4 ↦ f p hp) he
  · exact fun _ _ ↦ Finset.mem_pi.mpr fun _ _ ↦ Finset.mem_univ _
  · intro j hj
    obtain ⟨h₁, hg, hr, hl⟩ := hs j hj
    exact
      le_of_eq
        ((slot_product h₁ hg hr hl a b c).symm.trans
          (Finset.prod_attach t (fun p ↦ slotTerm a b c p (primeSlot j.1 j.2.1 j.2.2 p))).symm)
  · exact fun _ _ _ ↦ Finset.prod_nonneg fun _ _ ↦ slot_nonneg _ _ _ _ _

/-- All prime factors of a positive integer through z belong to
the finite prime set used for the Euler product. -/
private theorem axis_subset {n z : ℕ} (hn : n ∈ Finset.Icc 1 z) :
    n.primeFactors ⊆ (Finset.Icc 2 z).filter Nat.Prime := by
  intro p hp
  obtain ⟨ha, hd, _⟩ := Nat.mem_primeFactors.mp hp
  obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hn
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ha.two_le, (Nat.le_of_dvd hl hd).trans hu⟩, ha⟩

/-- The full triple sum through z is bounded by the finite
Euler product. Terms with a nonsquarefree product vanish first,
so no hypotheses on pairwise coprimality enter the interface. -/
theorem sieve_triple_euler (z : ℕ) (a b c : ℝ) :
    sieveTripleSum z a b c ≤ ∏ p ∈ Finset.Icc 2 z with p.Prime, sieveEulerFactor a b c p := by
  let s := Finset.Icc 1 z ×ˢ Finset.Icc 1 z ×ˢ Finset.Icc 1 z
  let f := fun j : ℕ × ℕ × ℕ ↦ tripleFactor a b c j.1 j.2.1 j.2.2
  let t := s.filter fun j ↦ Squarefree (j.1 * j.2.1 * j.2.2)
  have he : (∑ j ∈ t, f j) = ∑ j ∈ s, f j := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro j hj hn
    have hh : ¬Squarefree (j.1 * j.2.1 * j.2.2) := fun h ↦ hn (Finset.mem_filter.mpr ⟨hj, h⟩)
    have hz : sieveBeta (j.1 * j.2.1 * j.2.2) = 0 := by
      rw [sieveBeta, ite_eq_right_iff.mpr (fun h ↦ (hh h).elim)]
    simp only [f, tripleFactor, hz, mul_zero, zero_mul]
  have hh : sieveTripleSum z a b c = ∑ j ∈ s, f j := by
    simp only [sieveTripleSum, s, Finset.sum_product, f]
  rw [hh, ← he]
  refine slot_sum_bound ?_ a b c
  intro j hj
  obtain ⟨hm, hs⟩ := Finset.mem_filter.mp hj
  simp only [s, Finset.mem_product] at hm
  exact ⟨hs, axis_subset hm.1, axis_subset hm.2.1, axis_subset hm.2.2⟩

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
