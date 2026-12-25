/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalBoxBudget

/-! # Prime factorization of the arithmetic weights -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- A squarefree index has one factor p/(p-1) for each of its
prime divisors. Rewrite both numerator and totient as products. -/
theorem beta_prime_product {n : ℕ} (hn : Squarefree n) :
    (∏ p ∈ n.primeFactors, sieveBeta p) = sieveBeta n := by
  have he := Nat.prod_primeFactors_of_squarefree hn
  have ht := Nat.totient_eq_div_primeFactors_mul n
  rw [he, Nat.div_self (Nat.pos_of_ne_zero hn.ne_zero), one_mul] at ht
  have hp (p : ℕ) (h : p ∈ n.primeFactors) : sieveBeta p = (p : ℝ) / ↑(p - 1 : ℕ) := by
    have hh := Nat.prime_of_mem_primeFactors h
    rw [sieveBeta, ite_eq_left (Nat.prime_iff.mp hh).squarefree, Nat.totient_prime hh]
  rw [Finset.prod_congr rfl hp, Finset.prod_div_distrib, ← Nat.cast_prod, ← Nat.cast_prod, he, ← ht,
    sieveBeta, ite_eq_left hn]

/-- An axis contributes β(n)^k n^(-a), with k=2 on the two
common-divisor axes and k=1 on the gcd axis. -/
@[expose]
noncomputable def primeAxis (k : ℕ) (a : ℝ) (n : ℕ) : ℝ :=
  sieveBeta n ^ k * (n : ℝ) ^ (-a)

/-- On a squarefree index each axis splits over the primes of n.
Extra primes in the ambient set have factor one. -/
theorem prime_axis_product {n : ℕ} (hn : Squarefree n) {t : Finset ℕ} (ht : n.primeFactors ⊆ t)
    (k : ℕ) (a : ℝ) :
    (∏ p ∈ t, if p ∈ n.primeFactors then primeAxis k a p else 1) = primeAxis k a n := by
  have he : t.filter (fun p ↦ p ∈ n.primeFactors) = n.primeFactors := by
    ext p
    rw [Finset.mem_filter]
    exact ⟨And.right, fun h ↦ ⟨ht h, h⟩⟩
  rw [← Finset.prod_filter, he]
  unfold primeAxis
  rw [Finset.prod_mul_distrib, Finset.prod_pow, beta_prime_product hn,
    Real.finsetProd_rpow _ _ (fun i _ ↦ Nat.cast_nonneg i), ← Nat.cast_prod,
    Nat.prod_primeFactors_of_squarefree hn]

/-- Squarefreeness of grl lets us regroup the two envelopes as
three independent axes. This is the support condition in (E8). -/
theorem triple_factor_axes {g r l : ℕ} (h : Squarefree (g * r * l)) (a b c : ℝ) :
    tripleFactor a b c g r l = primeAxis 2 a g * primeAxis 2 b r * primeAxis 1 c l := by
  unfold tripleFactor primeAxis
  rw [sieve_beta_mul h, sieve_beta_mul (Nat.squarefree_mul_iff.mp h).2.1]
  ring

/-- Each prime can occur in at most one axis. Record its position
by a value in Fin 4, with zero reserved for an absent prime. -/
@[expose]
def primeSlot (g r l p : ℕ) : Fin 4 :=
  if p ∈ g.primeFactors then 1
  else if p ∈ r.primeFactors then 2 else if p ∈ l.primeFactors then 3 else 0

/-- When grl is squarefree the slot identifies membership in
each of the three prime sets separately. -/
theorem prime_slot_iff {g r l : ℕ} (hs : Squarefree (g * r * l)) (p : ℕ) :
    (primeSlot g r l p = 1 ↔ p ∈ g.primeFactors) ∧
      (primeSlot g r l p = 2 ↔ p ∈ r.primeFactors) ∧
      (primeSlot g r l p = 3 ↔ p ∈ l.primeFactors) := by
  obtain ⟨hc, ht, _⟩ := Nat.squarefree_mul_iff.mp hs
  obtain ⟨he, hg, hr⟩ := Nat.squarefree_mul_iff.mp ht
  have hd := hc.disjoint_primeFactors
  rw [Nat.primeFactors_mul hg.ne_zero hr.ne_zero] at hd
  by_cases h₁ : p ∈ g.primeFactors
  · have h₂ := Finset.disjoint_left.mp he.disjoint_primeFactors h₁
    have h₃ := Finset.disjoint_left.mp hd (Finset.mem_union_left _ h₁)
    simp only [primeSlot, h₁, h₂, h₃, ite_true, ite_false]
    decide
  by_cases h₂ : p ∈ r.primeFactors
  · have h₃ := Finset.disjoint_left.mp hd (Finset.mem_union_right _ h₂)
    simp only [primeSlot, h₁, h₂, h₃, ite_true, ite_false]
    decide
  by_cases h₃ : p ∈ l.primeFactors
  · simp only [primeSlot, h₁, h₂, h₃, ite_true, ite_false]
    decide
  · simp only [primeSlot, h₁, h₂, h₃, ite_false]
    decide

/-- If two squarefree integers are supported on t, agreement at
all primes of t identifies their prime sets and hence the integers. -/
private theorem prime_support_eq {m n : ℕ} (hm : Squarefree m) (hn : Squarefree n) {t : Finset ℕ}
    (ha : m.primeFactors ⊆ t) (hb : n.primeFactors ⊆ t)
    (h : ∀ p ∈ t, p ∈ m.primeFactors ↔ p ∈ n.primeFactors) : m = n := by
  have he : m.primeFactors = n.primeFactors :=
    Finset.ext fun p ↦ ⟨fun hp ↦ (h p (ha hp)).mp hp, fun hp ↦ (h p (hb hp)).mpr hp⟩
  exact
    (Nat.prod_primeFactors_of_squarefree hm).symm.trans
      ((congrArg (fun s : Finset ℕ ↦ ∏ p ∈ s, p) he).trans (Nat.prod_primeFactors_of_squarefree hn))

/-- The slots uniquely encode a supported squarefree triple, which
makes the comparison to the expanded Euler product injective. -/
theorem prime_slot_injective {g r l u v w : ℕ} (hs : Squarefree (g * r * l))
    (ht : Squarefree (u * v * w)) {t : Finset ℕ} (hg : g.primeFactors ⊆ t) (hr : r.primeFactors ⊆ t)
    (hl : l.primeFactors ⊆ t) (hu : u.primeFactors ⊆ t) (hv : v.primeFactors ⊆ t)
    (hw : w.primeFactors ⊆ t) (he : ∀ p ∈ t, primeSlot g r l p = primeSlot u v w p) :
    (g, r, l) = (u, v, w) := by
  obtain ⟨_, ha, hb⟩ := Nat.squarefree_mul_iff.mp hs
  obtain ⟨_, hc, hd⟩ := Nat.squarefree_mul_iff.mp ht
  obtain ⟨_, h₁, h₂⟩ := Nat.squarefree_mul_iff.mp ha
  obtain ⟨_, h₃, h₄⟩ := Nat.squarefree_mul_iff.mp hc
  refine
    Prod.ext (prime_support_eq h₁ h₃ hg hu ?_)
      (Prod.ext (prime_support_eq h₂ h₄ hr hv ?_) (prime_support_eq hb hd hl hw ?_))
  · intro p hp
    rw [← (prime_slot_iff hs p).1, ← (prime_slot_iff ht p).1, he p hp]
  · intro p hp
    rw [← (prime_slot_iff hs p).2.1, ← (prime_slot_iff ht p).2.1, he p hp]
  · intro p hp
    rw [← (prime_slot_iff hs p).2.2, ← (prime_slot_iff ht p).2.2, he p hp]

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
