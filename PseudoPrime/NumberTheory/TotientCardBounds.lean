/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.NumberTheory.TotientProductBounds

/-! # Cardinality bounds for products and ratios of totients -/

public section

namespace PseudoPrime.NumberTheory.TotientProductBounds

/-- If every element of a finite set of naturals exceeds `a`, the product
of their factors `1 - 1/p` is at least `a / (a + s.card)`.
Remove the minimum and use it as the lower cutoff for the remaining factors. -/
theorem div_add_card_le_prod {s : Finset ℕ} {a : ℕ} (h : ∀ p ∈ s, a < p) :
    (a : ℝ) / (a + (s.card : ℝ)) ≤ ∏ p ∈ s, (1 - (p : ℝ)⁻¹) := by
  induction s using Finset.strongInductionOn generalizing a with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simpa only [Finset.card_empty, Nat.cast_zero, add_zero, Finset.prod_empty] using
        div_self_le_one (a : ℝ)
    let m := s.min' hs
    have hm : m ∈ s := Finset.min'_mem s hs
    have ha : a < m := h m hm
    have hm₁ : (1 : ℝ) ≤ m := by exact_mod_cast (Nat.succ_le_of_lt (Nat.zero_le a |>.trans_lt ha))
    have ham : (a : ℝ) + 1 ≤ m := by exact_mod_cast Nat.succ_le_of_lt ha
    let t := s.erase m
    have ht : ∀ p ∈ t, m < p := fun p hp ↦
      lt_of_le_of_ne (Finset.min'_le s p (Finset.mem_of_mem_erase hp))
        (Finset.ne_of_mem_erase hp).symm
    have hsmall := ih t (Finset.erase_ssubset hm) ht
    have hc : s.card = t.card + 1 := by
      rw [← Finset.card_insert_of_notMem (Finset.notMem_erase m s), Finset.insert_erase hm]
    have hmpos : (0 : ℝ) < m := zero_lt_one.trans_le hm₁
    have hr : (0 : ℝ) ≤ t.card := Nat.cast_nonneg _
    have hfactor : (0 : ℝ) ≤ 1 - (m : ℝ)⁻¹ := sub_nonneg.mpr ((inv_le_one₀ hmpos).2 hm₁)
    have hprod := mul_le_mul_of_nonneg_left hsmall hfactor
    have heq := Finset.prod_insert (f := fun p : ℕ ↦ (1 : ℝ) - (p : ℝ)⁻¹) (Finset.notMem_erase m s)
    rw [Finset.insert_erase hm] at heq
    rw [heq]
    refine le_trans ?_ hprod
    rw [hc, Nat.cast_add, Nat.cast_one]
    have hden : (0 : ℝ) < (a : ℝ) + ((t.card : ℝ) + 1) := by
      linarith only [Nat.cast_nonneg (α := ℝ) a, hr]
    have hden' : (0 : ℝ) < (m : ℝ) + t.card := add_pos_of_pos_of_nonneg hmpos hr
    rw [show (1 - (m : ℝ)⁻¹) * ((m : ℝ) / (m + (t.card : ℝ))) = ((m : ℝ) - 1) / (m + (t.card : ℝ))
        by
        field_simp (discharger :=
          first
          | exact hmpos.ne'
          | exact hden'.ne')]
    apply (div_le_div_iff₀ hden hden').2
    nlinarith only [mul_nonneg (sub_nonneg.mpr ham) (add_nonneg hr zero_le_one)]

/-- For positive `n`, its ratio to the totient is at most one plus the
number of distinct prime factors. Apply the finite product bound with
cutoff one and use Euler's product for the totient. -/
theorem div_totient_le_one_add_card {n : ℕ} (hn : 0 < n) :
    (n : ℝ) / Nat.totient n ≤ 1 + (n.primeFactors.card : ℝ) := by
  have hb :=
    div_add_card_le_prod (s := n.primeFactors) (a := 1)
      (fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).one_lt)
  rw [Nat.cast_one] at hb
  have he := congrArg (fun x : ℚ ↦ (x : ℝ)) (Nat.totient_eq_mul_prod_factors n)
  simp only [Rat.cast_mul, Rat.cast_prod, Rat.cast_sub, Rat.cast_one, Rat.cast_inv,
    Rat.cast_natCast] at he
  have hc : (0 : ℝ) < 1 + (n.primeFactors.card : ℝ) :=
    add_pos_of_pos_of_nonneg zero_lt_one (Nat.cast_nonneg _)
  have hphi : (0 : ℝ) < Nat.totient n := Nat.cast_pos.mpr (Nat.totient_pos.mpr hn)
  apply (div_le_iff₀ hphi).2
  rw [he, mul_left_comm]
  exact
    le_mul_of_one_le_right (Nat.cast_nonneg n) ((div_le_iff₀ hc).1 hb |>.trans_eq (mul_comm _ _))

end PseudoPrime.NumberTheory.TotientProductBounds
