/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortFamily
import PseudoPrime.LLS.Theorem11S1Subgroup

/-! # Orthogonality for the nonprincipal characters of a local quotient -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem sum_dual_zero {G : Type*} [CommGroup G] [Finite G] [Fintype (MulChar G ℂ)] {x : G}
    (hx : x ≠ 1) : ∑ χ : MulChar G ℂ, χ x = 0 := by
  obtain ⟨χ, hχ⟩ := MulChar.exists_apply_ne_one_of_hasEnoughRootsOfUnity G ℂ hx
  refine eq_zero_of_mul_eq_self_left hχ ?_
  simp only [Finset.mul_sum, ← MulChar.mul_apply]
  exact Fintype.sum_bijective _ (Group.mulLeft_bijective χ) _ _ fun _ ↦ rfl

private theorem dual_lower {G : Type*} [CommGroup G] [Finite G] [Fintype (MulChar G ℂ)]
    [DecidableEq (MulChar G ℂ)] (x : G) :
    -1 ≤ ∑ χ ∈ (Finset.univ : Finset (MulChar G ℂ)).erase 1, (χ x).re := by
  by_cases hx : x = 1
  · subst x
    exact
      le_trans (by norm_num only : (-1 : ℝ) ≤ 0)
        (Finset.sum_nonneg fun χ _ ↦ by
          rw [map_one, Complex.one_re]; exact zero_le_one)
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), ← Complex.re_sum, sum_dual_zero hx,
    MulChar.one_apply (Group.isUnit x), Complex.one_re, Complex.zero_re, zero_sub]

variable {q : ℕ} [NeZero q] {H : Subgroup (ZMod q)ˣ}

omit [NeZero q] in
private theorem pull_ne_one {χ : MulChar ((ZMod q)ˣ ⧸ H) ℂ} (h : χ ≠ 1) :
    LLS.pullbackCharacter χ ≠ 1 := by
  obtain ⟨x, hx⟩ : ∃ x, χ x ≠ 1 := by
    by_contra hn
    apply h
    ext x
    rw [MulChar.one_apply_coe x]
    exact Classical.byContradiction fun he ↦ hn ⟨x, he⟩
  exact LLS.pullbackCharacter_ne_one_of_ne_one χ hx

private theorem pull_data (hq : q.Prime) (hm : (-1 : (ZMod q)ˣ) ∈ H) {χ : MulChar ((ZMod q)ˣ ⧸ H) ℂ}
    (h : χ ≠ 1) :
    (LLS.pullbackCharacter χ).IsPrimitive ∧
      LLS.pullbackCharacter χ ≠ 1 ∧ (LLS.pullbackCharacter χ).Even := by
  have hn := pull_ne_one h
  refine ⟨?_, hn, ?_⟩
  · exact
      ((Nat.dvd_prime hq).mp (LLS.pullbackCharacter χ).conductor_dvd_level).resolve_left
        (mt DirichletCharacter.eq_one_iff_conductor_eq_one.mpr hn)
  · change LLS.pullbackCharacter χ (-1) = 1
    simpa only [Units.val_neg, Units.val_one] using LLS.pullbackCharacter_eq_one_of_mem χ hm

private theorem pull_lower (H : Subgroup (ZMod q)ˣ) [Fintype (MulChar ((ZMod q)ˣ ⧸ H) ℂ)]
    [DecidableEq (MulChar ((ZMod q)ˣ ⧸ H) ℂ)] (m : ℕ) :
    -1 ≤
      ∑ χ ∈ (Finset.univ : Finset (MulChar ((ZMod q)ˣ ⧸ H) ℂ)).erase 1,
        (LLS.pullbackCharacter χ m).re := by
  by_cases hm : IsUnit (m : ZMod q)
  · obtain ⟨u, hu⟩ := hm
    rw [← hu]
    simp only [LLS.pullbackCharacter_apply]
    exact dual_lower _
  · simp only [MulChar.map_nonunit _ hm, Complex.zero_re, Finset.sum_const_zero,
      neg_nonpos.mpr zero_le_one]

/-- If the local subgroup at a prime q has index greater than r and
contains minus one and all small prime bases, the nonprincipal quotient
characters have common conductor q and trace sum at least minus one.
Average the compact estimates to obtain the scaled inequality. -/
theorem ShortTest.quotient_le {f : ℝ → ℝ} {N : ℕ} (hf : ShortTest f N)
    (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hq : q.Prime) {r : ℕ} (hr : 0 < r)
    (hi : r < H.index) (hm : (-1 : (ZMod q)ˣ) ∈ H) {X : ℝ}
    (ht : ∀ p : ℕ, p.Prime → (p : ℝ) ≤ X → ∃ u : (ZMod q)ˣ, u ∈ H ∧ (u : ZMod q) = (p : ZMod q)) :
    traceMass r X f N ≤ (r : ℝ) * (Real.log q + compactEvenGamma f) := by
  classical
  let G := (ZMod q)ˣ ⧸ H
  let : Fintype (MulChar G ℂ) := Fintype.ofFinite _
  have hs : r ≤ ((Finset.univ : Finset (MulChar G ℂ)).erase 1).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ← Nat.card_eq_fintype_card,
      MulChar.card_eq_card_units_of_hasEnoughRootsOfUnity, ←
      Nat.card_congr (toUnits : G ≃* Gˣ).toEquiv, ← H.index_eq_card]
    exact Nat.le_sub_one_of_lt hi
  refine
    hf.family_le hg hq.two_le hr hs LLS.pullbackCharacter
      (fun _ h ↦ pull_data hq hm (Finset.mem_erase.mp h).1) (pull_lower H) ?_
  intro χ _ p hp hx
  obtain ⟨u, hu, heq⟩ := ht p hp hx
  rw [← heq, LLS.pullbackCharacter_eq_one_of_mem χ hu]

end PseudoPrime.PrimeTestBounds.MillerRabin
