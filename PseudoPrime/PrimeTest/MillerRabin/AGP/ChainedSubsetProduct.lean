/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTest.MillerRabin.AGP.LegendreSignature

/-! # Chaining disjoint AGP subset products above a prescribed bound -/

public section

namespace PseudoPrime.PrimeTest.MillerRabin.AGP

/-- From `r` segment lengths of exception-free candidates, obtain a unit
product above `C`. If the first block does not exceed `C`, remove its
labels and divide the target by its product before recursing. The final
overshoot is bounded by one segment product. -/
theorem progression_chain_product (L : ℕ) [NeZero L] (hlam : 3 ≤ ArithmeticFunction.carmichael L)
    (k : ℕ) (hkL : k.Coprime L) (Y r : ℕ) (hr : 0 < r) (C : ℕ) (hC : C < 2 ^ r) (P : Finset ℕ)
    (hexcept : k * L + 1 ∉ P) (hcount : r * totientProductCap L ≤ P.card)
    (hcop : ∀ p ∈ P, p.Coprime L) (hprime : ∀ p ∈ P, p.Prime) (hbound : ∀ p ∈ P, p ≤ Y)
    (hform : ∀ p ∈ P, ∃ d, d ∣ L ∧ p = d * k + 1) :
    ∃ U : Finset ℕ,
      U ⊆ P ∧
        2 ≤ U.card ∧
        (∏ p ∈ U, (p : ZMod L)) = 1 ∧
        C < (∏ p ∈ U, p) ∧ (∏ p ∈ U, p) ≤ max 1 C * Y ^ totientProductCap L := by
  let : NeZero (ArithmeticFunction.carmichael L) := ⟨((by decide : 0 < 3).trans_le hlam).ne'⟩
  induction r generalizing C P with
  | zero => exact (Nat.lt_irrefl 0 hr).elim
  | succ r
    ih =>
    have hcap : totientProductCap L ≤ P.card := by
      rw [Nat.succ_mul] at hcount
      exact (Nat.le_add_left _ _).trans hcount
    obtain ⟨U, hUP, hU₂, hUcap, hUmod⟩ :=
      progression_unitProd_totient L hlam P k hkL hcop hform
        (by simpa only [Finset.erase_eq_of_notMem hexcept] using hcap)
    rw [Finset.erase_eq_of_notMem hexcept] at hUP
    let b := ∏ p ∈ U, p
    have hbY : b ≤ Y ^ totientProductCap L := by
      obtain ⟨p, hp⟩ := Finset.card_pos.mp ((by decide : 0 < 2).trans_le hU₂)
      have hY : 1 ≤ Y := (hprime p (hUP hp)).pos.trans_le (hbound p (hUP hp))
      exact
        (Finset.prod_le_pow_card U id Y (fun p hp => hbound p (hUP hp))).trans
          (Nat.pow_le_pow_right hY hUcap)
    have hb₂ : 2 ≤ b := by
      obtain ⟨p, hp⟩ := Finset.card_pos.mp ((by decide : 0 < 2).trans_le hU₂)
      have hpos :=
        Finset.prod_pos (s := U.erase p)
          (fun q hq => (hprime q (hUP (Finset.mem_erase.mp hq).2)).pos)
      calc
        2 ≤ p := (hprime p (hUP hp)).two_le
        _ ≤ p * ∏ q ∈ U.erase p, q := Nat.le_mul_of_pos_right p hpos
        _ = b := (Nat.mul_comm _ _).trans (Finset.prod_erase_mul U id hp)
    by_cases hCb : C < b
    · exact ⟨U, hUP, hU₂, hUmod, hCb, hbY.trans (Nat.le_mul_of_pos_left _ (le_max_left 1 C))⟩
    · have hbC := Nat.le_of_not_gt hCb
      have hb₀ := (by decide : 0 < 2).trans_le hb₂
      have hdiv₁ : 1 ≤ C / b := (Nat.le_div_iff_mul_le hb₀).mpr (by simpa only [one_mul] using hbC)
      have hdiv : C / b < 2 ^ r :=
        (Nat.div_lt_iff_lt_mul hb₀).mpr
          (hC.trans_le
            (by
              rw [pow_succ]; exact Nat.mul_le_mul_left _ hb₂))
      have hr₀ : 0 < r := by
        by_contra hn
        have hrz : r = 0 := Nat.eq_zero_of_not_pos hn
        rw [hrz, pow_zero] at hdiv
        exact (not_lt_of_ge hdiv₁) hdiv
      let Q := P \ U
      have hQP : Q ⊆ P := Finset.sdiff_subset
      have hQcard : r * totientProductCap L ≤ Q.card := by
        have hpart := Finset.card_sdiff_add_card_eq_card hUP
        change Q.card + U.card = P.card at hpart
        rw [Nat.succ_mul] at hcount
        rw [← hpart] at hcount
        exact Nat.le_of_add_le_add_right ((Nat.add_le_add_left hUcap _).trans hcount)
      obtain ⟨V, hVQ, hV₂, hVmod, hCV, hVbound⟩ :=
        ih hr₀ (C / b) hdiv Q (fun h => hexcept (hQP h)) hQcard (fun p h => hcop p (hQP h))
          (fun p h => hprime p (hQP h)) (fun p h => hbound p (hQP h)) (fun p h => hform p (hQP h))
      have hdisj : Disjoint U V :=
        Finset.disjoint_left.mpr (fun p hp hV => (Finset.mem_sdiff.mp (hVQ hV)).2 hp)
      refine
        ⟨U ∪ V, Finset.union_subset hUP (hVQ.trans hQP),
          hU₂.trans (Finset.card_le_card Finset.subset_union_left), ?_, ?_, ?_⟩
      · rw [Finset.prod_union hdisj, hUmod, hVmod, mul_one]
      · rw [Finset.prod_union hdisj]
        exact ((Nat.div_lt_iff_lt_mul hb₀).mp hCV).trans_eq (Nat.mul_comm _ _)
      · rw [max_eq_right hdiv₁] at hVbound
        rw [Finset.prod_union hdisj]
        change b * (∏ p ∈ V, p) ≤ max 1 C * Y ^ totientProductCap L
        calc
          _ ≤ b * ((C / b) * Y ^ totientProductCap L) := Nat.mul_le_mul_left _ hVbound
          _ ≤ _ := by
            rw [← Nat.mul_assoc, Nat.mul_comm b (C / b)]
            exact Nat.mul_le_mul_right _ ((Nat.div_mul_le_self C b).trans (le_max_right 1 C))

/-- A realized signature class with `r` segment lengths supplies a
Carmichael number above `C` with at most one segment's multiplicative
overshoot. The raw primes need only avoid the seed factors and the bases. -/
theorem chained_carmichael_of_signatures (L : ℕ) [NeZero L]
    (hlam : 3 ≤ ArithmeticFunction.carmichael L) (k : ℕ) (hkL : k.Coprime L) (Y r : ℕ) (hr : 0 < r)
    (C : ℕ) (hC : C < 2 ^ r) (W P : Finset ℕ) (hcop : ∀ p ∈ P, p.Coprime L)
    (hprime : ∀ p ∈ P, p.Prime) (hbound : ∀ p ∈ P, p ≤ Y)
    (hform : ∀ p ∈ P, ∃ d, d ∣ L ∧ p = d * k + 1) (hmod : ∀ p ∈ P, p % 4 = 3) (hW : ∀ b ∈ W, 0 < b)
    (havoid : ∀ p ∈ P, ∀ b ∈ W, ¬p ∣ b) :
    let P' := P.erase (k * L + 1)
    legendreSignatureCount W P' * (r * totientProductCap L - 1) < P'.card →
      ∃ n : ℕ,
        C < n ∧
          n ≤ max 1 C * Y ^ totientProductCap L ∧
          Nat.IsCarmichael n ∧ ∀ b ∈ W, PrimeTest.StrongMillerRabinPass n (b : ZMod n) := by
  dsimp only
  intro hsize
  let P' := P.erase (k * L + 1)
  have hP' : P' ⊆ P := Finset.erase_subset _ _
  obtain ⟨Q, hQ, hprimeQ, hcount, hsign⟩ :=
    exists_large_realized_signature_class W (r * totientProductCap L - 1)
      (fun p h => hprime p (hP' h)) (fun p h => havoid p (hP' h)) hsize
  have hQP := hQ.trans hP'
  have hcard : r * totientProductCap L ≤ Q.card := Nat.le_of_pred_lt hcount
  obtain ⟨U, hU, hU₂, hUmod, hCn, hn⟩ :=
    progression_chain_product L hlam k hkL Y r hr C hC Q (fun h => Finset.notMem_erase _ _ (hQ h))
      hcard (fun p h => hcop p (hQP h)) hprimeQ (fun p h => hbound p (hQP h))
      (fun p h => hform p (hQP h))
  have hUP := hU.trans hQP
  have hprimeU (p : ℕ) (h : p ∈ U) := hprime p (hUP h)
  obtain ⟨hcar, horder, hprod⟩ :=
    carmichael_primeProduct_of_progression L k hkL hprimeU hU₂ (fun p h => hform p (hUP h)) hUmod
  have hpass :=
    strongMillerRabinPass_all_of_signature_class (Q := U) (K := k * L) W hprimeU hU₂ horder hprod
      (fun p h => hmod p (hUP h)) hW (fun p h => havoid p (hUP h))
      (fun p hp q hq => hsign p (hU hp) q (hU hq))
  exact ⟨_, hCn, hn, hcar, hpass⟩

end PseudoPrime.PrimeTest.MillerRabin.AGP
