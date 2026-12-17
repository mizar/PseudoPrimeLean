/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.NumberTheory.SmoothNumbers
import Mathlib.Tactic.Linarith

/-! # Counting smooth products with a binary size budget -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Number of positive integers at most 2^h whose prime divisors are
strictly smaller than q. The strict bound makes adjoining q explicit. -/
def smoothCount (q h : ℕ) : ℕ :=
  (Nat.smoothNumbersUpTo (2 ^ h) q).card

/-- Increasing either budget preserves every product already counted. -/
theorem smooth_count_mono {p q h k : ℕ} (hp : p ≤ q) (hh : h ≤ k) :
    smoothCount p h ≤ smoothCount q k := by
  apply Finset.card_le_card
  intro x hx
  obtain ⟨hu, hs⟩ := Nat.mem_smoothNumbersUpTo.mp hx
  exact
    Nat.mem_smoothNumbersUpTo.mpr
      ⟨hu.trans (Nat.pow_le_pow_right (by decide) hh), Nat.smoothNumbers_mono hp hs⟩

private theorem prime_mem_smooth {p : ℕ} (hp : p.Prime) : p ∈ Nat.smoothNumbers (p + 1) := by
  apply Nat.mem_smoothNumbers'.mpr
  intro q _ hd
  exact Nat.lt_succ_of_le (Nat.le_of_dvd hp.pos hd)

/-- Adjoin a prime p at binary cost w. Products not divisible by p and
those obtained by adjoining one more p are disjoint. The latter may
already contain p, so repetition is allowed. -/
theorem smooth_count_step {p w h k : ℕ} (hp : p.Prime) (hw : p ≤ 2 ^ w) (hk : w + h ≤ k) :
    smoothCount p k + smoothCount (p + 1) h ≤ smoothCount (p + 1) k := by
  let S := Nat.smoothNumbersUpTo (2 ^ k) p
  let T := Nat.smoothNumbersUpTo (2 ^ h) (p + 1)
  have hd : Disjoint S (T.image (p * ·)) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hy
    exact
      (lt_irrefl p)
        (Nat.mem_smoothNumbers'.mp (Nat.mem_smoothNumbersUpTo.mp hx).2 p hp (dvd_mul_right p y))
  have he : (T.image (p * ·)).card = T.card :=
    Finset.card_image_of_injective T (fun _ _ h ↦ Nat.eq_of_mul_eq_mul_left hp.pos h)
  change S.card + T.card ≤ _
  rw [← he, ← Finset.card_union_of_disjoint hd]
  apply Finset.card_le_card
  intro x hx
  rcases Finset.mem_union.mp hx with hl | hr
  · obtain ⟨hu, hs⟩ := Nat.mem_smoothNumbersUpTo.mp hl
    exact Nat.mem_smoothNumbersUpTo.mpr ⟨hu, Nat.smoothNumbers_mono (Nat.le_succ p) hs⟩
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hr
  obtain ⟨hu, hs⟩ := Nat.mem_smoothNumbersUpTo.mp hy
  refine Nat.mem_smoothNumbersUpTo.mpr ⟨?_, Nat.mul_mem_smoothNumbers (prime_mem_smooth hp) hs⟩
  exact
    (Nat.mul_le_mul hw hu).trans
      ((pow_add (2 : ℕ) w h).symm.le.trans (Nat.pow_le_pow_right (by decide) hk))

/-- Apply the unbounded knapsack recurrence for a single prime of cost w.
The fuel is the maximum number of copies, sufficient at 24 for the small
products in the first eight primes. -/
def addSmoothPrime (w : ℕ) (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, h => f h
  | k + 1, h => if w ≤ h then f h + addSmoothPrime w f k (h - w) else f h

private theorem add_prime_le {p w : ℕ} {f : ℕ → ℕ} (hp : p.Prime) (hw : p ≤ 2 ^ w)
    (hf : ∀ h, f h ≤ smoothCount p h) (k h : ℕ) :
    addSmoothPrime w f k h ≤ smoothCount (p + 1) h := by
  have hl (j : ℕ) := (hf j).trans (smooth_count_mono (Nat.le_succ p) le_rfl)
  induction k generalizing h with
  | zero => exact hl h
  | succ k ih =>
    rw [addSmoothPrime]
    split
    · next he =>
        exact
          (Nat.add_le_add (hf h) (ih _)).trans (smooth_count_step hp hw (Nat.add_sub_of_le he).le)
    · exact hl h

/-- The lower count after adjoining the first eight primes with costs
1, 2, 3, 3, 4, 4, 5, 5. This is A(h) for the small-product certificate. -/
def eightSmooth : ℕ → ℕ :=
  let f := fun _ : ℕ ↦ 1
  let step := fun w g ↦ addSmoothPrime w g 24
  step 5 (step 5 (step 4 (step 4 (step 3 (step 3 (step 2 (step 1 f)))))))

/-- The first eight prime costs bound the count through 19. Apply the
disjoint recursion and enlarge the prime threshold between steps. -/
theorem eight_smooth_le (h : ℕ) : eightSmooth h ≤ smoothCount 20 h := by
  have base (k : ℕ) : 1 ≤ smoothCount 2 k := by
    apply Finset.card_pos.mpr
    refine ⟨1, Nat.mem_smoothNumbersUpTo.mpr ⟨Nat.one_le_pow _ _ (by decide), ?_⟩⟩
    exact Nat.mem_smoothNumbers'.mpr fun _ hp hd ↦ (hp.ne_one (Nat.dvd_one.mp hd)).elim
  have step {p q w : ℕ} {f : ℕ → ℕ} (hp : p.Prime) (hw : p ≤ 2 ^ w) (hq : q ≤ p)
    (hf : ∀ k, f k ≤ smoothCount q k) :=
    add_prime_le hp hw (fun k ↦ (hf k).trans (smooth_count_mono hq le_rfl)) 24
  have h2 := step Nat.prime_two (by decide : 2 ≤ 2 ^ 1) (by decide) (f := fun _ ↦ 1) base
  have h3 := step Nat.prime_three (by decide : 3 ≤ 2 ^ 2) (by decide) h2
  have h5 := step (by decide : Nat.Prime 5) (by decide : 5 ≤ 2 ^ 3) (by decide) h3
  have h7 := step (by decide : Nat.Prime 7) (by decide : 7 ≤ 2 ^ 3) (by decide) h5
  have h11 := step (by decide : Nat.Prime 11) (by decide : 11 ≤ 2 ^ 4) (by decide) h7
  have h13 := step (by decide : Nat.Prime 13) (by decide : 13 ≤ 2 ^ 4) (by decide) h11
  have h17 := step (by decide : Nat.Prime 17) (by decide : 17 ≤ 2 ^ 5) (by decide) h13
  exact step (by decide : Nat.Prime 19) (by decide : 19 ≤ 2 ^ 5) (by decide) h17 h

end PseudoPrime.PrimeTestBounds.MillerRabin
