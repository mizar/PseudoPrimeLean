/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.Analysis.PhaseGram
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # An off-diagonal lower bound for finite exponential sums -/

@[expose] public section

namespace PseudoPrime.Analysis

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The total squared mass times the squared sample count is bounded
by the number of frequencies times the Gram sum. Apply Cauchy-Schwarz to
the weights and use the nonnegative Gram diagonal for the resonance test. -/
theorem phase_gram_mass (b a : ι → ℝ) (t : κ → ℝ) (hb : ∀ i, 0 ≤ b i) :
    (∑ i, b i) ^ 2 * (Fintype.card κ : ℝ) ^ 2 ≤
      (Fintype.card ι : ℝ) * ∑ p : κ × κ, ‖phaseExponential b a (t p.1 - t p.2)‖ ^ 2 := by
  have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := b)
  rw [Finset.card_univ] at h
  refine (mul_le_mul_of_nonneg_right h (sq_nonneg _)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (phase_gram_lower b a t hb) (Nat.cast_nonneg _)

omit [Fintype κ] in
/-- For any real scaling c, a bound for all off-diagonal samples
extends to the full array by adding c times the squared total on the
diagonal. Evaluate a zero argument exactly. -/
private theorem phase_entry_bound [DecidableEq κ] (b a : ι → ℝ) (t : κ → ℝ) {c : ℝ}
    (h : ∀ i j, i ≠ j → c * ‖phaseExponential b a (t i - t j)‖ ^ 2 ≤ (∑ r, b r) ^ 2) (i j : κ) :
    c * ‖phaseExponential b a (t i - t j)‖ ^ 2 ≤
      (∑ r, b r) ^ 2 + if i = j then c * (∑ r, b r) ^ 2 else 0 := by
  by_cases hij : i = j
  · rw [ite_eq_left hij, hij, sub_self, phaseExponential_zero, Complex.norm_real, Real.norm_eq_abs,
      sq_abs]
    exact le_add_of_nonneg_left (sq_nonneg _)
  · rw [ite_eq_right hij, add_zero]
    exact h i j hij

/-- If every distinct sample pair satisfies the proposed scaled upper
bound, each row has one diagonal contribution in addition to a constant
sum. Sum the pointwise estimate and count that contribution once. -/
private theorem phase_row_bound (b a : ι → ℝ) (t : κ → ℝ) {c : ℝ}
    (h : ∀ i j, i ≠ j → c * ‖phaseExponential b a (t i - t j)‖ ^ 2 ≤ (∑ r, b r) ^ 2) (i : κ) :
    c * ∑ j, ‖phaseExponential b a (t i - t j)‖ ^ 2 ≤
      ((Fintype.card κ : ℝ) + c) * (∑ r, b r) ^ 2 := by
  let _ := Classical.decEq κ
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum (fun j _ => phase_entry_bound b a t h i j)).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.sum_ite_eq,
    ite_eq_left (Finset.mem_univ i), add_mul]

/-- The scaled Gram sum is at most J(J+c) times the squared total if
all off-diagonal entries satisfy the scaled bound. Sum the row bounds
to compare with the lower bound from the frequency diagonal. -/
private theorem phase_gram_upper (b a : ι → ℝ) (t : κ → ℝ) {c : ℝ}
    (h : ∀ i j, i ≠ j → c * ‖phaseExponential b a (t i - t j)‖ ^ 2 ≤ (∑ r, b r) ^ 2) :
    c * ∑ p : κ × κ, ‖phaseExponential b a (t p.1 - t p.2)‖ ^ 2 ≤
      (Fintype.card κ : ℝ) * (((Fintype.card κ : ℝ) + c) * (∑ r, b r) ^ 2) := by
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine (Finset.sum_le_sum (fun i _ => phase_row_bound b a t h i)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- If the real sample count J is larger than twice the frequency
count m, the Gram lower bound and row upper bound disagree for every
positive squared total B. Factor the difference as J(J−2m)B. -/
private theorem phase_gram_gap {J m B : ℝ} (hJ : 0 < J) (hm : 2 * m < J) (hB : 0 < B) :
    J * ((J + 2 * m) * B) < 2 * (B * J ^ 2) := by
  have h := mul_pos (mul_pos hJ (sub_pos.mpr hm)) hB
  linarith only [h]

/-- Any family of more than twice as many samples as nonnegative
weights of positive total contains two different indices with
scaled squared magnitude above the squared total. The sample values
need not be distinct. Compare the two Gram bounds. -/
theorem exists_phase_pair (b a : ι → ℝ) (t : κ → ℝ) (hb : ∀ i, 0 ≤ b i) (hs : 0 < ∑ i, b i)
    (hc : 2 * (Fintype.card ι : ℝ) < Fintype.card κ) :
    ∃ i j,
      i ≠ j ∧
        (∑ r, b r) ^ 2 < 2 * (Fintype.card ι : ℝ) * ‖phaseExponential b a (t i - t j)‖ ^ 2 := by
  by_contra h
  have h₁ :=
    phase_gram_upper b a t (c := 2 * (Fintype.card ι : ℝ))
      (fun i j hne => le_of_not_gt (fun he => h ⟨i, j, hne, he⟩))
  have h₂ := mul_le_mul_of_nonneg_left (phase_gram_mass b a t hb) (zero_le_two : (0 : ℝ) ≤ 2)
  rw [← mul_assoc 2 (Fintype.card ι : ℝ)] at h₂
  have hκ := lt_of_le_of_lt (mul_nonneg zero_le_two (Nat.cast_nonneg _)) hc
  exact (phase_gram_gap hκ hc (pow_pos hs 2)).not_ge (h₂.trans h₁)

/-- For a positive lag between j and i bounded by n, the sample
difference is the positive integer multiple (i−j)q. Transfer the
strict lower bound without dividing by the argument or the mass. -/
private theorem phase_lag_of_lt (b a : ι → ℝ) (q : ℝ) {i j n : ℕ} (hji : j < i) (hin : i ≤ n)
    (h :
      (∑ r, b r) ^ 2 <
        2 * (Fintype.card ι : ℝ) * ‖phaseExponential b a ((i : ℝ) * q - j * q)‖ ^ 2) :
    ∃ d : ℕ,
      1 ≤ d ∧
        d ≤ n ∧ (∑ r, b r) ^ 2 < 2 * (Fintype.card ι : ℝ) * ‖phaseExponential b a (d * q)‖ ^ 2 := by
  refine ⟨i - j, Nat.sub_pos_of_lt hji, (Nat.sub_le _ _).trans hin, ?_⟩
  rw [Nat.cast_sub hji.le, sub_mul]
  exact h

/-- A finite phase sum on m frequencies, with nonnegative weights of
positive total, exceeds that total divided by √(2m) at some multiple
dq with 1 ≤ d ≤ 2m. Apply the Gram bound to 2m+1 equally spaced samples
and use the symmetry of the squared magnitude. -/
theorem exists_phase_lag (b a : ι → ℝ) (q : ℝ) (hb : ∀ i, 0 ≤ b i) (hs : 0 < ∑ i, b i) :
    ∃ d : ℕ,
      1 ≤ d ∧
        d ≤ 2 * Fintype.card ι ∧
        (∑ i, b i) ^ 2 < 2 * (Fintype.card ι : ℝ) * ‖phaseExponential b a (d * q)‖ ^ 2 := by
  let n := 2 * Fintype.card ι
  have hc : 2 * (Fintype.card ι : ℝ) < Fintype.card (Fin (n + 1)) := by
    rw [Fintype.card_fin, Nat.cast_add, Nat.cast_one, show n = 2 * Fintype.card ι from rfl,
      Nat.cast_mul, Nat.cast_ofNat]
    exact lt_add_of_pos_right _ zero_lt_one
  obtain ⟨i, j, hne, h⟩ := exists_phase_pair b a (fun i : Fin (n + 1) => (i.val : ℝ) * q) hb hs hc
  rcases lt_or_gt_of_ne (fun he => hne (Fin.ext he)) with hij | hji
  · rw [← neg_sub (j.val * q) (i.val * q), phaseExponential_neg_sq] at h
    exact phase_lag_of_lt b a q hij (Nat.lt_succ_iff.mp j.isLt) h
  · exact phase_lag_of_lt b a q hji (Nat.lt_succ_iff.mp i.isLt) h

end PseudoPrime.Analysis
