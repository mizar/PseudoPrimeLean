/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.Analysis.PhaseGramBound
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Data.Sym.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Symmetric powers of nonnegative phase sums -/

@[expose] public section

namespace PseudoPrime.Analysis

variable {ι : Type*}

/-- Multiplying the terms of a phase sum indexed by any multiset adds
the frequencies and multiplies the weights. This induction handles
arbitrary repetitions without constructing an ordered tuple. -/
private theorem phase_prod (b a : ι → ℝ) (u : ℝ) (s : Multiset ι) :
    (s.map (fun i => (b i : ℂ) * Complex.exp ((u * a i : ℝ) * Complex.I))).prod =
      ((s.map b).prod : ℂ) * Complex.exp ((u * (s.map a).sum : ℝ) * Complex.I) := by
  induction s using Multiset.induction_on with
  | empty =>
    simp only [Multiset.map_zero, Multiset.sum_zero, Multiset.prod_zero, mul_zero,
      Complex.ofReal_one, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul]
  | cons i s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, ih, Multiset.map_cons, Multiset.prod_cons,
      Multiset.map_cons, Multiset.sum_cons, mul_add, Complex.ofReal_add, add_mul, Complex.exp_add,
      Complex.ofReal_mul (b i) (s.map b).prod, mul_mul_mul_comm]

/-- The coefficient of each frequency multiset in a power is nonnegative
when all input weights are. Use the permutation count and the product
bound, preparing the diagonal estimate after the multinomial expansion. -/
private theorem phase_coeff_nonneg [DecidableEq ι] (b : ι → ℝ) (hb : ∀ i, 0 ≤ b i)
    (s : Multiset ι) : 0 ≤ (s.countPerms : ℝ) * (s.map b).prod := by
  refine mul_nonneg (Nat.cast_nonneg _) (Multiset.prod_nonneg ?_)
  intro x hx
  obtain ⟨i, _, hi⟩ := Multiset.mem_map.mp hx
  exact hi ▸ hb i

/-- For real frequencies and nonnegative weights, expand the kth
power into one term per multiset of size k. Apply the finite multinomial
theorem to both the coefficients and the exponentials. The two
identities allow the Gram bound with a smaller frequency count. -/
private theorem phase_power_terms [Fintype ι] [DecidableEq ι] (b a : ι → ℝ) (hb : ∀ i, 0 ≤ b i)
    (k : ℕ) :
    ∃ w r : Sym ι k → ℝ,
      (∀ s, 0 ≤ w s) ∧
        (∑ s, w s) = (∑ i, b i) ^ k ∧ ∀ u, phaseExponential w r u = phaseExponential b a u ^ k := by
  refine
    ⟨fun s => (s.val.countPerms : ℝ) * (s.val.map b).prod, fun s => (s.val.map a).sum, fun s =>
      phase_coeff_nonneg b hb s.val, ?_, ?_⟩
  · rw [Finset.sum_pow, Finset.sym_univ]
  · intro u
    rw [phaseExponential, phaseExponential, Finset.sum_pow, Finset.sym_univ]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    rw [phase_prod, Complex.ofReal_mul, Complex.ofReal_natCast, mul_assoc]

/-- The number of unordered selections of k among n frequencies, with
repetition, equals binomial(n+k−1,k). Doubling this number gives the
largest integer lag required by the finite power estimate. -/
def phaseLagLimit (n k : ℕ) : ℕ :=
  2 * (n + k - 1).choose k

/-- For m real frequencies with nonnegative coefficients of positive
total B, some lag d between one and R = 2 binomial(m+k−1,k) satisfies
B^(2k) < R |F(dq)|^(2k). Lift to the kth symmetric power and apply the
Gram lower bound. This avoids roots and separation assumptions. -/
theorem exists_phase_power_lag [Fintype ι] (b a : ι → ℝ) (q : ℝ) (hb : ∀ i, 0 ≤ b i)
    (hs : 0 < ∑ i, b i) (k : ℕ) :
    ∃ d : ℕ,
      1 ≤ d ∧
        d ≤ phaseLagLimit (Fintype.card ι) k ∧
        (∑ i, b i) ^ (k * 2) <
          (phaseLagLimit (Fintype.card ι) k : ℝ) * ‖phaseExponential b a (d * q)‖ ^ (k * 2) := by
  let _ := Classical.decEq ι
  obtain ⟨w, r, hw, he, hp⟩ := phase_power_terms b a hb k
  have hpos : 0 < ∑ s, w s := he.symm ▸ pow_pos hs k
  obtain ⟨d, hd, hu, hg⟩ := exists_phase_lag w r q hw hpos
  rw [Sym.card_sym_eq_choose] at hu
  rw [he, Sym.card_sym_eq_choose, hp, norm_pow] at hg
  refine ⟨d, hd, hu, ?_⟩
  rw [phaseLagLimit, Nat.cast_mul, Nat.cast_ofNat, pow_mul, pow_mul ‖phaseExponential b a _‖]
  exact hg

end PseudoPrime.Analysis
