/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.ArithmeticFunction.Zeta

/-! # Reciprocal sums weighted by the number of distinct prime divisors -/

namespace PseudoPrime.AnalyticNumberTheory.Arithmetic

/-- Each nontrivial integer has at least `k` ordered factorizations into `k` factors.
The Dirichlet convolution gains the term at one at each step. -/
private theorem zeta_pow_apply_ge {n : ℕ} (hn : 1 < n) (k : ℕ) :
    k ≤ (ArithmeticFunction.zeta ^ k) n := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    rw [pow_succ', ArithmeticFunction.zeta_mul_apply]
    have hsub : {1, n} ⊆ n.divisors := by
      intro d hd
      rcases Finset.mem_insert.mp hd with rfl | hd
      · exact Nat.mem_divisors.mpr ⟨one_dvd _, Nat.ne_of_gt (Nat.zero_lt_of_lt hn)⟩
      · rw [Finset.mem_singleton] at hd
        exact Nat.mem_divisors.mpr ⟨hd ▸ dvd_rfl, Nat.ne_of_gt (Nat.zero_lt_of_lt hn)⟩
    have hsum :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (f := fun d ↦ (ArithmeticFunction.zeta ^ k) d)
        (fun _ _ _ ↦ Nat.zero_le _)
    have hm : ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ k).IsMultiplicative :=
      ArithmeticFunction.isMultiplicative_zeta.pow
    rw [Finset.sum_insert (by simpa only [Finset.mem_singleton] using (ne_of_lt hn)),
      Finset.sum_singleton, hm.map_one] at hsum
    simpa only [Nat.add_comm] using (Nat.add_le_add_left ih 1).trans hsum

/-- The prime-power lower bounds multiply over the support of the factorization. -/
private theorem prime_factor_weight_le_zeta_pow {n : ℕ} (hn : n ≠ 0) (k : ℕ) :
    k ^ n.primeFactors.card ≤ (ArithmeticFunction.zeta ^ k) n := by
  have hm : ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ k).IsMultiplicative :=
    ArithmeticFunction.isMultiplicative_zeta.pow
  rw [hm.multiplicative_factorization _ hn, Finsupp.prod, Nat.support_factorization, ←
    Finset.prod_const]
  apply Finset.prod_le_prod
  intro p hp
  have hpf : 0 < n.factorization p :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ hp))
  exact
    zeta_pow_apply_ge
      ((Nat.prime_of_mem_primeFactors hp).one_lt.trans_le (Nat.le_self_pow hpf.ne' _)) k

/-- Sum a natural-valued arithmetic function with reciprocal weights up to `N`. -/
private noncomputable def reciprocalSum (N : ℕ) (f : ArithmeticFunction ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N, (f n : ℝ) / n

/-- Products up to `N` uniquely identify the index of each factor pair.
Dropping the product cutoff leaves a sum over the square of the interval. -/
private theorem sum_divisor_pairs_le (N : ℕ) (F : ℕ × ℕ → ℝ) (hF : ∀ ab, 0 ≤ F ab) :
    (∑ n ∈ Finset.Icc 1 N, ∑ ab ∈ n.divisorsAntidiagonal, F ab) ≤
      ∑ ab ∈ (Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N), F ab := by
  rw [Finset.sum_sigma' _ _ (fun _ ab ↦ F ab)]
  classical
  refine
    Finset.sum_le_sum_of_injOn (fun x : Σ _ : ℕ, ℕ × ℕ ↦ x.2) ?_ ?_ (fun _ _ ↦ le_rfl) fun ab _ _ ↦
      hF ab
  · rintro ⟨n, ab⟩ hn ⟨m, cd⟩ hm h
    change ab = cd at h
    subst cd
    have hen := (Nat.mem_divisorsAntidiagonal.mp (Finset.mem_sigma.mp hn).2).1
    have hem := (Nat.mem_divisorsAntidiagonal.mp (Finset.mem_sigma.mp hm).2).1
    change ab.1 * ab.2 = n at hen
    change ab.1 * ab.2 = m at hem
    exact congrArg (fun j : ℕ ↦ (⟨j, ab⟩ : Σ _ : ℕ, ℕ × ℕ)) (hen.symm.trans hem)
  · intro ab hab
    obtain ⟨⟨n, cd⟩, hmem, heq⟩ := Finset.mem_image.mp hab
    change cd = ab at heq
    subst cd
    obtain ⟨hn, hn'⟩ := Finset.mem_sigma.mp hmem
    obtain ⟨h, hne⟩ := Nat.mem_divisorsAntidiagonal.mp hn'
    have h1 : ab.1 ≠ 0 := fun hw ↦ hne (by rw [← h, hw, zero_mul])
    have h2 : ab.2 ≠ 0 := fun hw ↦ hne (by rw [← h, hw, mul_zero])
    have hN := (Finset.mem_Icc.mp hn).2
    exact
      Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr
            ⟨Nat.one_le_iff_ne_zero.mpr h1,
              (Nat.le_of_dvd (Nat.pos_of_ne_zero hne) (h ▸ dvd_mul_right ab.1 ab.2)).trans hN⟩,
          Finset.mem_Icc.mpr
            ⟨Nat.one_le_iff_ne_zero.mpr h2,
              (Nat.le_of_dvd (Nat.pos_of_ne_zero hne) (h ▸ dvd_mul_left ab.2 ab.1)).trans hN⟩⟩

/-- The reciprocal sum of a Dirichlet convolution is at most the product
of the truncated reciprocal sums. Denominators factor on every pair. -/
private theorem reciprocal_sum_mul_le (N : ℕ) (f g : ArithmeticFunction ℕ) :
    reciprocalSum N (f * g) ≤ reciprocalSum N f * reciprocalSum N g := by
  let S := Finset.Icc 1 N
  let F (ab : ℕ × ℕ) := ((f ab.1 : ℝ) / ab.1) * ((g ab.2 : ℝ) / ab.2)
  have he : reciprocalSum N (f * g) = ∑ n ∈ S, ∑ ab ∈ n.divisorsAntidiagonal, F ab := by
    apply Finset.sum_congr rfl
    intro n _
    rw [ArithmeticFunction.mul_apply, Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun ab hab ↦ ?_
    dsimp only [F]
    rw [← (Nat.mem_divisorsAntidiagonal.mp hab).1, Nat.cast_mul, Nat.cast_mul, div_mul_div_comm]
  have hprod : reciprocalSum N f * reciprocalSum N g = ∑ ab ∈ S ×ˢ S, F ab := by
    rw [Finset.sum_product, reciprocalSum, reciprocalSum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
  rw [he, hprod]
  exact
    sum_divisor_pairs_le N F
      (fun ab ↦
        mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
          (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))

/-- The convolution unit contributes exactly its summand at one. -/
private theorem reciprocal_sum_one {N : ℕ} (hN : 1 ≤ N) : reciprocalSum N 1 = 1 := by
  unfold reciprocalSum
  have h1 : 1 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨le_rfl, hN⟩
  rw [← Finset.sum_erase_add _ _ h1]
  have hzero : ∑ n ∈ (Finset.Icc 1 N).erase 1, ((1 : ArithmeticFunction ℕ) n : ℝ) / n = 0 := by
    apply Finset.sum_eq_zero
    intro n hn
    rw [ArithmeticFunction.one_apply, ite_eq_right (Finset.mem_erase.mp hn).1, Nat.cast_zero,
      zero_div]
  rw [hzero, zero_add, ArithmeticFunction.one_apply, ite_eq_left rfl, Nat.cast_one, div_one]

/-- The reciprocal sum of zeta is the harmonic sum up to the cutoff. -/
private theorem reciprocal_sum_zeta_le (N : ℕ) :
    reciprocalSum N ArithmeticFunction.zeta ≤ 1 + Real.log N := by
  have h : reciprocalSum N ArithmeticFunction.zeta = (harmonic N : ℝ) := by
    rw [reciprocalSum, harmonic_eq_sum_Icc, Rat.cast_sum]
    apply Finset.sum_congr rfl
    intro n hn
    have hn0 := Nat.one_le_iff_ne_zero.mp (Finset.mem_Icc.mp hn).1
    rw [ArithmeticFunction.zeta_apply_ne hn0, Nat.cast_one, one_div, Rat.cast_inv, Rat.cast_natCast]
  exact h.le.trans (harmonic_le_one_add_log N)

/-- Iterating the convolution bound gives a power of the harmonic upper bound. -/
private theorem reciprocal_sum_zeta_pow_le {N : ℕ} (hN : 1 ≤ N) (k : ℕ) :
    reciprocalSum N (ArithmeticFunction.zeta ^ k) ≤ (1 + Real.log N) ^ k := by
  have hlog := Real.log_nonneg (Nat.one_le_cast.mpr hN)
  induction k with
  | zero => rw [pow_zero, pow_zero, reciprocal_sum_one hN]
  | succ k ih =>
    rw [pow_succ]
    exact
      (reciprocal_sum_mul_le _ _ _).trans
        (mul_le_mul ih (reciprocal_sum_zeta_le N)
          (Finset.sum_nonneg fun _ _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
          (pow_nonneg (add_nonneg zero_le_one hlog) _))

/-- On any subset of `[1,N]`, the reciprocal sum with weight `k^ω(q)` is at
most `(1 + log N)^k`, where `ω(q)` counts distinct prime divisors. The `k`-fold
Dirichlet power of zeta majorizes the weight, and its reciprocal sum is bounded
by submultiplicativity. This gives logarithmic bounds for grouped sieve errors. -/
public theorem prime_factor_weight_recip_sum_le {N : ℕ} {Q : Finset ℕ} (hN : 1 ≤ N)
    (hQ : Q ⊆ Finset.Icc 1 N) (k : ℕ) :
    (∑ q ∈ Q, (k : ℝ) ^ q.primeFactors.card / q) ≤ (1 + Real.log N) ^ k := by
  refine le_trans ?_ (reciprocal_sum_zeta_pow_le hN k)
  unfold reciprocalSum
  calc
    _ ≤ ∑ q ∈ Q, (((ArithmeticFunction.zeta ^ k) q : ℕ) : ℝ) / q := by
      apply Finset.sum_le_sum
      intro q hq
      have hqpos := (Finset.mem_Icc.mp (hQ hq)).1
      have hf := prime_factor_weight_le_zeta_pow (Nat.one_le_iff_ne_zero.mp hqpos) k
      exact div_le_div_of_nonneg_right (by exact_mod_cast hf) (Nat.cast_nonneg _)
    _ ≤ _ :=
      Finset.sum_le_sum_of_subset_of_nonneg hQ fun _ _ _ ↦
        div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

end PseudoPrime.AnalyticNumberTheory.Arithmetic
