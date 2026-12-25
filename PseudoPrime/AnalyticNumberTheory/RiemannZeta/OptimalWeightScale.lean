/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalBlockMean

/-! # Squarefree coefficient bounds for the Selberg weights -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- The squarefree envelope μ(n)² n/φ(n) vanishes off the
support of the truncated weights. Its square is the summand of (E4). -/
@[expose]
noncomputable def sieveBeta (n : ℕ) : ℝ :=
  if Squarefree n then (n : ℝ) / n.totient else 0

/-- The envelope is nonnegative even at zero, so it may be used
as a majorant on extended index sets. -/
theorem sieve_beta_nonneg (n : ℕ) : 0 ≤ sieveBeta n := by
  unfold sieveBeta
  split
  · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · exact le_rfl

/-- On squarefree products the factors are coprime and the
totient splits. Otherwise the left side vanishes. -/
theorem sieve_beta_mul_le (d m : ℕ) : sieveBeta (d * m) ≤ sieveBeta d * sieveBeta m := by
  by_cases h : Squarefree (d * m)
  · obtain ⟨hc, hd, hm⟩ := Nat.squarefree_mul_iff.mp h
    simp only [sieveBeta, h, hd, hm, ite_true, Nat.totient_mul hc, Nat.cast_mul, div_mul_div_comm,
      le_refl]
  · rw [sieveBeta, ite_eq_right_iff.mpr (fun he ↦ (h he).elim)]
    exact mul_nonneg (sieve_beta_nonneg _) (sieve_beta_nonneg _)

/-- Every retained divisor k has the form d times a squarefree
integer at most N when z < d(N+1). This puts the quotient in the
smaller primorial without an extra coprimality restriction. -/
private theorem sieve_quotient {z d N k : ℕ} (h : z < d * (N + 1))
    (hk : k ∈ (windowPrimorial z).divisors) (hd : d ∣ k) (hz : k ≤ z) :
    k / d ∈ (windowPrimorial N).divisors ∧ k / d ≤ N := by
  have hs := (window_primorial_squarefree z).squarefree_of_dvd (Nat.mem_divisors.mp hk).1
  have ht := hs.squarefree_of_dvd (Nat.div_dvd_of_dvd hd)
  have he : k / d ≤ N := by
    apply Nat.le_of_lt_succ
    apply Nat.lt_of_not_ge
    intro hn
    have hh := Nat.mul_le_mul_left d hn
    rw [Nat.mul_div_cancel' hd] at hh
    exact (not_lt.mpr (hh.trans hz)) h
  exact
    ⟨Nat.mem_divisors.mpr
        ⟨NumberTheory.PrimeProducts.primeProductLECoprime_dvd_of_squarefree_le ht he
            (Nat.coprime_one_right _),
          (window_primorial_squarefree N).ne_zero⟩,
      he⟩

/-- For each retained divisor k split φ(k) over d and k/d.
The common factor is exactly the squarefree envelope divided by J. -/
private theorem sieve_mass_factor {z d k : ℕ} (hk : k ∈ (windowPrimorial z).divisors) (hd : d ∣ k) :
    (d : ℝ) * (1 / ((k.totient : ℝ) * windowSelberg z)) =
      sieveBeta d / windowSelberg z * (1 / ((k / d).totient : ℝ)) := by
  have hs := (window_primorial_squarefree z).squarefree_of_dvd (Nat.mem_divisors.mp hk).1
  have ht : Squarefree (d * (k / d)) := by
    rw [Nat.mul_div_cancel' hd]; exact hs
  have he := Nat.totient_mul (Nat.coprime_of_squarefree_mul ht)
  rw [Nat.mul_div_cancel' hd] at he
  rw [he, Nat.cast_mul, sieveBeta, ite_eq_left (hs.squarefree_of_dvd hd)]
  ring

/-- For z < d(N+1), the absolute Selberg weight is at most
β(d) J(N)/J(z) with β restricted to squarefree indices. Inject the
retained divisors into the smaller sum by division by d. -/
theorem window_weight_le {z d N : ℕ} (hz : 1 ≤ z) (h : z < d * (N + 1)) :
    |windowWeight z d| ≤ sieveBeta d / windowSelberg z * windowSelberg N := by
  have hj : 0 < windowSelberg z :=
    AGP.selbergTruncatedTotientSum_pos (window_primorial_squarefree z).ne_zero hz
  apply
    (AGP.selbergWeight_abs_le_divisor_mass (d := d) (window_primorial_squarefree z) hz
        (windowSelberg z) rfl).trans
  rw [← Finset.sum_filter,
    show
      windowSelberg N = ∑ n ∈ (windowPrimorial N).divisors, if n ≤ N then 1 / (n.totient : ℝ) else 0
      from rfl,
    ← Finset.sum_filter, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum_of_injOn (fun k : ℕ ↦ k / d)
  · intro i hi j hj' he
    have hi' := (Finset.mem_filter.mp hi).2.1
    have hj'' := (Finset.mem_filter.mp hj').2.1
    exact
      (Nat.mul_div_cancel' hi').symm.trans
        ((congrArg (fun n ↦ d * n) he).trans (Nat.mul_div_cancel' hj''))
  · intro x hx
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨ha, hb, hc⟩ := Finset.mem_filter.mp hk
    exact Finset.mem_filter.mpr (sieve_quotient h ha hb hc)
  · intro k hk
    obtain ⟨ha, hb, _⟩ := Finset.mem_filter.mp hk
    exact (sieve_mass_factor ha hb).le
  · intro k _ _
    exact
      mul_nonneg (div_nonneg (sieve_beta_nonneg d) hj.le)
        (div_nonneg zero_le_one (Nat.cast_nonneg _))

/-- A positive cutoff includes the term one in the Selberg sum,
which permits division when normalizing the weight bounds. -/
theorem window_selberg_pos {z : ℕ} (hz : 1 ≤ z) : 0 < windowSelberg z := by
  exact AGP.selbergTruncatedTotientSum_pos (window_primorial_squarefree z).ne_zero hz

/-- The multiplier for a block with common divisor d and dyadic
index i is β(d) times J(2^(i+1)-1)/J(z). It applies also when the
common divisor has a square factor. -/
@[expose]
noncomputable def weightScale (z d i : ℕ) : ℝ :=
  sieveBeta d / windowSelberg z * windowSelberg (2 ^ (i + 1) - 1)

/-- Every dyadic cutoff used in the numerator includes one. -/
private theorem weight_cutoff_pos (i : ℕ) : 1 ≤ 2 ^ (i + 1) - 1 := by
  have hp : 2 ≤ (2 : ℕ) ^ (i + 1) := by
    rw [pow_succ]
    exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (by norm_num only))
  exact Nat.le_sub_of_add_le hp

/-- The coefficient scale is nonnegative for all positive cutoffs
because both Selberg sums include one. -/
theorem weight_scale_nonneg {z : ℕ} (hz : 1 ≤ z) (d i : ℕ) : 0 ≤ weightScale z d i := by
  exact
    mul_nonneg (div_nonneg (sieve_beta_nonneg _) (window_selberg_pos hz).le)
      (window_selberg_pos (weight_cutoff_pos i)).le

/-- If m exceeds the lower dyadic boundary z/(2^(i+1)d), the
quotient cutoff is at most 2^(i+1)-1. Factor the remaining β(m)
to prepare the one-dimensional mean square. -/
theorem weight_dyadic_le {z d m i : ℕ} (hz : 1 ≤ z) (h : (z : ℝ) < (d : ℝ) * m * 2 ^ (i + 1)) :
    |windowWeight z (d * m)| ≤ weightScale z d i * sieveBeta m := by
  have he : z < d * m * (2 ^ (i + 1) - 1 + 1) := by
    rw [Nat.sub_add_cancel (Nat.one_le_pow _ _ (by norm_num only))]
    apply (Nat.cast_lt (α := ℝ)).mp
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using h
  apply (window_weight_le hz he).trans
  have ht :=
    mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (sieve_beta_mul_le d m) (window_selberg_pos hz).le)
      (window_selberg_pos (weight_cutoff_pos i)).le
  apply ht.trans
  unfold weightScale
  exact le_of_eq (by ring)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
