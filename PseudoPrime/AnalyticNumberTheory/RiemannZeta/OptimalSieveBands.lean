/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSieveFourier

/-! # Finite dyadic bands for the smoothed sieve -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Pair the two signs for each positive frequency before grouping
into bands. At zero both contributions are identically zero. -/
@[expose]
noncomputable def sievePair (z : ℕ) (a b B : ℝ) (n : ℕ) : ℂ :=
  sieveMode z a b B n + sieveMode z a b B (-n : ℤ)

/-- The band at index i contains all positive frequencies in
(2^i/2, 2^i], including the singleton at i = 0. -/
@[expose]
noncomputable def sieveBand (z : ℕ) (a b B : ℝ) (i : ℕ) : ℂ :=
  ∑ n ∈ Finset.Ioc (2 ^ i / 2) (2 ^ i), sievePair z a b B n

/-- Summing adjacent bands covers exactly the positive frequencies
through the last power of two. -/
private theorem sieve_band_union (z : ℕ) (a b B : ℝ) (N : ℕ) :
    (∑ i ∈ Finset.range (N + 1), sieveBand z a b B i) =
      ∑ n ∈ Finset.Ioc 0 (2 ^ N), sievePair z a b B n := by
  induction N with
  | zero =>
    rw [Finset.sum_range_one]; rfl
  | succ N
    ih =>
    rw [Finset.sum_range_succ, ih, sieveBand, pow_succ, Nat.mul_div_cancel _ two_pos]
    exact Finset.sum_Ioc_consecutive _ (Nat.zero_le _) (Nat.le_mul_of_pos_right _ two_pos)

/-- Dyadic partial sums converge to the real smoothed error. Passing
to the subsequence 2^N+1 of ordinary partial sums uses no bounds
on the oscillatory coefficients. -/
theorem sieve_band_limit (z : ℕ) (a b : ℝ) {B : ℝ} (hb : 0 < B) :
    Filter.Tendsto (fun N : ℕ ↦ ∑ i ∈ Finset.range (N + 1), sieveBand z a b B i) Filter.atTop
      (nhds (smoothSieveError z a b B : ℂ)) := by
  have ht : Filter.Tendsto (fun N : ℕ ↦ 2 ^ N + 1) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun N ↦ Nat.le_succ (2 ^ N))
      (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  have hs : HasSum (sievePair z a b B) (smoothSieveError z a b B : ℂ) := sieve_pair_sum z a b hb
  apply (hs.tendsto_sum_nat.comp ht).congr'
  refine Filter.Eventually.of_forall fun N ↦ ?_
  have he : Finset.range (2 ^ N + 1) = insert 0 (Finset.Ioc 0 (2 ^ N)) := by
    ext n
    rw [Finset.mem_range, Nat.lt_succ_iff, Finset.mem_insert, Finset.mem_Ioc]
    exact
      ⟨fun hn ↦ (Nat.eq_zero_or_pos n).imp_right fun h ↦ ⟨h, hn⟩, fun h ↦
        h.elim (fun hz ↦ hz.symm ▸ Nat.zero_le _) And.right⟩
  have hz : sievePair z a b B 0 = 0 := by
    simp only [sievePair, sieveMode, Nat.cast_zero, neg_zero, remainder_mode_zero, mul_zero,
      Finset.sum_const_zero, add_zero]
  dsimp only [Function.comp_apply]
  rw [he, Finset.sum_insert (by exact fun h ↦ (Nat.lt_irrefl 0) (Finset.mem_Ioc.mp h).1), hz,
    zero_add, sieve_band_union]

/-- The high-frequency task is a uniform finite bound, with the
sum over divisors still inside each band. The cutoff and smoothing
width are fixed by the same central height for all intervals. -/
@[expose]
def HighBandBound (x : ℝ) : Prop :=
  let L := Real.log x
  let z := highCutoff L
  ∀ a b,
    HighInterval x a b →
      ∀ N : ℕ,
        ‖∑ i ∈ Finset.range (N + 1), sieveBand z a b (0.003 * Real.sqrt x) i‖ ≤
          highOscillation L (Real.sqrt x) (windowSelberg z)

/-- The finite bound passes to the signed real error by continuity
of the norm. This removes the infinite series from the sieve input. -/
theorem high_error_of_bands {x : ℝ} (hx : 0 < x) (h : HighBandBound x) : HighErrorBound x := by
  intro a b hi
  have hb : 0 < 0.003 * Real.sqrt x := mul_pos (by norm_num only) (Real.sqrt_pos_of_pos hx)
  have ht := (sieve_band_limit (highCutoff (Real.log x)) a b hb).norm
  rw [Complex.norm_real, Real.norm_eq_abs] at ht
  exact (le_abs_self _).trans (le_of_tendsto ht (Filter.Eventually.of_forall (h a b hi)))

/-- For every high center a finite dyadic band bound suffices for
the full two-sided window estimate, including the prime-power cost. -/
theorem high_backward_of_bands {x : ℝ} (hx : 0 < x) (hl : 280 ≤ Real.log x) (h : HighBandBound x) :
    BackwardSieve x (Real.log x / (2 * Real.pi * 0.38)) (2 / 7 + -9.5 / Real.log x) 0.4 := by
  exact high_backward_of_error hx hl (high_error_of_bands hx h)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
