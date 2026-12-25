/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSelbergDenominator

/-! # Selberg sieving on real half-open intervals -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Multiplication by a positive integer d identifies the scaled
half-open interval with the multiples of d in the original interval. -/
private theorem window_multiple_mem {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {d : ℕ} (hd : 0 < d)
    (k : ℕ) : k ∈ Finset.Ioc ⌊a / d⌋₊ ⌊b / d⌋₊ ↔ d * k ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊ := by
  have hp : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  rw [Finset.mem_Ioc, Finset.mem_Ioc, Nat.floor_lt (div_nonneg ha hp.le),
    Nat.le_floor_iff (div_nonneg hb hp.le), Nat.floor_lt ha, Nat.le_floor_iff hb, div_lt_iff₀ hp,
    le_div_iff₀ hp, Nat.cast_mul, mul_comm (d : ℝ)]

/-- Count multiples with real endpoints by subtracting the two floors.
The lower endpoint is excluded even when it is a multiple of d. -/
theorem window_multiple_count {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) {d : ℕ} (hd : 0 < d) :
    (∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, if d ∣ n then (1 : ℝ) else 0) = (⌊b / d⌋₊ : ℝ) - ⌊a / d⌋₊ := by
  have he :
    (Finset.Ioc ⌊a / d⌋₊ ⌊b / d⌋₊).card = ((Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter (fun n ↦ d ∣ n)).card := by
    have hm := window_multiple_mem ha (ha.trans hab) hd
    refine
      Finset.card_bij (fun k _ ↦ d * k)
        (fun k hk ↦ Finset.mem_filter.mpr ⟨(hm k).mp hk, dvd_mul_right d k⟩)
        (fun _ _ _ _ h ↦ Nat.mul_left_cancel hd h) ?_
    intro n hn
    obtain ⟨h, k, rfl⟩ := Finset.mem_filter.mp hn
    exact ⟨k, (hm k).mpr h, rfl⟩
  rw [Finset.sum_boole, ← he, Nat.card_Ioc,
    Nat.cast_sub (Nat.floor_mono (div_le_div_of_nonneg_right hab (Nat.cast_nonneg d)))]

/-- Replace the support and total mass of the progression sieve by
the half-open interval and its real length. The local density stays 1/d. -/
private noncomputable def intervalSieve (a b : ℝ) (z : ℕ) : BoundingSieve :=
  { AGP.progressionBoundingSieve 0 1 0 (windowPrimorial z)
      (window_primorial_squarefree
        z) with
    support := Finset.Ioc ⌊a⌋₊ ⌊b⌋₊
    totalMass := b - a }

/-- Subtracting the fractional parts of the endpoints gives absolute
remainder at most one, with no extra charge for rounding the length. -/
private theorem interval_rem {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (z : ℕ) {d : ℕ} (hd : 0 < d) :
    |(intervalSieve a b z).rem d| ≤ 1 := by
  have hp : 0 ≤ (d : ℝ) := Nat.cast_nonneg d
  rw [BoundingSieve.rem, BoundingSieve.multSum]
  change
    |(∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, if d ∣ n then (1 : ℝ) else 0) -
          (AGP.progressionBoundingSieve 0 1 0 _ (window_primorial_squarefree z)).nu d * (b - a)| ≤
      1
  rw [window_multiple_count ha hab hd, AGP.progressionBoundingSieve_nu_eq_inv _ hd, one_div,
    inv_mul_eq_div, sub_div]
  apply abs_le.mpr
  constructor
  · linarith only [Nat.floor_le (div_nonneg ha hp), Nat.lt_floor_add_one (b / d)]
  · linarith only [Nat.floor_le (div_nonneg (ha.trans hab) hp), Nat.lt_floor_add_one (a / d)]

/-- For arbitrary real sieve weights, the half-open interval error
is bounded by the square of the absolute mass via the lcm expansion. -/
private theorem interval_err_sum {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (z : ℕ) (w : ℕ → ℝ) :
    (intervalSieve a b z).errSum (BoundingSieve.lambdaSquared w) ≤
      (∑ d ∈ (windowPrimorial z).divisors, |w d|) ^ 2 := by
  apply le_trans _ (AGP.lambdaSquared_divisor_abs_sum_le_square (windowPrimorial z) w)
  unfold BoundingSieve.errSum
  refine Finset.sum_le_sum fun d hd ↦ ?_
  exact
    mul_le_of_le_one_right (abs_nonneg _)
      (interval_rem ha hab z
        (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1
          (Nat.pos_of_ne_zero (window_primorial_squarefree z).ne_zero)))

/-- The optimal Selberg weights for the window use the same truncated
normalizer as the diagonal main term. -/
@[expose]
noncomputable def windowWeight (z : ℕ) : ℕ → ℝ :=
  AGP.selbergTruncatedOptimalWeight (windowPrimorial z) z (windowSelberg z)

/-- The absolute weight sum measures the cost of the elementary
remainder bound for the medium window. -/
@[expose]
noncomputable def windowMass (z : ℕ) : ℝ :=
  ∑ d ∈ (windowPrimorial z).divisors, |windowWeight z d|

/-- For any nonnegative ordered real endpoints the count of survivors
is bounded by length divided by the normalizer plus the squared weight
mass. The progression main term depends only on the local density. -/
theorem window_sifted_count {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) {z : ℕ} (hz : 1 ≤ z) :
    (∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, if (windowPrimorial z).Coprime n then (1 : ℝ) else 0) ≤
      (b - a) / windowSelberg z + windowMass z ^ 2 := by
  have hw : windowWeight z 1 = 1 :=
    AGP.selbergDiagonal_inverseWeight_normalized (window_primorial_squarefree z) hz _ rfl
  have hm :
    (intervalSieve a b z).mainSum (BoundingSieve.lambdaSquared (windowWeight z)) =
      1 / windowSelberg z :=
    AGP.sieve_truncatedOptimal_mainSum_eq (Y := 0) (Q := 1) (a := 0) (window_primorial_squarefree z)
      hz _ rfl
  have h :=
    BoundingSieve.siftedSum_le_mainSum_errSum_of_upperMoebius (s := intervalSieve a b z) _
      (BoundingSieve.upperMoebius_lambdaSquared _ hw)
  rw [hm, mul_one_div] at h
  exact h.trans (add_le_add le_rfl (interval_err_sum ha hab z (windowWeight z)))

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
