/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Increments of functions with monotone derivative summands -/

@[expose] public section

namespace PseudoPrime.Analysis

variable {ι : Type*} {F D : ℝ → ℝ} {f d : ι → ℝ → ℝ}

/-- The error of a finite subsum of nonnegative functions is
nonnegative and increases if each summand increases. Compare the
sum of the differences with its finite subsum. -/
private theorem derivative_tail_bounds (hs : ∀ x, HasSum (fun i => d i x) (D x))
    (h0 : ∀ i x, 0 ≤ d i x) (hm : ∀ i, Monotone (d i)) (s : Finset ι) {x b : ℝ} (hxb : x ≤ b) :
    0 ≤ D x - ∑ i ∈ s, d i x ∧ D x - ∑ i ∈ s, d i x ≤ D b - ∑ i ∈ s, d i b := by
  have hp := (hs x).summable.sum_le_tsum s (fun i _ => h0 i x)
  have hd := (hs b).sub (hs x)
  have hl := hd.summable.sum_le_tsum s (fun i _ => sub_nonneg.mpr (hm i hxb))
  rw [(hs x).tsum_eq] at hp
  rw [hd.tsum_eq, Finset.sum_sub_distrib] at hl
  exact ⟨sub_nonneg.mpr hp, by linarith only [hl]⟩

/-- For a differentiable F, if 0 ≤ F' ≤ C on [a,b] then the
increment lies between zero and C(b-a). Apply the mean value
theorem once in preparation for controlling tails. -/
theorem increment_bounds {a b C : ℝ} (hab : a ≤ b) (hF : ∀ x, HasDerivAt F (D x) x)
    (hD : ∀ x ∈ Set.Icc a b, 0 ≤ D x ∧ D x ≤ C) : 0 ≤ F b - F a ∧ F b - F a ≤ C * (b - a) := by
  rcases hab.eq_or_lt with rfl | hab
  · rw [sub_self, sub_self, mul_zero]
    exact ⟨le_rfl, le_rfl⟩
  obtain ⟨c, hc, he⟩ :=
    exists_hasDerivAt_eq_slope F D hab (fun x _ => (hF x).continuousAt.continuousWithinAt)
      (fun x _ => hF x)
  rw [← (eq_div_iff (sub_pos.mpr hab).ne').mp he]
  exact
    ⟨mul_nonneg (hD c (Set.Ioo_subset_Icc_self hc)).1 (sub_nonneg.mpr hab.le),
      mul_le_mul_of_nonneg_right (hD c (Set.Ioo_subset_Icc_self hc)).2 (sub_nonneg.mpr hab.le)⟩

/-- Suppose that F' is a pointwise sum of nondecreasing nonnegative
derivatives dᵢ = fᵢ'. On [a,b] the difference between the increment
of F and any finite sum of the increments is bounded by b - a times
the omitted derivative at b. No uniform limit hypothesis is needed. -/
theorem finite_increment_error (hF : ∀ x, HasDerivAt F (D x) x)
    (hf : ∀ i x, HasDerivAt (f i) (d i x) x) (hs : ∀ x, HasSum (fun i => d i x) (D x))
    (h0 : ∀ i x, 0 ≤ d i x) (hm : ∀ i, Monotone (d i)) (s : Finset ι) {a b : ℝ} (hab : a ≤ b) :
    0 ≤ F b - F a - ∑ i ∈ s, (f i b - f i a) ∧
      F b - F a - ∑ i ∈ s, (f i b - f i a) ≤ (D b - ∑ i ∈ s, d i b) * (b - a) := by
  have he :=
    increment_bounds (F := fun x => F x - ∑ i ∈ s, f i x) (D := fun x => D x - ∑ i ∈ s, d i x) hab
      (fun x => (hF x).sub (HasDerivAt.fun_sum fun i _ => hf i x))
      (fun _ hx => derivative_tail_bounds hs h0 hm s hx.2)
  rw [Finset.sum_sub_distrib, sub_sub_sub_comm (F b) (F a)]
  exact he

/-- For a pointwise sum of nondecreasing nonnegative derivatives,
the increments of the primitives sum to the increment of F on
every ordered interval. Only convergence at b is used in the
squeeze of the finite increment errors. -/
theorem hasSum_increment (hF : ∀ x, HasDerivAt F (D x) x) (hf : ∀ i x, HasDerivAt (f i) (d i x) x)
    (hs : ∀ x, HasSum (fun i => d i x) (D x)) (h0 : ∀ i x, 0 ≤ d i x) (hm : ∀ i, Monotone (d i))
    {a b : ℝ} (hab : a ≤ b) : HasSum (fun i => f i b - f i a) (F b - F a) := by
  have ht := (Filter.Tendsto.sub (tendsto_const_nhds (x := D b)) (hs b)).mul_const (b - a)
  rw [sub_self, zero_mul] at ht
  have hl := (tendsto_const_nhds (x := F b - F a)).sub ht
  rw [sub_zero] at hl
  have he (s : Finset ι) := finite_increment_error hF hf hs h0 hm s hab
  exact
    tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds
      (fun s => sub_le_comm.mp (he s).2) (fun s => sub_nonneg.mp (he s).1)

end PseudoPrime.Analysis
