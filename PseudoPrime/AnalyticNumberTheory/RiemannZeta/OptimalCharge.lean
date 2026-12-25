/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalDensityAverage

/-! # Integrability and order for the translated histogram -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- At fixed u the displacement is affine in the second variable with
slope 1/48. This expression provides the endpoints for integration. -/
theorem bin_shift_affine (s : ℕ) (u v : ℝ) : binShift s u v = v / 48 + (u - binOffset s) / 48 := by
  rw [binShift]
  ring

/-- An integrand that is integrable on compact intervals remains so on
each inner slice, by translation and positive rescaling. -/
theorem bin_inner_integrable {f : ℝ → ℝ} (hf : ∀ a b, IntervalIntegrable f MeasureTheory.volume a b)
    (s : ℕ) (u : ℝ) : IntervalIntegrable (fun v ↦ f (binShift s u v)) MeasureTheory.volume 0 1 := by
  let d := (u - binOffset s) / 48
  have h := (hf d (d + 1 / 48)).comp_add_left d
  rw [sub_self, add_sub_cancel_left] at h
  have hm := h.comp_mul_left (c := 1 / 48)
  rw [zero_div, div_self (by norm_num only : (1 : ℝ) / 48 ≠ 0)] at hm
  have he (v : ℝ) : binShift s u v = d + 1 / 48 * v := by
    rw [bin_shift_affine]
    dsimp only [d]
    ring
  simp only [he]
  exact hm

/-- The inner integral is a scaled difference of primitive values,
hence continuous in u even for a discontinuous integrand. -/
theorem bin_inner_continuous {f : ℝ → ℝ} (hf : ∀ a b, IntervalIntegrable f MeasureTheory.volume a b)
    (s : ℕ) : Continuous (fun u ↦ ∫ v in (0 : ℝ)..1, f (binShift s u v)) := by
  have hc := intervalIntegral.continuous_primitive hf 0
  have hd : Continuous (fun u ↦ (u - binOffset s) / 48) :=
    (continuous_id'.sub continuous_const).div_const _
  let d := fun u ↦ (u - binOffset s) / 48
  let F := fun x ↦ ∫ t in (0 : ℝ)..x, f t
  have he (u : ℝ) :
    (∫ v in (0 : ℝ)..1, f (binShift s u v)) = 48 * (F (1 / 48 + d u) - F (d u)) := by
    simp only [bin_shift_affine,
      intervalIntegral.integral_comp_div_add f (by norm_num only : (48 : ℝ) ≠ 0), zero_div,
      zero_add, smul_eq_mul]
    rw [← intervalIntegral.integral_interval_sub_left (hf 0 _) (hf 0 _)]
  simp only [he]
  exact continuous_const.mul ((hc.comp (continuous_const.add hd)).sub (hc.comp hd))

/-- Integration is linear on the translated histogram for functions
integrable on all compact intervals. Use continuity after the inner step. -/
theorem density_average_add {f g : ℝ → ℝ}
    (hf : ∀ a b, IntervalIntegrable f MeasureTheory.volume a b)
    (hg : ∀ a b, IntervalIntegrable g MeasureTheory.volume a b) :
    densityAverage (fun r ↦ f r + g r) = densityAverage f + densityAverage g := by
  have h (s : ℕ) : cellAverage (fun r ↦ f r + g r) s = cellAverage f s + cellAverage g s := by
    simp only [cellAverage,
      intervalIntegral.integral_add (bin_inner_integrable hf s _) (bin_inner_integrable hg s _)]
    exact
      intervalIntegral.integral_add ((bin_inner_continuous hf s).intervalIntegrable _ _)
        ((bin_inner_continuous hg s).intervalIntegrable _ _)
  simp only [densityAverage, h, bin_mean_add]

/-- Constants pass through both integrations and both finite sums. -/
theorem density_average_mul (f : ℝ → ℝ) (c : ℝ) :
    densityAverage (fun r ↦ c * f r) = c * densityAverage f := by
  simp only [densityAverage, cellAverage, intervalIntegral.integral_const_mul, binMean,
    mul_left_comm _ c, ← Finset.mul_sum, mul_div_assoc]

/-- The translated sum of two draws belongs to the specified closed
interval. Bound both bin indices by 47 and both local coordinates by one. -/
theorem bin_shift_mem {i j : ℕ} (hi : i < 48) (hj : j < 48) {u v : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (hv : v ∈ Set.Icc (0 : ℝ) 1) : binShift (i + j) u v ∈ Set.Icc (-0.624783 : ℝ) 1.375217 := by
  have hi' : (i : ℝ) ≤ 47 := by exact_mod_cast Nat.le_of_lt_succ hi
  have hj' : (j : ℝ) ≤ 47 := by exact_mod_cast Nat.le_of_lt_succ hj
  rw [binShift, binOffset, Nat.cast_add]
  constructor
  · linarith only [Nat.cast_nonneg (α := ℝ) i, Nat.cast_nonneg (α := ℝ) j, hu.1, hv.1]
  · linarith only [hi', hj', hu.2, hv.2]

/-- A pointwise comparison is needed only on the support of the
translated histogram. Apply it twice under the integral, then use the
nonnegativity of the products of the bin masses. -/
theorem density_average_mono {f g : ℝ → ℝ}
    (hf : ∀ a b, IntervalIntegrable f MeasureTheory.volume a b)
    (hg : ∀ a b, IntervalIntegrable g MeasureTheory.volume a b)
    (h : ∀ r ∈ Set.Icc (-0.624783 : ℝ) 1.375217, f r ≤ g r) :
    densityAverage f ≤ densityAverage g := by
  unfold densityAverage binMean
  apply div_le_div_of_nonneg_right _ (by norm_num only)
  refine
    Finset.sum_le_sum fun i hi ↦
      Finset.sum_le_sum fun j hj ↦
        mul_le_mul_of_nonneg_left ?_ (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  apply
    intervalIntegral.integral_mono_on zero_le_one
      ((bin_inner_continuous hf (i + j)).intervalIntegrable _ _)
      ((bin_inner_continuous hg (i + j)).intervalIntegrable _ _)
  intro u hu
  apply
    intervalIntegral.integral_mono_on zero_le_one (bin_inner_integrable hf _ u)
      (bin_inner_integrable hg _ u)
  exact fun _ hv ↦ h _ (bin_shift_mem (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) hu hv)

/-- The signed linear displacement W r is present on both sides.
Only negative r pays the sieve slope W/η and the fixed charge E.
Here W will be L/(2πK) in the normalized explicit formula. -/
@[expose]
noncomputable def sieveCharge (W η E r : ℝ) : ℝ :=
  W * r + W / η * max (-r) 0 + E * negSide r

/-- The strict negative indicator is antitone and therefore integrable
on every finite interval, including those containing zero. -/
private theorem side_integrable (a b : ℝ) :
    IntervalIntegrable negSide MeasureTheory.volume a b := by
  have h : Antitone negSide := by
    intro x y hxy
    rcases lt_or_ge y 0 with hy | hy
    · rw [negSide, negSide, ite_eq_left hy, ite_eq_left (hxy.trans_lt hy)]
    · rw [negSide, negSide, ite_eq_right (not_lt.mpr hy)]
      split
      · exact zero_le_one
      · exact le_rfl
  exact h.intervalIntegrable

/-- The continuous part of the charge is piecewise linear with its
two sides meeting at zero. -/
private theorem charge_continuous (W η : ℝ) : Continuous (fun r : ℝ ↦ W * r + W / η * max (-r) 0) :=
  (continuous_const.mul continuous_id').add
    (continuous_const.mul (continuous_id'.neg.max continuous_const))

/-- The charge is integrable even when E introduces a jump at zero. -/
theorem charge_integrable (W η E a b : ℝ) :
    IntervalIntegrable (sieveCharge W η E) MeasureTheory.volume a b := by
  exact ((charge_continuous W η).intervalIntegrable a b).add ((side_integrable a b).const_mul E)

/-- Integrate the linear term with its sign. The negative part and
the indicator then supply precisely the two one-sided corrections. -/
theorem density_average_charge (W η E : ℝ) :
    densityAverage (sieveCharge W η E) =
      W * densityMean + W / η * densityNeg + E * densityProb := by
  unfold sieveCharge
  rw [density_average_add (fun a b ↦ (charge_continuous W η).intervalIntegrable a b)
      (fun a b ↦ (side_integrable a b).const_mul E)]
  have hn : Continuous (fun r : ℝ ↦ max (-r) 0) := continuous_id'.neg.max continuous_const
  rw [density_average_add (fun a b ↦ (continuous_id'.intervalIntegrable a b).const_mul W)
      (fun a b ↦ (hn.intervalIntegrable a b).const_mul (W / η))]
  rw [density_average_mul (fun r ↦ r) W]
  simp only [density_average_mul, density_average_area, density_average_neg, density_average_id]

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
