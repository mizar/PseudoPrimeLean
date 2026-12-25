/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalKernelAbel
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.TriangleReciprocal

/-! # Cancellation at the unit frequency of the optimal kernel -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- The anchor error is paid by the constant 7/4 in the two-sided
count. The elementary tangent at one suffices for T at least 100. -/
private theorem anchor_absorbed {T : ℝ} (ht : 100 ≤ T) :
    (16 + (7 / 5 : ℝ) * Real.log T + 9 / 10) / T ^ 2 ≤ (7 / 4) / T := by
  have hp : 0 < T := by linarith only [ht]
  rw [sq, ← div_div]
  apply div_le_div_of_nonneg_right _ hp.le
  exact (div_le_iff₀ hp).mpr (by linarith only [ht, Real.log_le_sub_one_of_pos hp])

/-- Subtracting the discrepancy at the split cancels the count
error in the reciprocal anchor. The remaining constant is negative. -/
theorem reciprocal_less_remainder (hRH : RiemannHypothesis) {T : ℝ} (ht : 100 ≤ T) :
    zeroReciprocalSum T - countRemainder T / T ≤
      (Real.log T - Real.log (2 * Real.pi)) ^ 2 / (2 * Real.pi) - 0.0317 := by
  obtain ⟨hc, hs⟩ := reciprocal_anchor_of_RH hRH
  have he := (zeroReciprocalConstant_anchor_error hRH ht).trans (anchor_absorbed ht)
  rw [count_remainder_eq (by linarith only [ht] : 0 ≤ T), add_div]
  linarith only [(abs_le.mp he).1, zeroReciprocalConstant_le_sharp hRH hc hs]

/-- The two continuous weights used on the two sides of the split.
The parameter c is one for the correction and zero for the full kernel. -/
@[expose]
noncomputable def kernelWeight (H c t : ℝ) : ℝ :=
  H * ((differenceKernel (H * t) - c) / (H * t))

/-- Cancel the scaling outside the kernel using positivity of H.
The unscaled denominator is the absolute height of the zero. -/
theorem kernel_weight_eq {H : ℝ} (hh : 0 < H) (c t : ℝ) :
    kernelWeight H c t = (differenceKernel (H * t) - c) / t := by
  rw [kernelWeight, ← div_div, ← mul_div_assoc, mul_div_cancel₀ _ hh.ne']

/-- At any frequency the difference of the weights is the reciprocal
height. Totalized division makes the formula valid even at height zero. -/
theorem kernel_weight_split {H : ℝ} (hh : 0 < H) (t : ℝ) :
    kernelWeight H 1 t = kernelWeight H 0 t - 1 / t := by
  rw [kernel_weight_eq hh, kernel_weight_eq hh, sub_zero, sub_div]

/-- Finite spectral sum with both signs of each ordinate and its
multiplicity. The summand is F(H |γ|)/|γ| when H is positive. -/
@[expose]
noncomputable def kernelZeroSum (H b : ℝ) : ℝ :=
  ∑ ρ ∈ zerosUpTo b, (riemannZetaZeroMultiplicity ρ : ℝ) * kernelWeight H 0 |ρ.im|

/-- Clipping the tail at T replaces exactly the zeros up to T by
the same endpoint value, also when there is a zero at T. -/
private theorem clipped_zero_sum {T b : ℝ} (ht : 0 ≤ T) (hb : T ≤ b) (f : ℝ → ℝ) :
    (∑ ρ ∈ zerosUpTo b, (riemannZetaZeroMultiplicity ρ : ℝ) * f (max T |ρ.im|)) =
      (∑ ρ ∈ zerosUpTo b, (riemannZetaZeroMultiplicity ρ : ℝ) * f |ρ.im|) + zeroCount T * f T -
        ∑ ρ ∈ zerosUpTo T, (riemannZetaZeroMultiplicity ρ : ℝ) * f |ρ.im| := by
  let g := fun ρ : ℂ ↦ (riemannZetaZeroMultiplicity ρ : ℝ) * (f (max T |ρ.im|) - f |ρ.im|)
  have h : ∑ ρ ∈ zerosUpTo T, g ρ = ∑ ρ ∈ zerosUpTo b, g ρ := by
    apply Finset.sum_subset (zerosUpTo_mono ht hb)
    intro ρ hρ hn
    obtain ⟨hz, hr, _⟩ := (mem_zerosUpTo (ht.trans hb)).mp hρ
    have he : T ≤ |ρ.im| := le_of_not_ge fun hl ↦ hn ((mem_zerosUpTo ht).mpr ⟨hz, hr, hl⟩)
    simp only [g, max_eq_right he, sub_self, mul_zero]
  have he :
    ∑ ρ ∈ zerosUpTo T, g ρ =
      ∑ ρ ∈ zerosUpTo T, (riemannZetaZeroMultiplicity ρ : ℝ) * (f T - f |ρ.im|) := by
    refine Finset.sum_congr rfl fun ρ hρ ↦ ?_
    simp only [g, max_eq_left ((mem_zerosUpTo ht).mp hρ).2.2]
  rw [he] at h
  simp only [g, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul] at h
  rw [zeroCount_eq_sum]
  linear_combination -h

/-- A lower cutoff at most one changes no ordinate under RH.
On the head the regularized sum therefore removes precisely the
unweighted reciprocal sum, without a boundary multiplicity error. -/
private theorem kernel_head_sum (hRH : RiemannHypothesis) {H a T : ℝ} (hh : 0 < H) (ha : a ≤ 1)
    (ht : 0 ≤ T) :
    (∑ ρ ∈ zerosUpTo T, (riemannZetaZeroMultiplicity ρ : ℝ) * kernelWeight H 1 (max a |ρ.im|)) =
      kernelZeroSum H T - zeroReciprocalSum T := by
  rw [kernelZeroSum, zeroReciprocalSum_eq, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun ρ hρ ↦ ?_
  obtain ⟨hz, hr, _⟩ := (mem_zerosUpTo ht).mp hρ
  have hu := zero_height_gt_two_pi hRH hz hr
  rw [max_eq_right (show a ≤ |ρ.im| by linarith only [ha, hu, Real.pi_gt_three]),
    kernel_weight_split hh, mul_sub, ← mul_div_assoc, mul_one]

/-- Boundary terms from Abel summation and clipping the tail cancel
the smooth count. Only the discrepancy divided by T remains. -/
private theorem kernel_boundary {H T : ℝ} (hh : 0 < H) (ht : 0 ≤ T) :
    countRemainder T * kernelWeight H 1 T + countSmooth T * kernelWeight H 0 T -
        zeroCount T * kernelWeight H 0 T =
      -(countRemainder T / T) := by
  rw [kernel_weight_split hh, countRemainder, max_eq_left ht, countSmooth]
  ring

/-- Smooth logarithmic integral on a compact height interval.
Its two pieces will combine with the logarithmic moments. -/
@[expose]
noncomputable def kernelSmoothIntegral (H c a b : ℝ) : ℝ :=
  ∫ t in a..b, (Real.log t - Real.log (2 * Real.pi)) / Real.pi * kernelWeight H c t

/-- Signed discrepancy integral in frequency coordinates. Its
absolute contribution after summing both pieces is bounded uniformly. -/
@[expose]
noncomputable def kernelErrorIntegral (H c a b : ℝ) : ℝ :=
  H * ∫ u in a..b, countRemainder (u / H) * deriv (fun y ↦ (differenceKernel y - c) / y) u

/-- Abel summation in the notation of the split weights, with
the discrepancy already expressed in frequency coordinates. -/
private theorem kernel_abel_weight {H a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hh : 0 < H) (c : ℝ) :
    (∑ ρ ∈ zerosUpTo b, (riemannZetaZeroMultiplicity ρ : ℝ) * kernelWeight H c (max a |ρ.im|)) =
      countRemainder b * kernelWeight H c b + countSmooth a * kernelWeight H c a +
          kernelSmoothIntegral H c a b -
        kernelErrorIntegral H c (H * a) (H * b) := by
  exact kernel_abel ha hab hh c

/-- Exact finite decomposition across T. Only the two outer endpoints
survive in addition to the discrepancy subtracted from the anchor. -/
theorem kernel_zero_split (hRH : RiemannHypothesis) {H a T b : ℝ} (hh : 0 < H)
    (ha : a ∈ Set.Ioc (0 : ℝ) 1) (hat : a ≤ T) (hb : T ≤ b) :
    kernelZeroSum H b =
      zeroReciprocalSum T - countRemainder T / T + countSmooth a * kernelWeight H 1 a +
          countRemainder b * kernelWeight H 0 b +
          kernelSmoothIntegral H 1 a T +
          kernelSmoothIntegral H 0 T b -
        (kernelErrorIntegral H 1 (H * a) (H * T) + kernelErrorIntegral H 0 (H * T) (H * b)) := by
  have ht := ha.1.trans_le hat
  have h := kernel_abel_weight ha.1 hat hh 1
  have k := kernel_abel_weight ht hb hh 0
  rw [kernel_head_sum hRH hh ha.2 ht.le] at h
  rw [clipped_zero_sum ht.le hb (kernelWeight H 0)] at k
  unfold kernelZeroSum at h ⊢
  linear_combination h + k + kernel_boundary hh ht.le

/-- With unit split frequency, the two discrepancy integrals and
the anchor are bounded by explicit constants, uniformly in a and b. -/
theorem kernel_zero_finite_le (hRH : RiemannHypothesis) {H a T b : ℝ} (hh : H ∈ Set.Ioc (0 : ℝ) 1)
    (ha : a ∈ Set.Ioc (0 : ℝ) 1) (ht : 100 ≤ T) (hs : H * T = 1) (hb : T ≤ b) :
    kernelZeroSum H b ≤
      (Real.log T - Real.log (2 * Real.pi)) ^ 2 / (2 * Real.pi) - 0.0317 +
        countSmooth a * kernelWeight H 1 a +
        countRemainder b * kernelWeight H 0 b +
        kernelSmoothIntegral H 1 a T +
        kernelSmoothIntegral H 0 T b +
        kernelCountCost H := by
  have hat : a ≤ T := by linarith only [ha.2, ht]
  have hu : H * a ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(mul_pos hh.1 ha.1).le, (mul_le_mul_of_nonneg_left hat hh.1.le).trans_eq hs⟩
  have hv := hs.ge.trans (mul_le_mul_of_nonneg_left hb hh.1.le)
  have he := (abs_le.mp (kernel_abel_cost hRH hh hu hv)).1
  rw [kernel_zero_split hRH hh.1 ha hat hb, hs]
  unfold kernelErrorIntegral
  simp only [sub_zero]
  linarith only [he, reciprocal_less_remainder hRH ht]

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
