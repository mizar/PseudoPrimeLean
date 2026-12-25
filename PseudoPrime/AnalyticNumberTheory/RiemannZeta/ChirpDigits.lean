/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChirpSource
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChirpInteger
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChirpError
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChirpBins

/-! # Deriving the digit capacities from coefficient accuracy -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- If the decoded pair has norm at most B, both signed digits fit
the shift B times the common scale. -/
theorem chirp_digit_bounds {a b B : ℤ} (h : ‖chirpValue a b‖ ≤ B) :
    |a| ≤ B * 2 ^ 80 ∧ |b| ≤ B * 2 ^ 80 := by
  have hr := (Complex.abs_re_le_norm _).trans h
  have hi := (Complex.abs_im_le_norm _).trans h
  have hp : (0 : ℝ) < 2 ^ 80 := by norm_num only
  rw [chirpValue, ← Complex.ofReal_ofNat 2, ← Complex.ofReal_pow, Complex.div_ofReal_re,
    Complex.add_re, Complex.intCast_re, Complex.mul_I_re, Complex.intCast_im, neg_zero, add_zero,
    abs_div, abs_of_pos hp, div_le_iff₀ hp] at hr
  rw [chirpValue, ← Complex.ofReal_ofNat 2, ← Complex.ofReal_pow, Complex.div_ofReal_im,
    Complex.add_im, Complex.intCast_im, Complex.mul_I_im, Complex.intCast_re, zero_add, abs_div,
    abs_of_pos hp, div_le_iff₀ hp] at hi
  exact ⟨by exact_mod_cast hr, by exact_mod_cast hi⟩

/-- Approximating a unit inverse chirp to one unit guarantees that
its two component integers fit the kernel offset. -/
theorem chirp_kernel_bounds {c d : ℤ} {i : Fin 4096}
    (hr : ‖chirpValue c d - (meshChirp i.val)⁻¹‖ ≤ 1 / 2 ^ 80) :
    |c| ≤ 2 * 2 ^ 80 ∧ |d| ≤ 2 * 2 ^ 80 := by
  apply chirp_digit_bounds
  have h := norm_le_norm_sub_add (chirpValue c d) (meshChirp i.val)⁻¹
  rw [norm_inv, norm_meshChirp, inv_one] at h
  rw [Int.cast_ofNat]
  linarith only [hr, h]

/-- A frequency coefficient has norm at most seventeen by the total
mass and the total error bounds. No scan of the packed digits is needed. -/
theorem chirp_bin_bound {m : ℕ} (hm : m ≤ 5500) (f : Fin m → Fin 4096) (p x : Fin m → ℂ)
    (hx : ∑ i, ‖x i‖ ≤ 16) (he : ∀ i, ‖p i - x i * meshChirp (f i).val‖ ≤ 5000000 / 2 ^ 80)
    (k : Fin 4096) : ‖chirpBins f p k‖ ≤ 17 := by
  have h₁ :=
    (Finset.single_le_sum (fun i _ ↦ norm_nonneg (chirpBins f x i)) (Finset.mem_univ k)).trans
      ((chirp_bins_norm f x).trans hx)
  have h₂ :=
    (Finset.single_le_sum
          (fun i _ ↦ norm_nonneg (chirpBins f p i - chirpBins f x i * meshChirp i.val))
          (Finset.mem_univ k)).trans
      (chirp_bins_error hm f p x he)
  have h := norm_le_norm_sub_add (chirpBins f p k) (chirpBins f x k * meshChirp k.val)
  rw [norm_mul, norm_meshChirp, mul_one] at h
  linarith only [h₁, h₂, h]

/-- Add signed coordinates at the same frequency, prior to shifting
the packed coefficients. This specification is independent of storage. -/
def chirpIntBins {m : ℕ} (f : Fin m → Fin 4096) (x : Fin m → ℤ) (j : Fin 4096) : ℤ :=
  ∑ i, if f i = j then x i else 0

/-- Grouping integers before conversion preserves every complex coefficient
because both components use a single common denominator. -/
theorem chirp_int_bins_eq {m : ℕ} (f : Fin m → Fin 4096) (x y : Fin m → ℤ) (j : Fin 4096) :
    chirpValue (chirpIntBins f x j) (chirpIntBins f y j) =
      chirpBins f (fun i ↦ chirpValue (x i) (y i)) j := by
  unfold chirpIntBins chirpValue chirpBins
  rw [Int.cast_sum, Int.cast_sum, Finset.sum_mul, ← Finset.sum_add_distrib, div_eq_mul_inv,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : f i = j
  · simp only [h, ite_true, div_eq_mul_inv]
  · simp only [ite_eq_right h, Int.cast_zero, zero_mul, add_zero]

/-- Construct all input conditions directly from per-column integer accuracy,
the common kernel and the analytic bounds. Both packed capacities follow
from these same estimates, including when multiple columns share a bin. -/
theorem chirp_inputs_of_columns {m : ℕ} {f : Fin m → Fin 4096} {w z : Fin m → ℂ}
    {x y : ℕ → Fin m → ℤ} {c d : Fin 4096 → ℤ} (hm : m ≤ 5500) (hw : ∑ i, ‖w i‖ ≤ 7.428)
    (hz : ∀ i, ‖z i‖ ≤ 1.571)
    (hr : ∀ i, ‖chirpValue (c i) (d i) - (meshChirp i.val)⁻¹‖ ≤ 1 / 2 ^ 80)
    (he :
      ∀ j < 11,
        ∀ i,
          ‖chirpValue (x j i) (y j i) - w i * (z i ^ j / j.factorial) * meshChirp (f i).val‖ ≤
            5000000 / 2 ^ 80) :
    ChirpInputs f w z (fun j ↦ chirpIntBins f (x j)) (fun j ↦ chirpIntBins f (y j)) c d := by
  have hb (j : ℕ) (hj : j < 11) (i : Fin 4096) :
    |chirpIntBins f (x j) i| ≤ 17 * 2 ^ 80 ∧ |chirpIntBins f (y j) i| ≤ 17 * 2 ^ 80 := by
    apply chirp_digit_bounds
    rw [chirp_int_bins_eq, Int.cast_ofNat]
    exact chirp_bin_bound hm f _ _ (chirp_degree_mass w z j hw hz) (he j hj) i
  refine
    ⟨hm, hw, hz, fun j hj i ↦ (hb j hj i).1, fun j hj i ↦ (hb j hj i).2, fun i ↦
      (chirp_kernel_bounds (hr i)).1, fun i ↦ (chirp_kernel_bounds (hr i)).2, hr, ?_⟩
  exact fun j hj ↦ ⟨_, he j hj, chirp_int_bins_eq f (x j) (y j)⟩

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
