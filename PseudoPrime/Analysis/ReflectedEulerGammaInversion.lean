/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.Analysis.GammaNegativeInversion

/-! # Reflected kernel after negative-strip Gamma inversion -/

@[expose] public section

namespace PseudoPrime.Analysis

/-- For nonnegative u, the subtracted exponential has absolute value at most u.
The tangent at zero and exp(-u) at most one give both signs. This supplies the
extra inverse-scale factor after negative-strip Gamma inversion. -/
theorem abs_exp_neg_sub_one_le {u : ℝ} (hu : 0 ≤ u) : |Real.exp (-u) - 1| ≤ u := by
  have hl := Real.add_one_le_exp (-u)
  have hh := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu)
  rw [abs_of_nonpos (sub_nonpos.mpr hh)]
  linarith only [hl]

/-- For a Gamma line strictly between minus one and zero and positive u, the actual
inverse Mellin transform has norm at most u. Apply the exact subtracted Gamma
inversion before taking norms. This retains the origin-residue cancellation. -/
theorem norm_mellinInv_Gamma_negative_le {c u : ℝ} (hlo : -1 < c) (hhi : c < 0) (hu : 0 < u) :
    ‖mellinInv c Complex.Gamma u‖ ≤ u := by
  rw [mellinInv_Gamma_negative hlo hhi hu, Complex.norm_real, Real.norm_eq_abs]
  exact abs_exp_neg_sub_one_le hu.le

/-- The real Euler kernel after Gamma inversion at reciprocal base nx.
The division by n sqrt x incorporates the reflected Dirichlet coefficient and half shift.
At n=0 the kernel is zero. It is dominated by 1/(x sqrt x n^2) at positive scale. -/
noncomputable def reflectedEulerKernel (x : ℝ) (n : ℕ) : ℝ :=
  (Real.exp (-((n : ℝ) * x)⁻¹) - 1) / ((n : ℝ) * Real.sqrt x)

/-- For positive x and any natural n, the reflected kernel is bounded by
1/(x sqrt x n^2). Treat n=0 separately, then use the exponential tangent.
This turns the reflected Euler series into a convergent square-power majorant. -/
theorem abs_reflectedEulerKernel_le {x : ℝ} (hx : 0 < x) (n : ℕ) :
    |reflectedEulerKernel x n| ≤ (1 / (x * Real.sqrt x)) / (n : ℝ) ^ 2 := by
  by_cases hn : n = 0
  · subst n
    simp only [reflectedEulerKernel, Nat.cast_zero, zero_mul, div_zero, abs_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, le_refl]
  · have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hs := Real.sqrt_pos.mpr hx
    have hu := abs_exp_neg_sub_one_le (inv_nonneg.mpr (mul_nonneg hn0.le hx.le))
    have hd : 0 < (n : ℝ) * Real.sqrt x := mul_pos hn0 hs
    rw [reflectedEulerKernel, abs_div, abs_of_pos hd]
    have he :
      ((n : ℝ) * x)⁻¹ / ((n : ℝ) * Real.sqrt x) = (1 / (x * Real.sqrt x)) / (n : ℝ) ^ 2 := by
      rw [← one_div, div_div, div_div]
      ring
    exact (div_le_div_of_nonneg_right hu hd.le).trans_eq he

/-- For positive x and natural n and a negative Gamma line between minus one and zero,
the reflected kernel equals its actual inverse Mellin expression with factor 1/(n sqrt x).
Apply exact negative-strip inversion. This connects the real kernel to Mellin consumers. -/
theorem reflectedEulerKernel_eq_mellinInv {c x : ℝ} (hlo : -1 < c) (hhi : c < 0) (hx : 0 < x)
    {n : ℕ} (hn : 0 < n) :
    (reflectedEulerKernel x n : ℂ) =
      ((1 / ((n : ℝ) * Real.sqrt x) : ℝ) : ℂ) * mellinInv c Complex.Gamma (((n : ℝ) * x)⁻¹) := by
  rw [mellinInv_Gamma_negative hlo hhi (inv_pos.mpr (mul_pos (Nat.cast_pos.mpr hn) hx))]
  rw [← Complex.ofReal_mul]
  congr 1
  dsimp only [reflectedEulerKernel]
  ring

end PseudoPrime.Analysis
