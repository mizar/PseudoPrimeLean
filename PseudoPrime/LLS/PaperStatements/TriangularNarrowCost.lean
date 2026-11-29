/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.LLS.PaperStatements.TriangularNarrowBudget

/-! # Principal costs for the width-eight kernel -/

@[expose] public section

namespace PseudoPrime.LLS.PaperStatements

/-- Under RH, the width-eight kernel at the scales r², r⁻² and one
has the given unscaled principal cost. Apply the principal bound at each scale. -/
theorem triangular8_principal_sum_le (hRH : RiemannHypothesis) {r : ℝ} (hr : 0 < r) :
    (∑' n : ℕ,
            (triangularMellinKernel (by norm_num only : (0 : ℝ) < 8)).summand
              (1 : DirichletCharacter ℂ 1) (r ^ 2) n).re +
        (∑' n : ℕ,
            (triangularMellinKernel (by norm_num only : (0 : ℝ) < 8)).summand
              (1 : DirichletCharacter ℂ 1) (r ^ 2)⁻¹ n).re +
        2 *
          (∑' n : ℕ,
              (triangularMellinKernel (by norm_num only : (0 : ℝ) < 8)).summand
                (1 : DirichletCharacter ℂ 1) 1 n).re ≤
      13700 * (r + r⁻¹) + 8800 * (Real.sqrt r + (Real.sqrt r)⁻¹) + 45000 := by
  have hp := triangular8_principal_explicit hRH (sq_pos_of_pos hr)
  have hi := triangular8_principal_explicit hRH (inv_pos.mpr (sq_pos_of_pos hr))
  have h1 := triangular8_principal_explicit hRH (x := 1) (by norm_num only)
  have hroot : Real.sqrt (r ^ 2) = r := Real.sqrt_sq hr.le
  have hquarter : (r ^ 2) ^ (1 / 4 : ℝ) = Real.sqrt r := by
    rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le]
    norm_num only [Real.sqrt_eq_rpow]
  have hrooti : Real.sqrt ((r ^ 2)⁻¹) = r⁻¹ := by rw [Real.sqrt_inv, hroot]
  have hquarteri : ((r ^ 2)⁻¹) ^ (1 / 4 : ℝ) = (Real.sqrt r)⁻¹ := by
    rw [Real.inv_rpow (sq_nonneg r), hquarter]
  rw [hroot, hquarter] at hp
  rw [hrooti, hquarteri] at hi
  norm_num only [Real.sqrt_one, Real.one_rpow] at h1
  linarith only [hp, hi, h1]

/-- Under RH the principal sums at `r²`, its reciprocal and one are bounded
by the supplied caps `A` and `B` on the square-root and fourth-root terms.
The contribution at one is counted twice, giving the constant `2 * (A + B)`. -/
theorem triangular_principal_sum_le (hRH : RiemannHypothesis) {a r A B : ℝ}
    (ha : 0 < a) (hcap : a ≤ 18) (hr : 0 < r) (hA : 4 * Real.exp a ≤ A)
    (hB : 156 * Real.exp (a / 2) + 832 * Real.exp (a / 2 - 9) ≤ B) :
    (∑' n : ℕ,
            (triangularMellinKernel ha).summand
              (1 : DirichletCharacter ℂ 1) (r ^ 2) n).re +
        (∑' n : ℕ,
            (triangularMellinKernel ha).summand
              (1 : DirichletCharacter ℂ 1) (r ^ 2)⁻¹ n).re +
        2 *
          (∑' n : ℕ,
              (triangularMellinKernel ha).summand
                (1 : DirichletCharacter ℂ 1) 1 n).re ≤
      A * (r + r⁻¹) + B * (Real.sqrt r + (Real.sqrt r)⁻¹) + 2 * (A + B) := by
  have bound {x : ℝ} (hx : 0 < x) :=
    (triangular_principal_upper_precise hRH ha hcap hx).trans
      (add_le_add (mul_le_mul_of_nonneg_right hA (Real.sqrt_nonneg x))
        (mul_le_mul_of_nonneg_right hB (Real.rpow_nonneg hx.le _)))
  have hp := bound (sq_pos_of_pos hr)
  have hi := bound (inv_pos.mpr (sq_pos_of_pos hr))
  have h1 := bound (x := 1) (by norm_num only)
  have hroot : Real.sqrt (r ^ 2) = r := Real.sqrt_sq hr.le
  have hquarter : (r ^ 2) ^ (1 / 4 : ℝ) = Real.sqrt r := by
    rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le]
    norm_num only [Real.sqrt_eq_rpow]
  have hrooti : Real.sqrt ((r ^ 2)⁻¹) = r⁻¹ := by rw [Real.sqrt_inv, hroot]
  have hquarteri : ((r ^ 2)⁻¹) ^ (1 / 4 : ℝ) = (Real.sqrt r)⁻¹ := by
    rw [Real.inv_rpow (sq_nonneg r), hquarter]
  rw [hroot, hquarter] at hp
  rw [hrooti, hquarteri] at hi
  norm_num only [Real.sqrt_one, Real.one_rpow] at h1
  nlinarith only [hp, hi, h1]

/-- Under RH and an index at least 33000, the width-eight principal sums at
`r²`, its reciprocal and one have the stated explicit combined cost.
Apply the principal bound at each scale and divide by the index. -/
theorem triangular8_principal_cost (hRH : RiemannHypothesis) {r h : ℝ} (hr : 0 < r)
    (hh : 33000 ≤ h) :
    ((∑' n : ℕ,
              (triangularMellinKernel (by norm_num only : (0 : ℝ) < 8)).summand
                (1 : DirichletCharacter ℂ 1) (r ^ 2) n).re +
          (∑' n : ℕ,
              (triangularMellinKernel (by norm_num only : (0 : ℝ) < 8)).summand
                (1 : DirichletCharacter ℂ 1) (r ^ 2)⁻¹ n).re +
          2 *
            (∑' n : ℕ,
                (triangularMellinKernel (by norm_num only : (0 : ℝ) < 8)).summand
                  (1 : DirichletCharacter ℂ 1) 1 n).re) /
        h ≤
      (137 / 330 : ℝ) * (r + r⁻¹) + (4 / 15 : ℝ) * (Real.sqrt r + (Real.sqrt r)⁻¹) + 15 / 11 := by
  have hsum := triangular8_principal_sum_le hRH hr
  have hh0 : 0 < h := by linarith only [hh]
  apply (div_le_iff₀ hh0).2
  have hs : 0 ≤ Real.sqrt r := Real.sqrt_nonneg r
  have hri : 0 ≤ r⁻¹ := (inv_pos.mpr hr).le
  have hsi : 0 ≤ (Real.sqrt r)⁻¹ := inv_nonneg.mpr hs
  nlinarith only [hsum, hh, hr.le, hri, hs, hsi, mul_nonneg (sub_nonneg.mpr hh) hr.le,
    mul_nonneg (sub_nonneg.mpr hh) hri, mul_nonneg (sub_nonneg.mpr hh) hs,
    mul_nonneg (sub_nonneg.mpr hh) hsi]

end PseudoPrime.LLS.PaperStatements
