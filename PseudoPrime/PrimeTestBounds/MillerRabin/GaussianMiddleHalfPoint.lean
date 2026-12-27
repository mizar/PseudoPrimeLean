/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianMiddleScalarResidual
import all PseudoPrime.PrimeTestBounds.MillerRabin.GaussianK141LowerCharge

/-! # Signs of the middle half-point residues -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- At the half point the mass extension is a rational product of two compact
numerator evaluations divided by the power of the balanced pole factor. -/
public theorem middle_half_point_re (Q : Polynomial ℚ) (a : ℚ) (m : ℕ) :
    (middleMassExtension Q a m ((1 / 2 : ℝ) : ℂ)).re =
      ((Q.eval (a + 1 / 2) * Q.eval (a - 1 / 2) / (a ^ 2 - (1 / 2 : ℚ) ^ 2) ^ m : ℚ) : ℝ) := by
  have hz : ((1 / 2 : ℝ) : ℂ) = ((1 / 2 : ℚ) : ℂ) := by
    simp only [Complex.ofReal_div, Complex.ofReal_one, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat,
      Complex.ofReal_ofNat]
  rw [hz, middle_mass_extension_product]
  rw [← Rat.cast_add, ← Rat.cast_neg, ← Rat.cast_add]
  have he (v : ℚ) : Q.eval₂ (Rat.castHom ℂ) (v : ℂ) = ((Q.eval v : ℚ) : ℂ) :=
    Polynomial.eval₂_at_apply (p := Q) (Rat.castHom ℂ) v
  rw [he, he, ← Rat.cast_pow, ← Rat.cast_pow, ← Rat.cast_sub, ← Rat.cast_pow, ← Rat.cast_mul, ←
    Rat.cast_div, ← Complex.ofReal_ratCast, Complex.ofReal_re]
  rw [add_comm (1 / 2 : ℚ), neg_add_eq_sub]

/-- A rational lower bound for six times the normalized K141 half-point
residue, used with its negative sign in the upper zero-mass bound. -/
public theorem middle_k141_half_point_lower :
    (24469 : ℝ) / 1000 ≤
      6 * (middleK141Norm : ℝ) *
        (middleMassExtension middleK141Kernel 2 16 ((1 / 2 : ℝ) : ℂ)).re := by
  rw [middle_half_point_re]
  have hc :
    (24469 : ℚ) / 1000 ≤
      6 * middleK141Norm *
        (middleK141Kernel.eval (2 + 1 / 2) * middleK141Kernel.eval (2 - 1 / 2) /
          (2 ^ 2 - (1 / 2 : ℚ) ^ 2) ^ 16) := by
    unfold middleK141Kernel
    rw [show (2 : ℚ) + 1 / 2 = (5 : ℤ) / (2 : ℤ) by decide +kernel,
      show (2 : ℚ) - 1 / 2 = (3 : ℤ) / (2 : ℤ) by decide +kernel,
      PolyRow.eval_eq_shift_head _ 14 5 2 (by decide) (by decide),
      PolyRow.eval_eq_shift_head _ 14 3 2 (by decide) (by decide)]
    decide +kernel
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_mul] using (Rat.cast_le (K := ℝ)).mpr hc

end PseudoPrime.PrimeTestBounds.MillerRabin
