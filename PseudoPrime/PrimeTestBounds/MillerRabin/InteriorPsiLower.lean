/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterInteriorAbel
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterInteriorLower
import PseudoPrime.PrimeTestBounds.MillerRabin.InteriorPsiPrimitive

/-! # Finite Chebyshev lower bound for the joint principal sum -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The scalar lower estimate for the width-eight principal sum, using a
Chebyshev error η√t on [17, r²]. This is R₈₁ when η = 0.81. -/
@[expose]
public noncomputable def interiorPsiLower (η r : ℝ) : ℝ :=
  let z := Real.log r
  let w := Real.log 17
  (100 - 8 * z) * r - 2 * Real.sqrt 17 * (26 - z - w / 2) -
    η * (48 + 46 * z - 3 * z ^ 2 - 25 * w + z * w + w ^ 2 / 4)

/-- The boundary term and the truncated integral combine to the scalar
lower estimate. Evaluate both at the squared radius and at 17. -/
private theorem interior_psi_eval {r η : ℝ} (hr : 0 < r) :
    ((48 - 2 * Real.log (r ^ 2)) * (r ^ 2) ^ (-1 / 2 : ℝ)) * (r ^ 2 - η * Real.sqrt (r ^ 2)) +
        (interiorPsiPrimitive (Real.log r) η (r ^ 2) - interiorPsiPrimitive (Real.log r) η 17) =
      interiorPsiLower η r := by
  rw [neg_div, Real.rpow_neg (sq_nonneg r), ← Real.sqrt_eq_rpow, Real.sqrt_sq hr.le, Real.log_pow]
  simp only [interiorPsiPrimitive, interiorPsiLower, Real.sqrt_sq hr.le, Real.log_pow,
    Nat.cast_ofNat]
  field_simp [hr.ne']
  ring

/-- A pointwise lower bound for ψ on [17, r²] provides the scalar lower
estimate for the joint width-eight sum. Positivity permits dropping [1, 17]. -/
public theorem interior_psi_lower_le {r η : ℝ} (hr : 0 < r) (hX : 17 ≤ r ^ 2)
    (hlog : Real.log (r ^ 2) ≤ 16)
    (hpsi : ∀ t ∈ Set.Icc (17 : ℝ) (r ^ 2), t - η * Real.sqrt t ≤ Chebyshev.psi t) :
    let K := LLS.PaperStatements.triangularMellinKernel (by norm_num only : (0 : ℝ) < 8)
    interiorPsiLower η r ≤
      (∑ m ∈ Finset.Icc 1 ⌊r ^ 2⌋₊, (K.summand (1 : DirichletCharacter ℂ 1) (r ^ 2) m).re) +
        2 * (∑ m ∈ Finset.Icc 1 ⌊r ^ 2⌋₊, (K.summand (1 : DirichletCharacter ℂ 1) 1 m).re) := by
  have hab :=
    quarter_interior_abel (a := 8) (X := r ^ 2) (by norm_num only) (by linarith only [hX])
      (by linarith only [hlog])
  have hcont : Continuous (fun t : ℝ ↦ t - η * Real.sqrt t) :=
    continuous_id.sub (Real.continuous_sqrt.const_mul η)
  have hlow :=
    interior_integral_of_psi (a := (24 - Real.log r) / 2) (by norm_num only : (1 : ℝ) ≤ 17) hX
      (by
        rw [Real.log_pow] at hlog ⊢; norm_num only at hlog ⊢; linarith only [hlog])
      hcont.continuousOn hpsi
  have hcoef : 0 ≤ (48 - 2 * Real.log (r ^ 2)) * (r ^ 2) ^ (-1 / 2 : ℝ) :=
    mul_nonneg (by linarith only [hlog]) (Real.rpow_nonneg (sq_nonneg r) _)
  have hbd := mul_le_mul_of_nonneg_left (hpsi (r ^ 2) ⟨hX, le_rfl⟩) hcoef
  have he (t : ℝ) :
    2 * ((24 - Real.log r) / 2) + 1 - Real.log t / 2 = 25 - Real.log r - Real.log t / 2 := by ring
  simp only [he] at hlow
  rw [interior_psi_integral_eq (by norm_num only) hX,
    intervalIntegral.integral_of_le (by linarith only [hX] : (1 : ℝ) ≤ r ^ 2)] at hlow
  have he' (t : ℝ) :
    24 - Real.log (r ^ 2) / 2 + 1 - Real.log t / 2 = 25 - Real.log r - Real.log t / 2 := by
    rw [Real.log_pow]
    norm_num only
    ring
  norm_num only at hab
  simp only [he'] at hab
  dsimp only
  rw [← interior_psi_eval (η := η) hr]
  linarith only [hab, hlow, hbd]

end PseudoPrime.PrimeTestBounds.MillerRabin
