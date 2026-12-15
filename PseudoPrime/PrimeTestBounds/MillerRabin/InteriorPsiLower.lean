/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.InteriorLowAbel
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

/-- The scalar lower estimate for the width-`a` principal sum, using a
Chebyshev error η√t on [17, r²]. The expression includes the boundary term at r². -/
@[expose]
public noncomputable def interiorWidthPsiLower (a η r : ℝ) : ℝ :=
  let z := Real.log r
  let w := Real.log 17
  (12 * a + 4 - 8 * z) * r - 2 * Real.sqrt 17 * (3 * a + 2 - z - w / 2) -
    η * (6 * a + (6 * a - 2) * z - 3 * z ^ 2 - (3 * a + 1) * w + z * w + w ^ 2 / 4)

/-- The boundary term and the truncated integral combine to the scalar
lower estimate. Evaluate both at the squared radius and at 17. -/
private theorem interior_width_psi_eval {a r η : ℝ} (hr : 0 < r) :
    ((6 * a - 2 * Real.log (r ^ 2)) * (r ^ 2) ^ (-1 / 2 : ℝ)) * (r ^ 2 - η * Real.sqrt (r ^ 2)) +
        (interiorPsiPrimitive (Real.log r + 24 - 3 * a) η (r ^ 2) -
          interiorPsiPrimitive (Real.log r + 24 - 3 * a) η 17) =
      interiorWidthPsiLower a η r := by
  rw [neg_div, Real.rpow_neg (sq_nonneg r), ← Real.sqrt_eq_rpow, Real.sqrt_sq hr.le, Real.log_pow]
  simp only [interiorPsiPrimitive, interiorWidthPsiLower, Real.sqrt_sq hr.le, Real.log_pow,
    Nat.cast_ofNat]
  rw [sq r, ← sub_mul, mul_assoc _ r⁻¹, mul_comm (r - η), inv_mul_cancel_left₀ hr.ne']
  ring

/-- A pointwise lower bound for ψ on [17, r²] provides the scalar lower
estimate for the joint width-`a` sum while retaining the integral on [1, 17]. -/
public theorem interior_width_psi_keep_low {a r η : ℝ} (ha : 0 < a) (hr : 0 < r) (hX : 17 ≤ r ^ 2)
    (hlog : Real.log (r ^ 2) ≤ 2 * a)
    (hpsi : ∀ t ∈ Set.Icc (17 : ℝ) (r ^ 2), t - η * Real.sqrt t ≤ Chebyshev.psi t) :
    let K := LLS.PaperStatements.triangularMellinKernel ha
    interiorWidthPsiLower a η r + interiorLowIntegral a r ≤
      (∑ m ∈ Finset.Icc 1 ⌊r ^ 2⌋₊, (K.summand (1 : DirichletCharacter ℂ 1) (r ^ 2) m).re) +
        2 * (∑ m ∈ Finset.Icc 1 ⌊r ^ 2⌋₊, (K.summand (1 : DirichletCharacter ℂ 1) 1 m).re) := by
  have hab := quarter_interior_abel (X := r ^ 2) ha (by linarith only [hX]) hlog
  have hcont : Continuous (fun t : ℝ ↦ t - η * Real.sqrt t) :=
    continuous_id.sub (Real.continuous_sqrt.const_mul η)
  have hlow :=
    interior_integral_keep_low (a := (3 * a - Real.log r) / 2) (by norm_num only : (1 : ℝ) ≤ 17) hX
      (by
        rw [Real.log_pow] at hlog ⊢; norm_num only at hlog ⊢; linarith only [hlog])
      hcont.continuousOn hpsi
  have hcoef : 0 ≤ (6 * a - 2 * Real.log (r ^ 2)) * (r ^ 2) ^ (-1 / 2 : ℝ) :=
    mul_nonneg (by linarith only [hlog, ha]) (Real.rpow_nonneg (sq_nonneg r) _)
  have hbd := mul_le_mul_of_nonneg_left (hpsi (r ^ 2) ⟨hX, le_rfl⟩) hcoef
  have he (t : ℝ) :
    2 * ((3 * a - Real.log r) / 2) + 1 - Real.log t / 2 =
      3 * a + 1 - Real.log r - Real.log t / 2 := by
    ring
  simp only [he] at hlow
  rw [interior_width_integral_eq (by norm_num only) hX, ← interiorLowIntegral,
    intervalIntegral.integral_of_le (by linarith only [hX] : (1 : ℝ) ≤ r ^ 2)] at hlow
  have he' (t : ℝ) :
    3 * a - Real.log (r ^ 2) / 2 + 1 - Real.log t / 2 =
      3 * a + 1 - Real.log r - Real.log t / 2 := by
    rw [Real.log_pow]
    norm_num only
    ring
  simp only [he'] at hab
  dsimp only
  rw [← interior_width_psi_eval (η := η) hr]
  linarith only [hab, hlow, hbd]

/-- On the interior support, the low interval has a nonnegative Abel weight. -/
public theorem interior_low_integral_nonneg {a r : ℝ} (ha : 0 < a) (hX : 17 ≤ r ^ 2)
    (hlog : Real.log (r ^ 2) ≤ 2 * a) : 0 ≤ interiorLowIntegral a r := by
  unfold interiorLowIntegral
  apply intervalIntegral.integral_nonneg (by norm_num only)
  intro t ht
  have h17 := Real.log_le_log (by norm_num only : (0 : ℝ) < 17) hX
  have htlog := Real.log_le_log (zero_lt_one.trans_le ht.1) ht.2
  have hrlog : Real.log (r ^ 2) = 2 * Real.log r := by rw [Real.log_pow, Nat.cast_ofNat]
  exact
    mul_nonneg
      (mul_nonneg (Real.rpow_nonneg (zero_le_one.trans ht.1) _)
        (by linarith only [ha, h17, htlog, hlog, hrlog]))
      (Chebyshev.psi_nonneg t)

/-- A pointwise lower bound for ψ on [17, r²] provides the scalar lower
estimate for the joint width-`a` sum. Positivity permits dropping [1, 17]. -/
public theorem interior_width_psi_lower_le {a r η : ℝ} (ha : 0 < a) (hr : 0 < r) (hX : 17 ≤ r ^ 2)
    (hlog : Real.log (r ^ 2) ≤ 2 * a)
    (hpsi : ∀ t ∈ Set.Icc (17 : ℝ) (r ^ 2), t - η * Real.sqrt t ≤ Chebyshev.psi t) :
    let K := LLS.PaperStatements.triangularMellinKernel ha
    interiorWidthPsiLower a η r ≤
      (∑ m ∈ Finset.Icc 1 ⌊r ^ 2⌋₊, (K.summand (1 : DirichletCharacter ℂ 1) (r ^ 2) m).re) +
        2 * (∑ m ∈ Finset.Icc 1 ⌊r ^ 2⌋₊, (K.summand (1 : DirichletCharacter ℂ 1) 1 m).re) := by
  have hi := interior_low_integral_nonneg ha hX hlog
  exact (le_add_of_nonneg_right hi).trans (interior_width_psi_keep_low ha hr hX hlog hpsi)

/-- A pointwise lower bound for ψ on [17, r²] provides the scalar lower
estimate for the joint width-eight sum. Positivity permits dropping [1, 17]. -/
public theorem interior_psi_lower_le {r η : ℝ} (hr : 0 < r) (hX : 17 ≤ r ^ 2)
    (hlog : Real.log (r ^ 2) ≤ 16)
    (hpsi : ∀ t ∈ Set.Icc (17 : ℝ) (r ^ 2), t - η * Real.sqrt t ≤ Chebyshev.psi t) :
    let K := LLS.PaperStatements.triangularMellinKernel (by norm_num only : (0 : ℝ) < 8)
    interiorPsiLower η r ≤
      (∑ m ∈ Finset.Icc 1 ⌊r ^ 2⌋₊, (K.summand (1 : DirichletCharacter ℂ 1) (r ^ 2) m).re) +
        2 * (∑ m ∈ Finset.Icc 1 ⌊r ^ 2⌋₊, (K.summand (1 : DirichletCharacter ℂ 1) 1 m).re) := by
  have h :=
    interior_width_psi_lower_le (a := 8) (by norm_num only) hr hX
      (by
        norm_num only; exact hlog)
      hpsi
  simpa only [interiorWidthPsiLower, interiorPsiLower, show (12 * 8 + 4 : ℝ) = 100 by norm_num only,
    show (3 * 8 + 2 : ℝ) = 26 by norm_num only, show (6 * 8 : ℝ) = 48 by norm_num only,
    show (48 - 2 : ℝ) = 46 by norm_num only, show (3 * 8 + 1 : ℝ) = 25 by norm_num only] using h

end PseudoPrime.PrimeTestBounds.MillerRabin
