/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.General.CompletedProductBounds
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import PseudoPrime.AnalyticNumberTheory.Gamma.UniformDigamma

/-!
# Archimedean factors with general complex parameters

Work with the parameter range Re(kappa)>-1 in the right half-plane.
The exact gamma-factor logarithmic derivative connects the local zero count
to individual digamma estimates without a Riemann hypothesis.
-/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.General

/-- The product of d gamma factors Gamma((s+kappa_j)/2), for complex parameters
kappa_j. The parameter real parts are constrained separately by theorems.
This is the gamma-product component of the general L-function completion. -/
noncomputable def archimedeanGammaProduct {d : ℕ} (κ : Fin d → ℂ) (s : ℂ) : ℂ :=
  ∏ j : Fin d, Complex.Gamma ((s + κ j) / 2)

/-- If Re s>1 and Re kappa>-1, the gamma argument (s+kappa)/2 has positive
real part. Add the strict bounds and divide by two. This gives the original
general parameter range, without requiring kappa to be real or nonnegative. -/
theorem gammaArgument_re_pos {s κ : ℂ} (hs : 1 < s.re) (hκ : -1 < κ.re) : 0 < ((s + κ) / 2).re := by
  rw [Complex.div_ofNat_re, Complex.add_re]
  linarith only [hs, hκ]

/-- In the same right half-plane, the gamma argument is not any negative
natural number. Positive real part excludes every gamma pole. This supplies
the differentiability conditions for the gamma product. -/
theorem gammaArgument_ne_neg_nat {s κ : ℂ} (hs : 1 < s.re) (hκ : -1 < κ.re) (n : ℕ) :
    (s + κ) / 2 ≠ -(n : ℂ) := by
  intro h
  have hp := gammaArgument_re_pos hs hκ
  rw [h, Complex.neg_re, Complex.natCast_re] at hp
  exact (not_lt_of_ge (neg_nonpos.mpr (Nat.cast_nonneg n))) hp

/-- For parameters with Re kappa_j>-1 and Re s>1, every gamma factor has
positive-real-part argument and is nonzero. Take the finite product.
This provides right-half-plane nonvanishing of the archimedean product. -/
theorem archimedeanGammaProduct_ne_zero {d : ℕ} {κ : Fin d → ℂ} {s : ℂ} (hs : 1 < s.re)
    (hκ : ∀ j, -1 < (κ j).re) : archimedeanGammaProduct κ s ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro j _
  exact Complex.Gamma_ne_zero_of_re_pos (gammaArgument_re_pos hs (hκ j))

/-- With Re kappa_j>-1 and Re s>1, the archimedean gamma product is differentiable.
Exclude each gamma pole, compose with the affine argument, and differentiate
the finite product. This permits its logarithmic derivative to be used. -/
theorem differentiableAt_archimedeanGammaProduct {d : ℕ} {κ : Fin d → ℂ} {s : ℂ} (hs : 1 < s.re)
    (hκ : ∀ j, -1 < (κ j).re) : DifferentiableAt ℂ (archimedeanGammaProduct κ) s := by
  apply DifferentiableAt.fun_finsetProd
  intro j _
  exact
    (Complex.differentiableAt_Gamma _ (gammaArgument_ne_neg_nat hs (hκ j))).comp s
      (((hasDerivAt_id' s).add_const (κ j)).div_const 2).differentiableAt

/-- For nonzero q and arbitrary complex slope b, the logarithmic derivative
of q^(b*s) equals b*log q. Differentiate the complex power and cancel its
nonzero value. This supplies the pi-power contribution of the gamma factor. -/
theorem logDeriv_affinePower {q : ℂ} (hq : q ≠ 0) (b s : ℂ) :
    logDeriv (fun z ↦ q ^ (b * z)) s = b * Complex.log q := by
  have hd := ((hasDerivAt_id' s).const_mul b).const_cpow (c := q) (Or.inl hq)
  have hp : q ^ (b * s) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hq)
  rw [logDeriv_apply, hd.deriv]
  calc
    _ = (q ^ (b * s) * (b * Complex.log q)) / q ^ (b * s) := by
      congr 1; ring
    _ = _ := mul_div_cancel_left₀ _ hp

/-- The degree-d archimedean factor pi^(-d*s/2) times the product of
Gamma((s+kappa_j)/2). Its parameters may be complex; nonvanishing and
regularity are stated separately. This matches the completion factor in
Section 5.1 of the reference. -/
noncomputable def archimedeanGammaFactor {d : ℕ} (κ : Fin d → ℂ) (s : ℂ) : ℂ :=
  (Real.pi : ℂ) ^ ((-(d : ℂ) / 2) * s) * archimedeanGammaProduct κ s

/-- The real pi constant is nonzero after casting to the complex numbers.
Use positivity of real pi and injectivity of the real cast. This local
implementation fact permits differentiation of its exponential powers. -/
private theorem pi_complex_ne_zero : (Real.pi : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr Real.pi_ne_zero

/-- For Re s>1 and Re kappa_j>-1, the full archimedean factor is nonzero.
Combine the nonzero pi exponential with the gamma-product nonvanishing.
This removes an extra factor-nonvanishing premise from completion estimates. -/
theorem archimedeanGammaFactor_ne_zero {d : ℕ} {κ : Fin d → ℂ} {s : ℂ} (hs : 1 < s.re)
    (hκ : ∀ j, -1 < (κ j).re) : archimedeanGammaFactor κ s ≠ 0 := by
  exact
    mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl pi_complex_ne_zero))
      (archimedeanGammaProduct_ne_zero hs hκ)

/-- The full archimedean factor is differentiable in Re s>1 for parameters
with real part greater than minus one. Differentiate the pi exponential
and gamma product, then multiply. This supplies completion regularity. -/
theorem differentiableAt_archimedeanGammaFactor {d : ℕ} {κ : Fin d → ℂ} {s : ℂ} (hs : 1 < s.re)
    (hκ : ∀ j, -1 < (κ j).re) : DifferentiableAt ℂ (archimedeanGammaFactor κ) s := by
  exact
    ((((hasDerivAt_id' s).const_mul (-(d : ℂ) / 2)).const_cpow (c := (Real.pi : ℂ))
            (Or.inl pi_complex_ne_zero)).differentiableAt).mul
      (differentiableAt_archimedeanGammaProduct hs hκ)

end PseudoPrime.AnalyticNumberTheory.General
