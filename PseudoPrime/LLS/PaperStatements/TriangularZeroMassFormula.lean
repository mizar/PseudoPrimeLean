/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.LLS.PaperStatements.TriangularExplicitNumerics
public import PseudoPrime.LLS.PaperStatements.MellinKernelCompactZeroMass
public import PseudoPrime.LLS.PaperStatements.MellinKernelExplicitFormula

/-! # Positive triangular kernel zero sums and the scale-one explicit formula

Imaginary-axis positivity identifies the oscillating sum at one with absolute mass.
The exact residue formula then isolates this mass without a cancellation coefficient.
-/

@[expose] public section

namespace PseudoPrime.LLS.PaperStatements

/-- For a positive triangular parameter and a nonprincipal character, every
kernel zero term is the complex cast of its nonnegative norm. Identify divisor
multiplicity with natural analytic order and use the imaginary-axis sinc square.
This removes possible complex cancellation in the triangular zero ledger. -/
theorem triangular_kernelZeroTerm_eq_ofReal_norm {a : ℝ} (ha : 0 < a) {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hne : χ ≠ 1) (ρ : ℂ) :
    (triangularMellinKernel ha).kernelZeroTerm χ ρ =
      ((‖(triangularMellinKernel ha).kernelZeroTerm χ ρ‖ : ℝ) : ℂ) := by
  rw [MellinKernel.norm_kernelZeroTerm_eq_order_mul _ hne]
  rw [MellinKernel.kernelZeroTerm,
    AnalyticNumberTheory.DirichletL.completed_divisor_eq_orderNat hne, Int.cast_natCast]
  change
    (analyticOrderNatAt χ.completedLFunction ρ : ℂ) *
        Analysis.triangularMellinFunction a (Complex.I * ρ.im) =
      ((analyticOrderNatAt χ.completedLFunction ρ : ℝ) *
          ‖Analysis.triangularMellinFunction a (Complex.I * ρ.im)‖ :
        ℝ)
  rw [Analysis.norm_triangularMellinFunction_imaginary ha.ne',
    Analysis.triangularMellinFunction_imaginary ha.ne', Complex.ofReal_mul, Complex.ofReal_natCast]

/-- The triangular zero sum equals the complex cast of its absolute mass
for a nonprincipal character. Apply the pointwise positivity identity and
commute real casts with the infinite sum. This requires no GRH for the identity. -/
theorem triangular_kernelZeroSum_eq_ofReal_absoluteMass {a : ℝ} (ha : 0 < a) {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hne : χ ≠ 1) :
    (∑' ρ : ℂ, (triangularMellinKernel ha).kernelZeroTerm χ ρ) =
      ((∑' ρ : ℂ, ‖(triangularMellinKernel ha).kernelZeroTerm χ ρ‖ : ℝ) : ℂ) := by
  calc
    _ = ∑' ρ : ℂ, ((‖(triangularMellinKernel ha).kernelZeroTerm χ ρ‖ : ℝ) : ℂ) :=
      tsum_congr (fun ρ ↦ triangular_kernelZeroTerm_eq_ofReal_norm ha hne ρ)
    _ = _ := (Complex.ofReal_tsum _).symm

/-- At scale one, the triangular oscillating zero sum equals the complex
cast of the absolute zero mass. The phase is one and all zero terms are
nonnegative real casts. This connects the zero ledger to the explicit formula. -/
theorem triangular_zeroSum_one_eq_absoluteMass {a : ℝ} (ha : 0 < a) {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hne : χ ≠ 1) :
    (∑' ρ : ℂ, (triangularMellinKernel ha).oscillatingZeroTerm χ 1 ρ) =
      ((∑' ρ : ℂ, ‖(triangularMellinKernel ha).kernelZeroTerm χ ρ‖ : ℝ) : ℂ) := by
  simp only [MellinKernel.oscillatingZeroTerm, Complex.ofReal_one, Complex.one_cpow, mul_one]
  exact triangular_kernelZeroSum_eq_ofReal_absoluteMass ha hne

end PseudoPrime.LLS.PaperStatements
