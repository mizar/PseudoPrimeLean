/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.LLS.PaperStatements.MellinKernelZeros
public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSixPoleTripleMass

/-! Three-character oscillatory zero bound for the refined kernel. -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- For a nonprincipal character, the zero-term norm is its nonnegative multiplicity
times the kernel norm. -/
theorem refined_kernel_zero_norm {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hne : χ ≠ 1)
    (ρ : ℂ) :
    ‖refinedSixPoleKernel.kernelZeroTerm χ ρ‖ =
      (MeromorphicOn.divisor χ.completedLFunction Set.univ ρ : ℝ) *
        ‖refinedSixPoleKernel.function (Complex.I * ρ.im)‖ := by
  have ha : AnalyticOnNhd ℂ χ.completedLFunction Set.univ := fun z _ ↦
    (DirichletCharacter.differentiable_completedLFunction hne).analyticAt z
  have hd : (0 : ℝ) ≤ (MeromorphicOn.divisor χ.completedLFunction Set.univ ρ : ℝ) := by
    exact_mod_cast MeromorphicOn.AnalyticOnNhd.divisor_nonneg ha ρ
  unfold LLS.PaperStatements.MellinKernel.kernelZeroTerm
  rw [norm_mul, Complex.norm_intCast, abs_of_nonneg hd]

/-- Under GRH, the oscillatory zero sum is bounded in norm by the actual refined zero mass. -/
theorem refined_oscillating_zero_le_mass {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    {χ : DirichletCharacter ℂ q} (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis)
    (hp : χ.IsPrimitive) (hne : χ ≠ 1) (hinv : χ⁻¹ ≠ 1) {x : ℝ} (hx : 0 < x) :
    ‖∑' ρ : ℂ, refinedSixPoleKernel.oscillatingZeroTerm χ x ρ‖ ≤ sixMass χ := by
  have hs :=
    LLS.PaperStatements.MellinKernel.summable_oscillatingZeroTerm refinedSixPoleKernel hq hGRH hp
      hne hinv hx
  have hn := norm_tsum_le_tsum_norm hs.norm
  have he (ρ : ℂ) :=
    (LLS.PaperStatements.MellinKernel.norm_oscillatingZeroTerm refinedSixPoleKernel χ hx ρ).trans
      (refined_kernel_zero_norm hne ρ)
  rw [tsum_congr he] at hn
  exact hn

end PseudoPrime.PrimeTestBounds.MillerRabin
