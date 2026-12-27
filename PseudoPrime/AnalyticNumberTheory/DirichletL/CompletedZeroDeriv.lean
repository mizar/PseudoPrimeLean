/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.DirichletL.CenteredHadamard

/-!
# Differentiation of completed Dirichlet zero resolvents

Individual RH separates completed zeros from real points at least one.
The inverse-square mass gives local termwise differentiation of the Hadamard expansion.
-/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.DirichletL

/-- The subtype of complex zeros of a character's completed L-function.
Its elements carry the zero equality used by individual RH to locate their real part.
This is the index type for shifted inverse-power sums and logarithmic-derivative identities. -/
abbrev CompletedZero {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :=
  { ρ : ℂ // χ.completedLFunction ρ = 0 }

/-- For a primitive nonprincipal character of modulus at least two with nonprincipal inverse
and individual RH, its natural zero multiplicities divided by squared distance to any real
sigma >= 1 form a summable series. Restrict the inverse-square divisor mass to actual zeros;
the critical-line denominator comparison can only decrease each term after shifting.
This is the local uniform majorant for termwise differentiation. -/
theorem summable_zero_invSquare_RH {q : ℕ} [NeZero q] (hq : 2 ≤ q) {χ : DirichletCharacter ℂ q}
    (hRH : GRH.DirichletRiemannHypothesis χ) (hp : χ.IsPrimitive) (hne : χ ≠ 1) (hinv : χ⁻¹ ≠ 1)
    {σ : ℝ} (hσ : 1 ≤ σ) :
    Summable
      (fun ρ : CompletedZero χ ↦
        (analyticOrderNatAt χ.completedLFunction (ρ : ℂ) : ℝ) / ‖(ρ : ℂ) - (σ : ℂ)‖ ^ 2) := by
  have hb :=
    (summable_divisor_div_normSq_of_RH hq hRH hp hne hinv).subtype
      (fun ρ : ℂ ↦ χ.completedLFunction ρ = 0)
  have he :
    ∀ ρ : CompletedZero χ,
      (MeromorphicOn.divisor χ.completedLFunction Set.univ (ρ : ℂ) : ℝ) / Complex.normSq (ρ : ℂ) =
        (analyticOrderNatAt χ.completedLFunction (ρ : ℂ) : ℝ) / ‖(ρ : ℂ)‖ ^ 2 :=
    fun ρ ↦ by rw [completed_divisor_eq_orderNat hne, Int.cast_natCast, Complex.normSq_eq_norm_sq]
  have hm := hb.congr he
  apply
    Summable.of_nonneg_of_le (fun ρ ↦ div_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) (fun ρ ↦ ?_) hm
  have hr := completed_zero_re_eq_half_of_RH hRH hp hinv ρ.property
  have hpos : 0 < ‖ρ.val‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (General.zero_ne_of_re_half hr))
  exact
    div_le_div_of_nonneg_left (Nat.cast_nonneg _) hpos
      (General.norm_sq_le_norm_sq_sub_real_of_half hr hσ)

end PseudoPrime.AnalyticNumberTheory.DirichletL
