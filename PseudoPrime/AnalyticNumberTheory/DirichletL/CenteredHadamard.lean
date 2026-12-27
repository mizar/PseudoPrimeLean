/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.DirichletL.PrimitiveFunctionalEquation
public import PseudoPrime.AnalyticNumberTheory.General.ShiftedZeroBounds
public import PseudoPrime.AnalyticNumberTheory.General.EntireHadamard
public import PseudoPrime.AnalyticNumberTheory.General.EntireOrder

/-!
# Completed Dirichlet logarithmic derivatives away from the critical line

The growth bound yields absolute convergence at every point. Nonvanishing
is needed only to identify sums with logarithmic derivatives. Under RH the
critical-line estimate also gives an explicit pointwise majorant.
-/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.DirichletL

/-- For a primitive nonprincipal character of modulus at least two and nonprincipal inverse,
the raw completed L-function has order at most one, without RH.
Its ball bound supplies a logarithmic exponential envelope; the general real-power comparison
converts this envelope into the order condition used by the entire Hadamard theorem. -/
theorem completed_hasOrderAtMostOne {q : ℕ} [NeZero q] (hq : 2 ≤ q) {χ : DirichletCharacter ℂ q}
    (hp : χ.IsPrimitive) (hne : χ ≠ 1) (hinv : χ⁻¹ ≠ 1) :
    General.HasOrderAtMostOne (DirichletCharacter.completedLFunction χ) := by
  apply
    General.hasOrderAtMostOne_of_exp_norm_mul_log_bound (DirichletCharacter.completedLFunction χ)
      (show 0 < 4 * (q : ℝ) + 3 by nlinarith only [(Nat.cast_nonneg q : (0 : ℝ) ≤ q)])
  intro s hs
  exact
    (norm_completed_le_completedBallBound (Nat.lt_of_lt_of_le (by norm_num only : 1 < 2) hq) hp hne
          hinv (zero_le_one.trans hs) le_rfl).trans
      (completedLFunctionBallBound_le_exp hq hs)

/-- For a nonprincipal character, the completed L-function is entire, so its global divisor
at each point equals the natural analytic multiplicity cast to an integer.
Apply the analytic divisor formula and identify the finite and infinite analytic-order cases.
This reconciles the divisor-weighted Dirichlet series with the entire Hadamard API. -/
theorem completed_divisor_eq_orderNat {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hne : χ ≠ 1)
    (ρ : ℂ) :
    MeromorphicOn.divisor (DirichletCharacter.completedLFunction χ) Set.univ ρ =
      (analyticOrderNatAt (DirichletCharacter.completedLFunction χ) ρ : ℤ) := by
  have ha : AnalyticOnNhd ℂ (DirichletCharacter.completedLFunction χ) Set.univ := fun z _ ↦
    (DirichletCharacter.differentiable_completedLFunction hne).analyticAt z
  rw [MeromorphicOn.AnalyticOnNhd.divisor_apply ha (Set.mem_univ ρ)]
  unfold analyticOrderNatAt
  induction analyticOrderAt (DirichletCharacter.completedLFunction χ) ρ using ENat.recTopCoe <;> rfl

/-- The order-one growth estimate at exponent 3/2 gives one envelope
for absolute convergence and both logarithmic derivative identities. -/
private theorem completed_subquadratic {q : ℕ} [NeZero q] (hq : 2 ≤ q) {χ : DirichletCharacter ℂ q}
    (hp : χ.IsPrimitive) (hne : χ ≠ 1) (hinv : χ⁻¹ ≠ 1) :
    ∃ C : ℝ,
      0 < C ∧ ∀ z : ℂ, ‖χ.completedLFunction z‖ ≤ Real.exp (C * (‖z‖ + 1) ^ (3 / 2 : ℝ)) := by
  exact
    General.exists_exp_bound_of_orderAtMostOne
      (DirichletCharacter.differentiable_completedLFunction hne).continuous
      (completed_hasOrderAtMostOne hq hp hne hinv) (by norm_num only)

/-- At any nonzero value of a primitive nonprincipal completed L-function,
the divisor-weighted genus series sums to its logarithmic derivative minus
the value at zero. The entire Hadamard identity gives both convergence and
the value, with no restriction on the real part of the argument. -/
theorem hasSum_completed_genus {q : ℕ} [NeZero q] (hq : 2 ≤ q) {χ : DirichletCharacter ℂ q}
    (hp : χ.IsPrimitive) (hne : χ ≠ 1) (hinv : χ⁻¹ ≠ 1) {s : ℂ} (hs : χ.completedLFunction s ≠ 0) :
    HasSum
      (fun ρ : ℂ ↦
        (MeromorphicOn.divisor χ.completedLFunction Set.univ ρ : ℂ) * (1 / (s - ρ) + 1 / ρ))
      (logDeriv χ.completedLFunction s - logDeriv χ.completedLFunction 0) := by
  have hF := DirichletCharacter.differentiable_completedLFunction hne
  obtain ⟨C, hC, hg⟩ := completed_subquadratic hq hp hne hinv
  apply
    (General.hasSum_centered_genus hF (completed_zero_ne_zero_of_primitive hp hne) hC
        (by norm_num only : (0 : ℝ) ≤ 3 / 2) (by norm_num only) hg hs).congr_fun
  intro ρ
  rw [completed_divisor_eq_orderNat hne ρ, Int.cast_natCast]

end PseudoPrime.AnalyticNumberTheory.DirichletL
