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

/-- For a primitive nonprincipal character satisfying individual RH and Re s > 1/2,
the divisor-weighted genus term is bounded by an explicit multiple of inverse-square zero mass.
A nonzero divisor identifies a critical-line zero, and analyticity makes its multiplicity
nonnegative. The horizontal separation estimate supplies absolute convergence. -/
theorem norm_completed_genusTerm_le {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hRH : GRH.DirichletRiemannHypothesis χ) (hp : χ.IsPrimitive) (hne : χ ≠ 1) (hinv : χ⁻¹ ≠ 1)
    {s : ℂ} (hs : 1 / 2 < s.re) (ρ : ℂ) :
    ‖(MeromorphicOn.divisor (DirichletCharacter.completedLFunction χ) Set.univ ρ : ℂ) *
          (1 / (s - ρ) + 1 / ρ)‖ ≤
      (‖s‖ * (1 + ‖s‖ / (s.re - 1 / 2))) *
        ((MeromorphicOn.divisor (DirichletCharacter.completedLFunction χ) Set.univ ρ : ℝ) /
          Complex.normSq ρ) := by
  let D := MeromorphicOn.divisor (DirichletCharacter.completedLFunction χ) Set.univ ρ
  by_cases hD : D = 0
  · change ‖(D : ℂ) * _‖ ≤ _ * ((D : ℝ) / _)
    simp only [hD, Int.cast_zero, zero_mul, norm_zero, zero_div, mul_zero, le_refl]
  · have hz := completed_zero_of_divisor_ne_zero hne hD
    have hr := completed_zero_re_eq_half_of_RH hRH hp hinv hz
    have ha : AnalyticOnNhd ℂ (DirichletCharacter.completedLFunction χ) Set.univ := fun z _ ↦
      (DirichletCharacter.differentiable_completedLFunction hne).analyticAt z
    have hn : (0 : ℝ) ≤ D := by exact_mod_cast MeromorphicOn.AnalyticOnNhd.divisor_nonneg ha ρ
    change ‖(D : ℂ) * _‖ ≤ _ * ((D : ℝ) / _)
    rw [norm_mul, Complex.norm_intCast, abs_of_nonneg hn]
    have hb := mul_le_mul_of_nonneg_left (General.norm_genusTerm_le_inverseSquare hr hs) hn
    rw [← Complex.normSq_eq_norm_sq] at hb
    exact hb.trans_eq (by ring)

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

/-- For a primitive nonprincipal character of modulus at least two, the
divisor-weighted genus-one series converges absolutely at every complex s.
Use the order bound with exponent 3/2 and convert analytic orders to the
global divisor. This summability statement also applies when s is a zero,
with division by zero interpreted as in Lean. -/
theorem summable_completed_genus_terms {q : ℕ} [NeZero q] (hq : 2 ≤ q) {χ : DirichletCharacter ℂ q}
    (hp : χ.IsPrimitive) (hne : χ ≠ 1) (hinv : χ⁻¹ ≠ 1) (s : ℂ) :
    Summable
      (fun ρ : ℂ ↦
        (MeromorphicOn.divisor χ.completedLFunction Set.univ ρ : ℂ) * (1 / (s - ρ) + 1 / ρ)) := by
  have hF := DirichletCharacter.differentiable_completedLFunction hne
  obtain ⟨C, hC, hg⟩ := completed_subquadratic hq hp hne hinv
  apply
    (General.summable_genusTerms_of_entireGrowth hF (completed_zero_ne_zero_of_primitive hp hne) hC
        (by norm_num only : (0 : ℝ) ≤ 3 / 2) (by norm_num only) hg s).congr
  intro ρ
  rw [completed_divisor_eq_orderNat hne ρ, Int.cast_natCast]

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

/-- For a primitive nonprincipal character and any two points of nonvanishing,
the difference of the completed logarithmic derivatives is the sum of
the divisor-weighted reciprocal differences. Apply the entire two-point
formula, then express its analytic multiplicities as a divisor. -/
theorem hasSum_completed_resolvent {q : ℕ} [NeZero q] (hq : 2 ≤ q) {χ : DirichletCharacter ℂ q}
    (hp : χ.IsPrimitive) (hne : χ ≠ 1) (hinv : χ⁻¹ ≠ 1) {s t : ℂ} (hs : χ.completedLFunction s ≠ 0)
    (ht : χ.completedLFunction t ≠ 0) :
    HasSum
      (fun ρ : ℂ ↦
        (MeromorphicOn.divisor χ.completedLFunction Set.univ ρ : ℂ) * (1 / (s - ρ) - 1 / (t - ρ)))
      (logDeriv χ.completedLFunction s - logDeriv χ.completedLFunction t) := by
  have hF := DirichletCharacter.differentiable_completedLFunction hne
  obtain ⟨C, hC, hg⟩ := completed_subquadratic hq hp hne hinv
  apply
    (General.hasSum_resolventDifference hF (completed_zero_ne_zero_of_primitive hp hne) hC
        (by norm_num only : (0 : ℝ) ≤ 3 / 2) (by norm_num only) hg hs ht).congr_fun
  intro ρ
  rw [completed_divisor_eq_orderNat hne ρ, Int.cast_natCast]

/-- For Re s > 1, centering the completed expansion at -1 gives two
positive real kernels on the critical strip. The zero-free regions give
nonvanishing at both arguments, so the two-point formula applies directly.
This form is used to bound local zero counts. -/
theorem hasSum_genus_neg_one {q : ℕ} [NeZero q] (hq : 2 ≤ q) {χ : DirichletCharacter ℂ q}
    (hp : χ.IsPrimitive) (hne : χ ≠ 1) (hinv : χ⁻¹ ≠ 1) {s : ℂ} (hs : 1 < s.re) :
    HasSum
      (fun ρ : ℂ ↦
        (MeromorphicOn.divisor χ.completedLFunction Set.univ ρ : ℂ) * (1 / (s - ρ) + 1 / (1 + ρ)))
      (logDeriv χ.completedLFunction s - logDeriv χ.completedLFunction (-1)) := by
  have hm : χ.completedLFunction (-1) ≠ 0 := by
    intro hz
    have h := completedLFunction_zero_re_pos hp hinv hz
    norm_num only [Complex.neg_re, Complex.one_re] at h
  apply
    (hasSum_completed_resolvent hq hp hne hinv (completed_ne_zero_of_one_le_re hne hs.le)
        hm).congr_fun
  intro ρ
  rw [show (-1 : ℂ) - ρ = -(1 + ρ) by ring, div_neg, sub_neg_eq_add]

end PseudoPrime.AnalyticNumberTheory.DirichletL
