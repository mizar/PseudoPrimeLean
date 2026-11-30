/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.Arithmetic.LogWeightedDifferences
public import Mathlib.Analysis.Complex.ExponentialBounds
public import PseudoPrime.AnalyticNumberTheory.Arithmetic.PrincipalCharacterSums

/-! # An elementary principal logarithmic difference with a positive margin -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.Arithmetic

/-- The elementary Chebyshev lower bound exceeds two thirds of the scale
from 40000 onward. The logarithmic loss is bounded by twice the square root. -/
theorem two_thirds_psi_at {t : ℝ} (ht : 40000 ≤ t) : (2 / 3 : ℝ) * t ≤ Chebyshev.psi t := by
  have htp : 0 ≤ t + 2 := by linarith only [ht]
  have hlog := Real.log_le_rpow_div htp (by norm_num only : (0 : ℝ) < 1 / 2)
  rw [← Real.sqrt_eq_rpow] at hlog
  have hs : (200 : ℝ) ≤ Real.sqrt (t + 2) := by
    have h := Real.sqrt_le_sqrt (show (40000 : ℝ) ≤ t + 2 by linarith only [ht])
    have he : Real.sqrt (40000 : ℝ) = 200 := by
      rw [show (40000 : ℝ) = 200 ^ 2 by norm_num only, Real.sqrt_sq (by norm_num only)]
    rwa [he] at h
  have hprod := mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg (t + 2))
  have hlog' : Real.log (t + 2) ≤ (t + 2) / 100 := by nlinarith only [hlog, hprod, Real.sq_sqrt htp]
  have hcheb := Chebyshev.psi_ge' (by linarith only [ht] : 0 ≤ t)
  have hlower :=
    mul_le_mul_of_nonneg_right Real.log_two_gt_d9.le (by linarith only [ht] : 0 ≤ t - 1)
  nlinarith only [ht, hlog', hcheb, hlower]

/-- Eventually the Chebyshev psi function exceeds two thirds of its scale.
Apply the explicit cutoff from the elementary lower bound. -/
theorem eventually_two_thirds_mul_le_psi :
    ∀ᶠ t : ℝ in Filter.atTop, (2 / 3 : ℝ) * t ≤ Chebyshev.psi t :=
  (Filter.eventually_ge_atTop 40000).mono fun _ ht ↦ two_thirds_psi_at ht

/-- From 50000 onward, the unsigned logarithmic difference exceeds
`17*x*log(5/4)/32`. Apply the Chebyshev estimate at the lower endpoint. -/
theorem logMangoldt_sub_4_5_at {x : ℝ} (hx : 50000 ≤ x) :
    (17 / 32 : ℝ) * x * Real.log (5 / 4) ≤
      logWeightedMangoldtSum x - logWeightedMangoldtSum (4 * x / 5) := by
  have hxone : 1 ≤ x := (by norm_num only : (1 : ℝ) ≤ 50000).trans hx
  have hNx : 40000 ≤ 4 * x / 5 := by linarith only [hx]
  have ht : 0 < 4 * x / 5 := by linarith only [hxone]
  have htx : 4 * x / 5 ≤ x := by linarith only [hxone]
  have hratio : x / (4 * x / 5) = (5 / 4 : ℝ) := by
    apply (div_eq_iff ht.ne').2
    ring
  have hlog : 0 ≤ Real.log (5 / 4 : ℝ) := Real.log_nonneg (by norm_num only)
  have hp := two_thirds_psi_at hNx
  have hb := (logWeightedMangoldtSum_difference_bounds ht htx).1
  rw [hratio] at hb
  exact
    (mul_le_mul_of_nonneg_right
          (by linarith only [hp, hxone] : (17 / 32 : ℝ) * x ≤ Chebyshev.psi (4 * x / 5)) hlog).trans
      hb

/-- There is an absolute cutoff above which the unsigned logarithmic difference
between `x` and `4x/5` exceeds `17x log(5/4)/32`. Apply the finite difference
inequality to the eventual Chebyshev lower bound. The coefficient exceeds one
half, leaving room for nonprincipal and prime-power errors in theta supply. -/
theorem exists_logMangoldt_sub_4_5_lower :
    ∃ X : ℝ,
      1 ≤ X ∧
        ∀ x : ℝ,
          X ≤ x →
            (17 / 32 : ℝ) * x * Real.log (5 / 4) ≤
              logWeightedMangoldtSum x - logWeightedMangoldtSum (4 * x / 5) := by
  exact ⟨50000, by norm_num only, fun _ hx ↦ logMangoldt_sub_4_5_at hx⟩

/-- At a positive scale the common-factor correction is nonnegative, for any
level. Each index lies below the cutoff, hence its logarithmic weight is
nonnegative. This lets a principal difference discard its lower-end correction. -/
theorem commonFactorLogWeightedSum_nonneg {x : ℝ} (hx : 0 < x) (q : ℕ) :
    0 ≤ commonFactorLogWeightedSum x q := by
  apply Finset.sum_nonneg
  intro n hn
  have hnI := (Finset.mem_filter.mp hn).1
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (Finset.mem_Ioc.mp hnI).1
  have hnx : (n : ℝ) ≤ x := (Nat.le_floor_iff hx.le).mp (Finset.mem_Ioc.mp hnI).2
  exact
    mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
      (Real.log_nonneg ((le_div_iff₀ hnpos).mpr (by simpa only [one_mul] using hnx)))

/-- For nonzero level and positive scale, the principal logarithmic difference
is at least the unsigned difference minus `omega(q) log(x)^2/2`. Use the exact
principal-character identity and discard the nonnegative lower-end correction.
This keeps the modulus dependence explicit for the uniform theta-supply budget. -/
theorem principalLogDifference_ge_sub_common_bound {q : ℕ} (hq : q ≠ 0) {x : ℝ} (hx : 0 < x) :
    logWeightedMangoldtSum x - logWeightedMangoldtSum (4 * x / 5) -
        (1 / 2 : ℝ) * q.primeFactors.card * (Real.log x) ^ 2 ≤
      (characterLogWeightedSum x (1 : DirichletCharacter ℂ q) -
          characterLogWeightedSum (4 * x / 5) (1 : DirichletCharacter ℂ q)).re := by
  rw [Complex.sub_re, characterLogWeightedSum_one_re_eq, characterLogWeightedSum_one_re_eq]
  have hb := commonFactorLogWeightedSum_le hq hx
  have hsmall :=
    commonFactorLogWeightedSum_nonneg
      (show 0 < 4 * x / 5 from div_pos (mul_pos (by norm_num only) hx) (by norm_num only)) q
  linarith only [hb, hsmall]

/-- From 50000 onward, the principal logarithmic difference has the same
lower bound as the unsigned difference after subtracting the explicit
common-factor correction. -/
theorem principalLogDifference_at {q : ℕ} (hq : q ≠ 0) {x : ℝ} (hx : 50000 ≤ x) :
    (17 / 32 : ℝ) * x * Real.log (5 / 4) - (1 / 2 : ℝ) * q.primeFactors.card * (Real.log x) ^ 2 ≤
      (characterLogWeightedSum x (1 : DirichletCharacter ℂ q) -
          characterLogWeightedSum (4 * x / 5) (1 : DirichletCharacter ℂ q)).re := by
  exact
    (sub_le_sub_right (logMangoldt_sub_4_5_at hx) _).trans
      (principalLogDifference_ge_sub_common_bound hq (by linarith only [hx]))

/-- Above one absolute cutoff, every nonzero level has principal logarithmic
difference at least `17x log(5/4)/32` minus its common-factor bound. Combine the
unsigned Chebyshev difference with the principal-character identity. The cutoff
is independent of the modulus, which is essential for the later uniform supply. -/
theorem exists_principalLogDifference_lower :
    ∃ X : ℝ,
      1 ≤ X ∧
        ∀ (q : ℕ),
          q ≠ 0 →
            ∀ x : ℝ,
              X ≤ x →
                (17 / 32 : ℝ) * x * Real.log (5 / 4) -
                    (1 / 2 : ℝ) * q.primeFactors.card * (Real.log x) ^ 2 ≤
                  (characterLogWeightedSum x (1 : DirichletCharacter ℂ q) -
                      characterLogWeightedSum (4 * x / 5) (1 : DirichletCharacter ℂ q)).re := by
  exact ⟨50000, by norm_num only, fun _ hq _ hx ↦ principalLogDifference_at hq hx⟩

end PseudoPrime.AnalyticNumberTheory.Arithmetic
