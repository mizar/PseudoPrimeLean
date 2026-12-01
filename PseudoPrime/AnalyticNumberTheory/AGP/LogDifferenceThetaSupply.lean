/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.Arithmetic.CharacterProgressionSums
public import PseudoPrime.AnalyticNumberTheory.Arithmetic.CharacterLogDifferences
public import PseudoPrime.AnalyticNumberTheory.Arithmetic.PrincipalLogDifferenceLower
public import PseudoPrime.AnalyticNumberTheory.AGP.ProgressionTheta

import Mathlib.NumberTheory.LSeries.WeakPNT
import PseudoPrime.AnalyticNumberTheory.DirichletLFunction.FamilyScalarHalfScaleBudget

/-! # From logarithmic character difference budgets to progression theta supply -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.AGP

open Classical in
/-- For positive ordered cutoffs and a coprime residue, the principal logarithmic
difference minus the sum of nonprincipal norms is at most `phi(q) psi(y;q,a)
log(y/x)`. Apply weighted orthogonality and the pointwise upper difference bound.
This transfers analytic character errors to an unsmoothed progression sum. -/
theorem principalLogDiff_errors_le_psi {q a : ℕ} [NeZero q] (ha : Nat.Coprime a q) {x y : ℝ}
    (hx : 0 < x) (hxy : x ≤ y) :
    (Arithmetic.characterLogWeightedSum y (1 : DirichletCharacter ℂ q) -
            Arithmetic.characterLogWeightedSum x (1 : DirichletCharacter ℂ q)).re -
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1,
          ‖Arithmetic.characterLogWeightedSum y χ - Arithmetic.characterLogWeightedSum x χ‖ ≤
      (q.totient : ℝ) * psiInProgression y q a * Real.log (y / x) := by
  let w : ℕ → ℝ := fun n ↦
    Arithmetic.logWeightedMangoldtTerm y n -
      if n ≤ ⌊x⌋₊ then Arithmetic.logWeightedMangoldtTerm x n else 0
  have hb :=
    Arithmetic.weighted_progression_lower_of_character_sums (ZMod.unitOfCoprime a ha)
      (Finset.Ioc 0 ⌊y⌋₊) w
  dsimp only [w] at hb
  simp only [Arithmetic.sum_log_difference_weight_mul_character _ hxy] at hb
  have hfilter :
    (Finset.Ioc 0 ⌊y⌋₊).filter
        (fun n : ℕ ↦ ((ZMod.unitOfCoprime a ha : (ZMod q)ˣ) : ZMod q) = (n : ZMod q)) =
      (Finset.Ioc 0 ⌊y⌋₊).filter (fun n ↦ n % q = a % q) := by
    ext n
    simp only [Finset.mem_filter, ZMod.coe_unitOfCoprime, ZMod.natCast_eq_natCast_iff']
    exact and_congr_right (fun _ ↦ eq_comm)
  rw [hfilter] at hb
  have hs :
    (∑ n ∈ (Finset.Ioc 0 ⌊y⌋₊).filter (fun n ↦ n % q = a % q), w n) ≤
      psiInProgression y q a * Real.log (y / x) := by
    rw [psiInProgression, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro n hn
    have hnI := (Finset.mem_filter.mp hn).1
    exact
      (Arithmetic.logWeightedMangoldtTerm_difference hx hxy (Finset.mem_Ioc.mp hnI).1
          ((Nat.le_floor_iff (hx.trans_le hxy).le).mp (Finset.mem_Ioc.mp hnI).2)).2
  exact
    hb.trans
      (by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg q.totient))

open Classical in
/-- At scale at least one and a coprime residue, a principal coefficient `17/32`
and a total error budget `x log(5/4)/32` imply `theta(x;q,a) >= x/(2 phi(q))`.
The budget includes the common-factor correction, nonprincipal difference norms,
and the elementary prime-power loss. Combine the progression psi inequality with
`psi - theta <= 18 sqrt(x)` and cancel positive logarithm and totient factors. -/
theorem theta_lower_of_log_difference_budget {q a : ℕ} [NeZero q] (ha : Nat.Coprime a q) {x : ℝ}
    (hx : 1 ≤ x)
    (hprincipal :
      (17 / 32 : ℝ) * x * Real.log (5 / 4) - (1 / 2 : ℝ) * q.primeFactors.card * (Real.log x) ^ 2 ≤
        (Arithmetic.characterLogWeightedSum x (1 : DirichletCharacter ℂ q) -
            Arithmetic.characterLogWeightedSum (4 * x / 5) (1 : DirichletCharacter ℂ q)).re)
    (hbudget :
      (1 / 2 : ℝ) * q.primeFactors.card * (Real.log x) ^ 2 +
          (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1,
            ‖Arithmetic.characterLogWeightedSum x χ -
                Arithmetic.characterLogWeightedSum (4 * x / 5) χ‖) +
          18 * (q.totient : ℝ) * Real.sqrt x * Real.log (5 / 4) ≤
        (1 / 32 : ℝ) * x * Real.log (5 / 4)) :
    x / (2 * (q.totient : ℝ)) ≤ thetaInProgressionReal x q a := by
  have hxpos : 0 < x := zero_lt_one.trans_le hx
  have ht : 0 < 4 * x / 5 := div_pos (mul_pos (by norm_num only) hxpos) (by norm_num only)
  have htx : 4 * x / 5 ≤ x := by linarith only [hx]
  have hratio : x / (4 * x / 5) = (5 / 4 : ℝ) := by
    apply (div_eq_iff ht.ne').2
    ring
  have hlog : 0 < Real.log (5 / 4 : ℝ) := Real.log_pos (by norm_num only)
  have hb := principalLogDiff_errors_le_psi ha ht htx
  rw [hratio] at hb
  have hd := (psi_sub_thetaInProgression_bounds x q a hx).2
  have hφ : 0 < (q.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have hdm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd hφ.le) hlog.le
  have htheta :
    x / 2 * Real.log (5 / 4) ≤
      (q.totient : ℝ) * thetaInProgressionReal x q a * Real.log (5 / 4) := by
    nlinarith only [hprincipal, hbudget, hb, hdm]
  have ht' := (mul_le_mul_iff_left₀ hlog).mp htheta
  apply (div_le_iff₀ (mul_pos (by norm_num only) hφ)).mpr
  nlinarith only [ht']

open Classical in
/-- There is one absolute principal threshold for all positive moduli and
coprime residues. Above it, the displayed total logarithmic difference budget
implies the required progression theta lower bound. Insert the unconditional
principal estimate into the finite arithmetic conversion; bounding the
nonprincipal family uniformly remains an explicit separate analytic task. -/
theorem exists_uniform_log_difference_theta_threshold :
    ∃ X : ℝ,
      1 ≤ X ∧
        ∀ (q a : ℕ) [NeZero q],
          Nat.Coprime a q →
            ∀ x : ℝ,
              X ≤ x →
                (1 / 2 : ℝ) * q.primeFactors.card * (Real.log x) ^ 2 +
                    (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1,
                      ‖Arithmetic.characterLogWeightedSum x χ -
                          Arithmetic.characterLogWeightedSum (4 * x / 5) χ‖) +
                    18 * (q.totient : ℝ) * Real.sqrt x * Real.log (5 / 4) ≤
                  (1 / 32 : ℝ) * x * Real.log (5 / 4) →
                x / (2 * (q.totient : ℝ)) ≤ thetaInProgressionReal x q a := by
  obtain ⟨X, hX, hp⟩ := Arithmetic.exists_principalLogDifference_lower
  refine ⟨X, hX, ?_⟩
  intro q a inst ha x hx hbudget
  exact theta_lower_of_log_difference_budget ha (hX.trans hx) (hp q (NeZero.ne q) x hx) hbudget

/-- The principal half-scale logarithmic difference eventually contributes
at least `3*x/8` before the common-factor correction. Split at `3*x/4`
and use the prime number theorem at the lower endpoint of each subinterval. -/
theorem eventually_principal_half_lower :
    ∀ᶠ x : ℝ in Filter.atTop,
      ∀ q : ℕ,
        q ≠ 0 →
          (3 / 8 : ℝ) * x - (1 / 2 : ℝ) * q.primeFactors.card * (Real.log x) ^ 2 ≤
            (Arithmetic.characterLogWeightedSum x (1 : DirichletCharacter ℂ q) -
                Arithmetic.characterLogWeightedSum (x / 2) (1 : DirichletCharacter ℂ q)).re := by
  have hp :=
    Chebyshev.tendsto_psi_div_atTop.eventually
      (eventually_gt_nhds (by norm_num only : (19 / 20 : ℝ) < 1))
  obtain ⟨Y, hY⟩ := Filter.eventually_atTop.mp hp
  filter_upwards [Filter.eventually_ge_atTop (max (2 * Y) 2)] with x hx
  intro q hq
  have hx₂ : 2 ≤ x := (le_max_right _ _).trans hx
  have hx₀ : 0 < x := by linarith only [hx₂]
  have hY₂ : Y ≤ x / 2 := by linarith only [(le_max_left _ _).trans hx]
  have hmid : x / 2 ≤ 3 * x / 4 := by linarith only [hx₂]
  have hmid' : 3 * x / 4 ≤ x := by linarith only [hx₂]
  have hp₁ := (lt_div_iff₀ (by linarith only [hx₂] : 0 < x / 2)).mp (hY _ hY₂)
  have hp₂ := (lt_div_iff₀ (by linarith only [hx₂] : 0 < 3 * x / 4)).mp (hY _ (hY₂.trans hmid))
  have h₁ :=
    (Arithmetic.logWeightedMangoldtSum_difference_bounds (by linarith only [hx₂] : 0 < x / 2)
        hmid).1
  have h₂ :=
    (Arithmetic.logWeightedMangoldtSum_difference_bounds (by linarith only [hx₂] : 0 < 3 * x / 4)
        hmid').1
  have eq₁ : (3 * x / 4) / (x / 2) = 3 / 2 := by
    apply (div_eq_iff (ne_of_gt (by linarith only [hx₂] : 0 < x / 2))).mpr
    ring
  have eq₂ : x / (3 * x / 4) = 4 / 3 := by
    apply (div_eq_iff (ne_of_gt (by linarith only [hx₂] : 0 < 3 * x / 4))).mpr
    ring
  rw [eq₁] at h₁
  rw [eq₂] at h₂
  have hlog₁ : (2 / 5 : ℝ) ≤ Real.log (3 / 2) := by
    rw [Real.log_div (by norm_num only) (by norm_num only)]
    linarith only [Real.log_three_gt_d9, Real.log_two_lt_d9]
  have hlog₂ : (7 / 25 : ℝ) ≤ Real.log (4 / 3) := by
    rw [Real.log_div (by norm_num only) (by norm_num only),
      show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num only, Real.log_pow, Nat.cast_ofNat]
    linarith only [Real.log_two_gt_d9, Real.log_three_lt_d9]
  have hl₁ :=
    mul_le_mul hlog₁ hp₁.le (by linarith only [hx₀] : (0 : ℝ) ≤ 19 / 20 * (x / 2))
      (Real.log_nonneg (by norm_num only))
  have hl₂ :=
    mul_le_mul hlog₂ hp₂.le (by linarith only [hx₀] : (0 : ℝ) ≤ 19 / 20 * (3 * x / 4))
      (Real.log_nonneg (by norm_num only))
  rw [Complex.sub_re, Arithmetic.characterLogWeightedSum_one_re_eq,
    Arithmetic.characterLogWeightedSum_one_re_eq]
  have hc := Arithmetic.commonFactorLogWeightedSum_le hq hx₀
  have hc' := Arithmetic.commonFactorLogWeightedSum_nonneg (by linarith only [hx₂] : 0 < x / 2) q
  linarith only [h₁, h₂, hl₁, hl₂, hc, hc', hx₀]

open Classical in
/-- A single half-scale character error at the target argument suffices
for the progression theta lower bound. Principal mass is at least `3*x/8`
before correction, and the logarithmic weight is at most `log 2 < 7/10`. -/
theorem eventually_theta_of_halfScale_at :
    ∀ᶠ x : ℝ in Filter.atTop,
      ∀ (q a : ℕ) [NeZero q],
        a.Coprime q →
          ((1 / 2 : ℝ) * q.primeFactors.card * (Real.log x) ^ 2 +
              (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1,
                ‖Arithmetic.characterLogWeightedSum x χ -
                    Arithmetic.characterLogWeightedSum (x / 2) χ‖) +
              18 * (q.totient : ℝ) * Real.sqrt x * Real.log 2 ≤
            x / 40) →
          x / (2 * (q.totient : ℝ)) ≤ thetaInProgressionReal x q a := by
  filter_upwards [eventually_principal_half_lower, Filter.eventually_ge_atTop (1 : ℝ)] with x hp hx
  intro q a _ ha hbudget
  have hx₀ := zero_lt_one.trans_le hx
  have hhalf : 0 < x / 2 := div_pos hx₀ (by norm_num only)
  have he : x / (x / 2) = 2 := by
    apply (div_eq_iff (ne_of_gt hhalf)).mpr
    ring
  have hb := principalLogDiff_errors_le_psi ha hhalf (by linarith only [hx] : x / 2 ≤ x)
  rw [he] at hb
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num only)
  have hφ : 0 < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have hd :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (psi_sub_thetaInProgression_bounds x q a hx).2 hφ.le) hlog.le
  have hprincipal := hp q (NeZero.ne q)
  have hl : x / 2 * Real.log 2 ≤ (q.totient : ℝ) * thetaInProgressionReal x q a * Real.log 2 := by
    have hlog' : Real.log 2 ≤ 7 / 10 := by linarith only [Real.log_two_lt_d9]
    nlinarith only [hprincipal, hb, hd, hbudget,
      mul_le_mul_of_nonneg_left hlog' (by linarith only [hx] : 0 ≤ x / 2)]
  have hf := (mul_le_mul_iff_left₀ hlog).mp hl
  apply (div_le_iff₀ (mul_pos (by norm_num only) hφ)).mpr
  nlinarith only [hf]

open Classical in
/-- For θ < 1/2, a half-interval character error at most x/120 gives the half-main-term
theta bound uniformly for reduced classes at levels up to x^θ. The level-change and
prime-power errors are absorbed by the strict exponent margin. -/
theorem eventually_theta_of_half_error {θ : ℝ} (ht : θ < 1 / 2) :
    ∀ᶠ x : ℝ in Filter.atTop,
      ∀ (q a : ℕ) [NeZero q],
        a.Coprime q →
          (q : ℝ) ≤ x ^ θ →
          (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1,
              ‖Arithmetic.characterLogWeightedSum x χ -
                  Arithmetic.characterLogWeightedSum (x / 2) χ‖) ≤
            x / 120 →
          x / (2 * (q.totient : ℝ)) ≤ thetaInProgressionReal x q a := by
  have hε : (0 : ℝ) < 1 / 120 := by norm_num only
  filter_upwards [eventually_theta_of_halfScale_at,
    DirichletLFunction.LogFreeDensity.eventually_level_change_small_of_lt_half hε ht,
    DirichletLFunction.eventually_level_sqrt_log_small_of_lt_half (by norm_num only : (0 : ℝ) ≤ 18)
      hε ht,
    Filter.eventually_ge_atTop (1 : ℝ)] with x hθ hc hp hx
  intro q a _ ha hq hs
  have hq₀ : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  have hpc : (q.primeFactors.card : ℝ) ≤ q :=
    Nat.cast_le.mpr (Arithmetic.card_primeFactors_le_level (NeZero.ne q))
  have hcommon : (1 / 2 : ℝ) * q.primeFactors.card * (Real.log x) ^ 2 ≤ x / 120 := by
    have hq₁ : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
    have h := mul_le_mul_of_nonneg_right hpc (sq_nonneg (Real.log x))
    have h' := mul_nonneg (mul_nonneg hq₀ (sub_nonneg.mpr hq₁)) (sq_nonneg (Real.log x))
    nlinarith only [h, h', hc q hq, mul_nonneg hq₀ (sq_nonneg (Real.log x))]
  have hlog : Real.log 2 ≤ 1 := by linarith only [Real.log_two_lt_d9]
  have hL : 1 ≤ (1 + Real.log x) ^ (3 : ℕ) :=
    one_le_pow₀ (le_add_of_nonneg_right (Real.log_nonneg hx))
  have hφ : (q.totient : ℝ) ≤ q := Nat.cast_le.mpr (Nat.totient_le q)
  have hpp : 18 * (q.totient : ℝ) * Real.sqrt x * Real.log 2 ≤ x / 120 := by
    have h :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hφ (by norm_num only : (0 : ℝ) ≤ 18))
        (Real.sqrt_nonneg x)
    have hm :=
      mul_le_mul h hlog (Real.log_nonneg (by norm_num only))
        (mul_nonneg (mul_nonneg (by norm_num only : (0 : ℝ) ≤ 18) hq₀) (Real.sqrt_nonneg x))
    have hm' :=
      mul_le_mul_of_nonneg_left hL
        (mul_nonneg (mul_nonneg (by norm_num only : (0 : ℝ) ≤ 18) hq₀) (Real.sqrt_nonneg x))
    nlinarith only [hm, hm', hp q hq]
  exact hθ q a ha (by linarith only [hcommon, hs, hpp])

open Classical in
/-- For levels at most `x^(83/200)`, an error of `x/120` in the
nonprincipal half-scale character sum suffices for the theta lower bound.
The two other thirds of the available budget absorb common factors and
higher prime powers, uniformly as `x` tends to infinity. -/
theorem eventually_theta_of_half_error_231 :
    ∀ᶠ x : ℝ in Filter.atTop,
      ∀ (q a : ℕ) [NeZero q],
        a.Coprime q →
          (q : ℝ) ≤ x ^ (83 / 200 : ℝ) →
          (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1,
              ‖Arithmetic.characterLogWeightedSum x χ -
                  Arithmetic.characterLogWeightedSum (x / 2) χ‖) ≤
            x / 120 →
          x / (2 * (q.totient : ℝ)) ≤ thetaInProgressionReal x q a := by
  exact eventually_theta_of_half_error (by norm_num only)

end PseudoPrime.AnalyticNumberTheory.AGP
