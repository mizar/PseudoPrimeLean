/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.AGP.LarsenProgressionMean
import PseudoPrime.AnalyticNumberTheory.Arithmetic.ReciprocalTotientMean
import PseudoPrime.AnalyticNumberTheory.PrimeSums.PsiLogPower

import PseudoPrime.Analysis.LogarithmicPowerAbsorption

/-! # Larsen's progression distribution to arbitrary logarithmic order -/

namespace PseudoPrime.AnalyticNumberTheory.AGP

/-- The conductor-one principal character evaluates to one at every integer,
so its unweighted Mangoldt sum is the ordinary Chebyshev sum. -/
private theorem principal_mangoldt_eq_psi (y : ℝ) :
    Arithmetic.characterMangoldtSum y (1 : DirichletCharacter ℂ 1) = (Chebyshev.psi y : ℂ) := by
  rw [Arithmetic.characterMangoldtSum, Arithmetic.psi_eq_positive_sum, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro m _
  have h : (m : ZMod 1) = 1 := Subsingleton.elim _ _
  rw [h, map_one, mul_one]

/-- Absorb the exponential saving of the nonprincipal progression mean into any
fixed inverse logarithmic power, including the reciprocal-totient factor. -/
private theorem eventually_nonprincipal_le_log_power (n : ℕ) :
    ∀ᶠ X : ℝ in Filter.atTop, 4 * (1 + Real.log X) *
        (X * Real.exp (-(1 / 4194304 : ℝ) * Real.sqrt (Real.log X))) ≤ X / Real.log X ^ n := by
  let c : ℝ := 1 / 4194304
  have hu := Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop
  have he := Real.tendsto_exp_atTop.comp hu
  have hb := he.eventually (Analysis.eventually_mul_one_add_log_pow_lt_rpow
    (C := 4) (by norm_num only) (by norm_num only : 0 < c) (2 * (n + 1)))
  filter_upwards [hb, Filter.eventually_gt_atTop (1 : ℝ)] with X h hx
  let u := Real.sqrt (Real.log X)
  have hlog := Real.log_pos hx
  have hx₀ := zero_lt_one.trans hx
  change 4 * (1 + Real.log (Real.exp u)) ^ (2 * (n + 1)) < Real.exp u ^ c at h
  rw [Real.log_exp, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, mul_comm u] at h
  have hs : (1 + Real.log X) ≤ (1 + u) ^ 2 := by
    nlinarith only [Real.sq_sqrt hlog.le, Real.sqrt_nonneg (Real.log X)]
  have hm : 4 * (1 + Real.log X) * Real.log X ^ n ≤ Real.exp (c * u) := by
    calc
      _ ≤ 4 * (1 + Real.log X) * (1 + Real.log X) ^ n := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hlog.le (le_add_of_nonneg_left zero_le_one) n)
        (mul_nonneg (by norm_num only) (add_nonneg zero_le_one hlog.le))
      _ = 4 * (1 + Real.log X) ^ (n + 1) := by rw [mul_assoc, ← pow_succ']
      _ ≤ 4 * (1 + u) ^ (2 * (n + 1)) := by
        rw [pow_mul]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (add_nonneg zero_le_one hlog.le) hs _) (by norm_num only)
      _ ≤ _ := h.le
  change 4 * (1 + Real.log X) * (X * Real.exp (-c * u)) ≤ _
  apply (le_div_iff₀ (pow_pos hlog _)).mpr
  calc
    _ = (4 * (1 + Real.log X) * Real.log X ^ n) * (X * Real.exp (-c * u)) := by ring
    _ ≤ Real.exp (c * u) * (X * Real.exp (-c * u)) :=
      mul_le_mul_of_nonneg_right hm (mul_nonneg hx₀.le (Real.exp_pos _).le)
    _ = X := by
      rw [mul_left_comm, ← Real.exp_add, ← add_mul, add_neg_cancel, zero_mul, Real.exp_zero,
        mul_one]

/-- At the conductor cap `X^(2/5)`, the missing Euler factors cost at most
`X^(4/5) * log X`, which is absorbed by any fixed inverse logarithmic power. -/
private theorem eventually_euler_le_log_power (n : ℕ) :
    ∀ᶠ X : ℝ in Filter.atTop, X ^ (4 / 5 : ℝ) * Real.log X ≤ X / Real.log X ^ n := by
  have ha := Analysis.eventually_mul_one_add_log_pow_lt_rpow
    (C := 1) zero_le_one (by norm_num only : (0 : ℝ) < 1 / 5) (n + 1)
  filter_upwards [ha, Filter.eventually_gt_atTop (1 : ℝ)] with x ha' hx
  have hx₀ := zero_lt_one.trans hx
  have hlog := Real.log_pos hx
  have hb : Real.log x ^ (n + 1) ≤ x ^ (1 / 5 : ℝ) :=
    (pow_le_pow_left₀ hlog.le (le_add_of_nonneg_left zero_le_one) _).trans
      (by simpa only [one_mul] using ha'.le)
  apply (le_div_iff₀ (pow_pos hlog _)).mpr
  rw [mul_assoc, ← pow_succ']
  exact (mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg hx₀.le _)).trans_eq (by
    rw [← Real.rpow_add hx₀, show (4 / 5 : ℝ) + 1 / 5 = 1 by norm_num only, Real.rpow_one])

/-- For each natural `n` and sufficiently large natural `X`, sum the absolute
Mangoldt progression errors through moduli `Q ≤ X^(2/5)` outside the multiples
of the Landau–Page exception set. Each modulus may have its own reduced residue
class and endpoint in `[1,X]`. The sum is at most `C * X / log(X)^n` for a fixed `C`.
Use the unconditional principal error and absorb the other two mean contributions. -/
public theorem larsen_psi_distribution_log_power (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ X : ℕ in Filter.atTop,
      let T := larsenPageCutoff (X : ℝ)
      let E := DirichletLFunction.LogFreeDensity.exceptionalConductorsAtHeight T T
        (1 - (1 / 65536 : ℝ) / Real.log T)
      ∀ {Q : ℕ} (S : Finset ℕ),
        (Q : ℝ) ≤ (X : ℝ) ^ (2 / 5 : ℝ) →
        (∀ q ∈ S, 0 < q ∧ q ≤ Q ∧ ∀ e ∈ E, ¬e ∣ q) →
        ∀ (y : ℕ → ℝ) (a : ℕ → ℕ),
          (∀ q ∈ S, (1 ≤ y q ∧ y q ≤ X) ∧ (a q).Coprime q) →
          (∑ q ∈ S, |psiInProgression (y q) q (a q) - y q / (q.totient : ℝ)|) ≤
            C * (X : ℝ) / Real.log X ^ n := by
  obtain ⟨B, hB, hpsi⟩ := PrimeSums.exists_psi_uniform_log_power (n + 1)
  refine ⟨8 * B + 2, add_nonneg (mul_nonneg (by norm_num only) hB) (by norm_num only), ?_⟩
  have hcast : Filter.Tendsto (fun m : ℕ ↦ (m : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop
  have h := hpsi.and ((eventually_euler_le_log_power n).and
    ((eventually_nonprincipal_le_log_power n).and
      (Real.tendsto_log_atTop.eventually (Filter.eventually_ge_atTop (1 : ℝ)))))
  refine (larsen_progression_mean.and (hcast.eventually h)).mono ?_
  intro X ⟨hP, hψ, heul, hnp, hl⟩ T E Q S hQ hS y a hy
  let x : ℝ := X
  have hx : 1 < x := by
    by_contra hh
    have hn := Real.log_nonpos (Nat.cast_nonneg X) (le_of_not_gt hh)
    linarith only [hl, hn]
  have hl₀ := zero_lt_one.trans_le hl
  have hx₀ := zero_lt_one.trans hx
  have hlogQ : Real.log Q ≤ Real.log x := by
    by_cases h : Q = 0
    · simpa only [h, Nat.cast_zero, Real.log_zero] using hl₀.le
    · apply Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h))
      exact hQ.trans ((Real.rpow_le_rpow_of_exponent_le hx.le (by norm_num only :
        (2 / 5 : ℝ) ≤ 1)).trans_eq (Real.rpow_one _))
  have hm : (∑ q ∈ S, 1 / (q.totient : ℝ)) ≤ 8 * Real.log x := by
    refine (le_trans ?_ (Arithmetic.inv_totient_prefix_le Q)).trans ?_
    · apply Finset.sum_le_sum_of_subset_of_nonneg
      · exact fun q hq ↦ Finset.mem_Icc.mpr ⟨(hS q hq).1, (hS q hq).2.1⟩
      · exact fun _ _ _ ↦ one_div_nonneg.mpr (Nat.cast_nonneg _)
    · linarith only [hlogQ, hl]
  let A := B * x / Real.log x ^ (n + 1)
  have hA : 0 ≤ A := div_nonneg (mul_nonneg hB hx₀.le) (pow_nonneg hl₀.le _)
  have hprincipal : (∑ q ∈ S, ‖Arithmetic.characterMangoldtSum (y q)
      (1 : DirichletCharacter ℂ 1) - (y q : ℂ)‖ / (q.totient : ℝ)) ≤
        8 * B * x / Real.log x ^ n := by
    calc
      _ ≤ ∑ q ∈ S, A * (1 / (q.totient : ℝ)) := by
        refine Finset.sum_le_sum fun q hq ↦ ?_
        rw [principal_mangoldt_eq_psi, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
          mul_one_div]
        exact div_le_div_of_nonneg_right (hψ (y q) (hy q hq).1.1 (hy q hq).1.2) (Nat.cast_nonneg _)
      _ ≤ A * (8 * Real.log x) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left hm hA
      _ = _ := by
        dsimp only [A]
        rw [pow_succ, ← div_div]
        calc
          _ = 8 * (B * x / Real.log x ^ n / Real.log x * Real.log x) := by ring
          _ = _ := by rw [div_mul_cancel₀ _ hl₀.ne', ← mul_div_assoc]; ring
  have heuler : (Q : ℝ) ^ 2 * Real.log x ≤ x / Real.log x ^ n := by
    have he := pow_le_pow_left₀ (Nat.cast_nonneg Q) hQ 2
    have hp : (x ^ (2 / 5 : ℝ)) ^ 2 = x ^ (4 / 5 : ℝ) := by
      rw [← Real.rpow_ofNat, ← Real.rpow_mul hx₀.le]
      norm_num only
    change (Q : ℝ) ^ 2 ≤ (x ^ (2 / 5 : ℝ)) ^ 2 at he
    rw [hp] at he
    exact (mul_le_mul_of_nonneg_right he hl₀.le).trans heul
  have hnon : 4 * (1 + Real.log Q) *
      (x * Real.exp (-(1 / 4194304 : ℝ) * Real.sqrt (Real.log x))) ≤ x / Real.log x ^ n := by
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add_right hlogQ _)
      (by norm_num only)) (mul_nonneg hx₀.le (Real.exp_pos _).le)).trans hnp
  exact ((hP S hQ hS y a hy).trans
    (add_le_add (add_le_add hprincipal heuler) hnon)).trans_eq (by ring)

/-- Under the same modulus, residue and endpoint conditions, the prime-only
Chebyshev progression errors are at most `C * X / log(X)^n` in sum, for any fixed
natural `n` and sufficiently large `X`. Remove the higher prime powers, whose
total error is at most `18 * Q * sqrt X`. -/
public theorem larsen_theta_distribution_log_power (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ X : ℕ in Filter.atTop,
      let T := larsenPageCutoff (X : ℝ)
      let E := DirichletLFunction.LogFreeDensity.exceptionalConductorsAtHeight T T
        (1 - (1 / 65536 : ℝ) / Real.log T)
      ∀ {Q : ℕ} (S : Finset ℕ),
        (Q : ℝ) ≤ (X : ℝ) ^ (2 / 5 : ℝ) →
        (∀ q ∈ S, 0 < q ∧ q ≤ Q ∧ ∀ e ∈ E, ¬e ∣ q) →
        ∀ (y : ℕ → ℝ) (a : ℕ → ℕ),
          (∀ q ∈ S, (1 ≤ y q ∧ y q ≤ X) ∧ (a q).Coprime q) →
          (∑ q ∈ S, |thetaInProgressionReal (y q) q (a q) - y q / (q.totient : ℝ)|) ≤
            C * (X : ℝ) / Real.log X ^ n := by
  obtain ⟨C, hC, hp⟩ := larsen_psi_distribution_log_power n
  have hcast : Filter.Tendsto (fun m : ℕ ↦ (m : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop
  have hlog := hcast.eventually (Analysis.eventually_mul_one_add_log_pow_lt_rpow
    (C := 18) (by norm_num only) (by norm_num only : (0 : ℝ) < 1 / 10) n)
  refine ⟨C + 1, add_nonneg hC zero_le_one, (hp.and (hlog.and
    (Filter.eventually_gt_atTop (1 : ℕ)))).mono ?_⟩
  intro X ⟨hp, hlog, hX⟩ T E Q S hQ hS y a hy
  let x : ℝ := X
  have hx : 1 < x := Nat.one_lt_cast.mpr hX
  have hx₀ := zero_lt_one.trans hx
  have hl := Real.log_pos hx
  have hcard : S.card ≤ Q := by
    have hh : (Finset.Icc 1 Q).card = Q := by simpa only [Nat.add_sub_cancel] using Nat.card_Icc 1 Q
    rw [← hh]
    exact Finset.card_le_card fun q hq ↦ Finset.mem_Icc.mpr ⟨(hS q hq).1, (hS q hq).2.1⟩
  have hpow : 18 * Real.log x ^ n ≤ x ^ (1 / 10 : ℝ) :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl.le (le_add_of_nonneg_left zero_le_one) n)
      (by norm_num only)).trans hlog.le
  have hsmall : 18 * (Q : ℝ) * Real.sqrt x ≤ x / Real.log x ^ n := by
    have hb : 18 * (Q : ℝ) * Real.sqrt x ≤ 18 * x ^ (9 / 10 : ℝ) := by
      rw [mul_assoc, Real.sqrt_eq_rpow]
      apply mul_le_mul_of_nonneg_left _ (by norm_num only)
      refine (mul_le_mul_of_nonneg_right hQ (Real.rpow_nonneg hx₀.le _)).trans_eq ?_
      rw [← Real.rpow_add hx₀]
      norm_num only
    refine hb.trans ((le_div_iff₀ (pow_pos hl _)).mpr ?_)
    calc
      _ = x ^ (9 / 10 : ℝ) * (18 * Real.log x ^ n) := by ring
      _ ≤ x ^ (9 / 10 : ℝ) * x ^ (1 / 10 : ℝ) :=
        mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hx₀.le _)
      _ = x := by
        rw [← Real.rpow_add hx₀, show (9 / 10 : ℝ) + 1 / 10 = 1 by norm_num only, Real.rpow_one]
  have herr (q : ℕ) (hq : q ∈ S) :
      |thetaInProgressionReal (y q) q (a q) - y q / (q.totient : ℝ)| ≤
        |psiInProgression (y q) q (a q) - y q / (q.totient : ℝ)| + 18 * Real.sqrt x := by
    have hp := psi_sub_thetaInProgression_bounds (y q) q (a q) (hy q hq).1.1
    refine (abs_sub_le _ (psiInProgression (y q) q (a q)) _).trans ?_
    rw [abs_sub_comm (thetaInProgressionReal (y q) q (a q)), abs_of_nonneg hp.1,
      add_comm]
    exact add_le_add_right (hp.2.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
      (hy q hq).1.2) (by norm_num only))) _
  calc
    _ ≤ ∑ q ∈ S, (|psiInProgression (y q) q (a q) - y q / (q.totient : ℝ)| + 18 * Real.sqrt x) :=
      Finset.sum_le_sum herr
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      have hb := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard)
        (mul_nonneg (by norm_num only) (Real.sqrt_nonneg x))).trans_eq
          (show (Q : ℝ) * (18 * Real.sqrt x) = 18 * (Q : ℝ) * Real.sqrt x by ring)
      exact (add_le_add (hp S hQ hS y a hy) (hb.trans hsmall)).trans_eq (by ring)

end PseudoPrime.AnalyticNumberTheory.AGP
