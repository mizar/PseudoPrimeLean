/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterGammaFirstNumerics
import PseudoPrime.Analysis.LogTaylorBounds

/-! # First Gamma corrections at cutoffs 56 through 96 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Certified exponential endpoints give a lower bound for the first Gamma correction.
The nonnegative fifth-moment bound and the interval estimate justify their product. -/
private theorem gamma_lower_of_bounds {a z b E F G : ℝ}
    (ha : 0 ≤ a) (haz : a ≤ z) (hzb : z ≤ b)
    (he : E ≤ Real.exp (-(1 / 2 : ℝ) * b)) (hf : Real.exp (-(29 / 50 : ℝ) * a) ≤ F)
    (hp : 0 ≤ Analysis.logPowerTailPoly (29 / 50 : ℝ) 5 a)
    (hm : 0 ≤ Analysis.logPowerTailPoly (29 / 50 : ℝ) 5 0 -
      F * Analysis.logPowerTailPoly (29 / 50 : ℝ) 5 a)
    (hG : G ≤ ((27 / 25 : ℝ) ^ 5 / 120 * E) *
      (Analysis.logPowerTailPoly (29 / 50 : ℝ) 5 0 -
        F * Analysis.logPowerTailPoly (29 / 50 : ℝ) 5 a)) :
    G ≤ quarterGammaFirstCorrection z := by
  have h := quarter_first_correction_interval ha haz hzb
  have hm' := sub_le_sub_left (mul_le_mul_of_nonneg_right hf hp)
    (Analysis.logPowerTailPoly (29 / 50 : ℝ) 5 0)
  have he' := mul_le_mul_of_nonneg_left he (by norm_num only :
    (0 : ℝ) ≤ (27 / 25 : ℝ) ^ 5 / 120)
  exact hG.trans ((mul_le_mul he' hm' hm (by positivity)).trans h)

/-- The first Gamma-pole correction at cutoff 56 is at least 0.2678. -/
public theorem uniform_gamma_lower56 :
    (2678 / 10000 : ℝ) ≤ quarterGammaFirstCorrection (Real.log 56 + 21 / 8) := by
  have hl := Analysis.rationalLogIntervalCheck_sound
    (show Analysis.rationalLogIntervalCheck 56 7 48 (4025351 / 1000000)
      (4025352 / 1000000) = true by decide +kernel)
  have hE := (Analysis.rationalLogIntervalCheck_sound
    (show Analysis.rationalLogIntervalCheck (100000000 / 3596617) 6 48 (415647 / 125000) 5 =
      true by decide +kernel)).1
  have hF := (Analysis.rationalLogIntervalCheck_sound
    (show Analysis.rationalLogIntervalCheck (100000000 / 2112701) 7 48 0 (192860179 / 50000000) =
      true by decide +kernel)).2
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at hl hE hF
  have he := Real.exp_le_exp.mpr (neg_le_neg hE)
  have hf := Real.exp_le_exp.mpr (neg_le_neg hF)
  rw [Real.exp_neg (Real.log (100000000 / 3596617)),
    Real.exp_log (by norm_num only : (0 : ℝ) < 100000000 / 3596617)] at he
  rw [Real.exp_neg (Real.log (100000000 / 2112701)),
    Real.exp_log (by norm_num only : (0 : ℝ) < 100000000 / 2112701)] at hf
  apply gamma_lower_of_bounds (a := 6650351 / 1000000) (b := 415647 / 62500)
    (E := 3596617 / 100000000) (F := 2112701 / 100000000)
    (by norm_num only) (by linarith only [hl.1]) (by linarith only [hl.2])
    (by norm_num only at he ⊢; exact he) (by norm_num only at hf ⊢; exact hf)
  all_goals norm_num only [Analysis.logPowerTailPoly]

/-- The first Gamma-pole correction at cutoff 59 is at least 0.2671. -/
public theorem uniform_gamma_lower59 :
    (2671 / 10000 : ℝ) ≤ quarterGammaFirstCorrection (Real.log 59 + 21 / 8) := by
  have hl := Analysis.rationalLogIntervalCheck_sound
    (show Analysis.rationalLogIntervalCheck 59 7 48 (4077537 / 1000000)
      (4077538 / 1000000) = true by decide +kernel)
  have hE := (Analysis.rationalLogIntervalCheck_sound
    (show Analysis.rationalLogIntervalCheck (20000000 / 700797) 6 48 (3351269 / 1000000) 5 =
      true by decide +kernel)).1
  have hF := (Analysis.rationalLogIntervalCheck_sound
    (show Analysis.rationalLogIntervalCheck (6250000 / 128107) 7 48 0 (194373573 / 50000000) =
      true by decide +kernel)).2
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at hl hE hF
  have he := Real.exp_le_exp.mpr (neg_le_neg hE)
  have hf := Real.exp_le_exp.mpr (neg_le_neg hF)
  rw [Real.exp_neg (Real.log (20000000 / 700797)),
    Real.exp_log (by norm_num only : (0 : ℝ) < 20000000 / 700797)] at he
  rw [Real.exp_neg (Real.log (6250000 / 128107)),
    Real.exp_log (by norm_num only : (0 : ℝ) < 6250000 / 128107)] at hf
  apply gamma_lower_of_bounds (a := 6702537 / 1000000) (b := 3351269 / 500000)
    (E := 3503985 / 100000000) (F := 2049712 / 100000000)
    (by norm_num only) (by linarith only [hl.1]) (by linarith only [hl.2])
    (by norm_num only at he ⊢; exact he) (by norm_num only at hf ⊢; exact hf)
  all_goals norm_num only [Analysis.logPowerTailPoly]

/-- The first Gamma-pole correction at cutoff 66 is at least 0.2653. -/
public theorem uniform_gamma_lower66 :
    (2653 / 10000 : ℝ) ≤ quarterGammaFirstCorrection (Real.log 66 + 21 / 8) := by
  have hl := Analysis.rationalLogIntervalCheck_sound
    (show Analysis.rationalLogIntervalCheck 66 7 48 (4189654 / 1000000)
      (4189655 / 1000000) = true by decide +kernel)
  have hE := (Analysis.rationalLogIntervalCheck_sound
    (show Analysis.rationalLogIntervalCheck (100000000 / 3312961) 6 48 (1362931 / 400000) 5 =
      true by decide +kernel)).1
  have hF := (Analysis.rationalLogIntervalCheck_sound
    (show Analysis.rationalLogIntervalCheck (20000000 / 384133) 7 48 0 (98812483 / 25000000) =
      true by decide +kernel)).2
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at hl hE hF
  have he := Real.exp_le_exp.mpr (neg_le_neg hE)
  have hf := Real.exp_le_exp.mpr (neg_le_neg hF)
  rw [Real.exp_neg (Real.log (100000000 / 3312961)),
    Real.exp_log (by norm_num only : (0 : ℝ) < 100000000 / 3312961)] at he
  rw [Real.exp_neg (Real.log (20000000 / 384133)),
    Real.exp_log (by norm_num only : (0 : ℝ) < 20000000 / 384133)] at hf
  apply gamma_lower_of_bounds (a := 3407327 / 500000) (b := 1362931 / 200000)
    (E := 3312961 / 100000000) (F := 1920665 / 100000000)
    (by norm_num only) (by linarith only [hl.1]) (by linarith only [hl.2])
    (by norm_num only at he ⊢; exact he) (by norm_num only at hf ⊢; exact hf)
  all_goals norm_num only [Analysis.logPowerTailPoly]

/-- The first Gamma-pole correction at cutoff 72 is at least 0.2636. -/
public theorem uniform_gamma_lower72 :
    (2636 / 10000 : ℝ) ≤ quarterGammaFirstCorrection (Real.log 72 + 21 / 8) := by
  have hl := Analysis.rationalLogIntervalCheck_sound
    (show Analysis.rationalLogIntervalCheck 72 7 48 (4276666 / 1000000)
      (4276667 / 1000000) = true by decide +kernel)
  have hE := (Analysis.rationalLogIntervalCheck_sound
    (show Analysis.rationalLogIntervalCheck (100000000 / 3171917) 6 48 (6901667 / 2000000) 5 =
      true by decide +kernel)).1
  have hF := (Analysis.rationalLogIntervalCheck_sound
    (show Analysis.rationalLogIntervalCheck (100000000 / 1826141) 7 48 0 (100074157 / 25000000) =
      true by decide +kernel)).2
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at hl hE hF
  have he := Real.exp_le_exp.mpr (neg_le_neg hE)
  have hf := Real.exp_le_exp.mpr (neg_le_neg hF)
  rw [Real.exp_neg (Real.log (100000000 / 3171917)),
    Real.exp_log (by norm_num only : (0 : ℝ) < 100000000 / 3171917)] at he
  rw [Real.exp_neg (Real.log (100000000 / 1826141)),
    Real.exp_log (by norm_num only : (0 : ℝ) < 100000000 / 1826141)] at hf
  apply gamma_lower_of_bounds (a := 3450833 / 500000) (b := 6901667 / 1000000)
    (E := 3171917 / 100000000) (F := 1826141 / 100000000)
    (by norm_num only) (by linarith only [hl.1]) (by linarith only [hl.2])
    (by norm_num only at he ⊢; exact he) (by norm_num only at hf ⊢; exact hf)
  all_goals norm_num only [Analysis.logPowerTailPoly]

/-- The first Gamma-pole correction at cutoff 82 is at least 0.2606. -/
public theorem uniform_gamma_lower82 :
    (2606 / 10000 : ℝ) ≤ quarterGammaFirstCorrection (Real.log 82 + 21 / 8) := by
  have hl := Analysis.rationalLogIntervalCheck_sound
    (show Analysis.rationalLogIntervalCheck 82 7 48 (4406719 / 1000000)
      (4406720 / 1000000) = true by decide +kernel)
  have hE := (Analysis.rationalLogIntervalCheck_sound
    (show Analysis.rationalLogIntervalCheck (50000000 / 1486111) 6 48 (175793 / 50000) 5 =
      true by decide +kernel)).1
  have hF := (Analysis.rationalLogIntervalCheck_sound
    (show Analysis.rationalLogIntervalCheck (5000000 / 84673) 7 48 0 (203919851 / 50000000) =
      true by decide +kernel)).2
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at hl hE hF
  have he := Real.exp_le_exp.mpr (neg_le_neg hE)
  have hf := Real.exp_le_exp.mpr (neg_le_neg hF)
  rw [Real.exp_neg (Real.log (50000000 / 1486111)),
    Real.exp_log (by norm_num only : (0 : ℝ) < 50000000 / 1486111)] at he
  rw [Real.exp_neg (Real.log (5000000 / 84673)),
    Real.exp_log (by norm_num only : (0 : ℝ) < 5000000 / 84673)] at hf
  apply gamma_lower_of_bounds (a := 7031719 / 1000000) (b := 175793 / 25000)
    (E := 2972222 / 100000000) (F := 1693460 / 100000000)
    (by norm_num only) (by linarith only [hl.1]) (by linarith only [hl.2])
    (by norm_num only at he ⊢; exact he) (by norm_num only at hf ⊢; exact hf)
  all_goals norm_num only [Analysis.logPowerTailPoly]

/-- The first Gamma-pole correction at cutoff 96 is at least 0.2565. -/
public theorem uniform_gamma_lower96 :
    (2565 / 10000 : ℝ) ≤ quarterGammaFirstCorrection (Real.log 96 + 21 / 8) := by
  have hl := Analysis.rationalLogIntervalCheck_sound
    (show Analysis.rationalLogIntervalCheck 96 7 48 (4564348 / 1000000)
      (4564349 / 1000000) = true by decide +kernel)
  have hE := (Analysis.rationalLogIntervalCheck_sound
    (show Analysis.rationalLogIntervalCheck (100000000 / 2746961) 6 48 (7189349 / 2000000) 5 =
      true by decide +kernel)).1
  have hF := (Analysis.rationalLogIntervalCheck_sound
    (show Analysis.rationalLogIntervalCheck (100000000 / 1545503) 7 48 0 (52122773 / 12500000) =
      true by decide +kernel)).2
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at hl hE hF
  have he := Real.exp_le_exp.mpr (neg_le_neg hE)
  have hf := Real.exp_le_exp.mpr (neg_le_neg hF)
  rw [Real.exp_neg (Real.log (100000000 / 2746961)),
    Real.exp_log (by norm_num only : (0 : ℝ) < 100000000 / 2746961)] at he
  rw [Real.exp_neg (Real.log (100000000 / 1545503)),
    Real.exp_log (by norm_num only : (0 : ℝ) < 100000000 / 1545503)] at hf
  apply gamma_lower_of_bounds (a := 1797337 / 250000) (b := 7189349 / 1000000)
    (E := 2746961 / 100000000) (F := 1545503 / 100000000)
    (by norm_num only) (by linarith only [hl.1]) (by linarith only [hl.2])
    (by norm_num only at he ⊢; exact he) (by norm_num only at hf ⊢; exact hf)
  all_goals norm_num only [Analysis.logPowerTailPoly]

/-- The first Gamma-pole correction at cutoff 97 is at least 0.2562. -/
public theorem uniform_gamma_lower97 :
    (2562 / 10000 : ℝ) ≤ quarterGammaFirstCorrection (Real.log 97 + 21 / 8) := by
  have hl := Analysis.rationalLogIntervalCheck_sound
    (show Analysis.rationalLogIntervalCheck 97 7 48 (4574710 / 1000000)
      (4574711 / 1000000) = true by decide +kernel)
  have hE := (Analysis.rationalLogIntervalCheck_sound
    (show Analysis.rationalLogIntervalCheck (100000000 / 2732767) 6 48 (7199711 / 2000000) 5 =
      true by decide +kernel)).1
  have hF := (Analysis.rationalLogIntervalCheck_sound
    (show Analysis.rationalLogIntervalCheck (100000000 / 1536241) 7 48 0 (20879159 / 5000000) =
      true by decide +kernel)).2
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at hl hE hF
  have he := Real.exp_le_exp.mpr (neg_le_neg hE)
  have hf := Real.exp_le_exp.mpr (neg_le_neg hF)
  rw [Real.exp_neg (Real.log (100000000 / 2732767)),
    Real.exp_log (by norm_num only : (0 : ℝ) < 100000000 / 2732767)] at he
  rw [Real.exp_neg (Real.log (100000000 / 1536241)),
    Real.exp_log (by norm_num only : (0 : ℝ) < 100000000 / 1536241)] at hf
  apply gamma_lower_of_bounds (a := 719971 / 100000) (b := 7199711 / 1000000)
    (E := 2732767 / 100000000) (F := 1536241 / 100000000)
    (by norm_num only) (by linarith only [hl.1]) (by linarith only [hl.2])
    (by norm_num only at he ⊢; exact he) (by norm_num only at hf ⊢; exact hf)
  all_goals norm_num only [Analysis.logPowerTailPoly]

/-- The first Gamma-pole correction at cutoff 109 is at least 0.2527. -/
public theorem uniform_gamma_lower109 :
    (2527 / 10000 : ℝ) ≤ quarterGammaFirstCorrection (Real.log 109 + 21 / 8) := by
  have hl := Analysis.rationalLogIntervalCheck_sound
    (show Analysis.rationalLogIntervalCheck 109 7 48 (4691347 / 1000000)
      (4691348 / 1000000) = true by decide +kernel)
  have hE := (Analysis.rationalLogIntervalCheck_sound
    (show Analysis.rationalLogIntervalCheck (50000000 / 1288977) 6 48 (1829087 / 500000) 5 =
      true by decide +kernel)).1
  have hF := (Analysis.rationalLogIntervalCheck_sound
    (show Analysis.rationalLogIntervalCheck (100000000 / 1435753) 7 48 0 (212174063 / 50000000) =
      true by decide +kernel)).2
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at hl hE hF
  have he := Real.exp_le_exp.mpr (neg_le_neg hE)
  have hf := Real.exp_le_exp.mpr (neg_le_neg hF)
  rw [Real.exp_neg (Real.log (50000000 / 1288977)),
    Real.exp_log (by norm_num only : (0 : ℝ) < 50000000 / 1288977)] at he
  rw [Real.exp_neg (Real.log (100000000 / 1435753)),
    Real.exp_log (by norm_num only : (0 : ℝ) < 100000000 / 1435753)] at hf
  apply gamma_lower_of_bounds (a := 7316347 / 1000000) (b := 7316348 / 1000000)
    (E := 2577954 / 100000000) (F := 1435753 / 100000000)
    (by norm_num only) (by linarith only [hl.1]) (by linarith only [hl.2])
    (by norm_num only at he ⊢; exact he) (by norm_num only at hf ⊢; exact hf)
  all_goals norm_num only [Analysis.logPowerTailPoly]

/-- The first Gamma-pole correction at cutoff 136 is at least 0.2452. -/
public theorem uniform_gamma_lower136 :
    (2452 / 10000 : ℝ) ≤ quarterGammaFirstCorrection (Real.log 136 + 21 / 8) := by
  have hl := Analysis.rationalLogIntervalCheck_sound
    (show Analysis.rationalLogIntervalCheck 136 7 48 (4912654 / 1000000)
      (4912655 / 1000000) = true by decide +kernel)
  have hE := (Analysis.rationalLogIntervalCheck_sound
    (show Analysis.rationalLogIntervalCheck (100000000 / 2307909) 6 48 (1507531 / 400000) 5 =
      true by decide +kernel)).1
  have hF := (Analysis.rationalLogIntervalCheck_sound
    (show Analysis.rationalLogIntervalCheck (100000000 / 1262801) 7 48 0 (109295983 / 25000000) =
      true by decide +kernel)).2
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at hl hE hF
  have he := Real.exp_le_exp.mpr (neg_le_neg hE)
  have hf := Real.exp_le_exp.mpr (neg_le_neg hF)
  rw [Real.exp_neg (Real.log (100000000 / 2307909)),
    Real.exp_log (by norm_num only : (0 : ℝ) < 100000000 / 2307909)] at he
  rw [Real.exp_neg (Real.log (100000000 / 1262801)),
    Real.exp_log (by norm_num only : (0 : ℝ) < 100000000 / 1262801)] at hf
  apply gamma_lower_of_bounds (a := 3768827 / 500000) (b := 1507531 / 200000)
    (E := 2307909 / 100000000) (F := 1262801 / 100000000)
    (by norm_num only) (by linarith only [hl.1]) (by linarith only [hl.2])
    (by norm_num only at he ⊢; exact he) (by norm_num only at hf ⊢; exact hf)
  all_goals norm_num only [Analysis.logPowerTailPoly]

/-- The first Gamma-pole correction at cutoff 141 is at least 0.2439. -/
public theorem uniform_gamma_lower141 :
    (2439 / 10000 : ℝ) ≤ quarterGammaFirstCorrection (Real.log 141 + 21 / 8) := by
  have hl := Analysis.rationalLogIntervalCheck_sound
    (show Analysis.rationalLogIntervalCheck 141 7 48 (4948759 / 1000000)
      (4948760 / 1000000) = true by decide +kernel)
  have hE := (Analysis.rationalLogIntervalCheck_sound
    (show Analysis.rationalLogIntervalCheck (5000000 / 113331) 6 48 (11834 / 3125) 5 =
      true by decide +kernel)).1
  have hF := (Analysis.rationalLogIntervalCheck_sound
    (show Analysis.rationalLogIntervalCheck (12500000 / 154579) 7 48 0 (219639011 / 50000000) =
      true by decide +kernel)).2
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at hl hE hF
  have he := Real.exp_le_exp.mpr (neg_le_neg hE)
  have hf := Real.exp_le_exp.mpr (neg_le_neg hF)
  rw [Real.exp_neg (Real.log (5000000 / 113331)),
    Real.exp_log (by norm_num only : (0 : ℝ) < 5000000 / 113331)] at he
  rw [Real.exp_neg (Real.log (12500000 / 154579)),
    Real.exp_log (by norm_num only : (0 : ℝ) < 12500000 / 154579)] at hf
  apply gamma_lower_of_bounds (a := 7573759 / 1000000) (b := 23668 / 3125)
    (E := 2266620 / 100000000) (F := 1236632 / 100000000)
    (by norm_num only) (by linarith only [hl.1]) (by linarith only [hl.2])
    (by norm_num only at he ⊢; exact he) (by norm_num only at hf ⊢; exact hf)
  all_goals norm_num only [Analysis.logPowerTailPoly]

/-- The first Gamma-pole correction at cutoff 184 is at least 0.2336. -/
public theorem uniform_gamma_lower184 :
    (2336 / 10000 : ℝ) ≤ quarterGammaFirstCorrection (Real.log 184 + 21 / 8) := by
  have hl := Analysis.rationalLogIntervalCheck_sound
    (show Analysis.rationalLogIntervalCheck 184 8 48 (5214935 / 1000000)
      (5214936 / 1000000) = true by decide +kernel)
  have hE := (Analysis.rationalLogIntervalCheck_sound
    (show Analysis.rationalLogIntervalCheck (100000000 / 1984171) 6 48 (122499 / 31250) 5 =
      true by decide +kernel)).1
  have hF := (Analysis.rationalLogIntervalCheck_sound
    (show Analysis.rationalLogIntervalCheck (4000000 / 42389) 7 48 0 (45471623 / 10000000) =
      true by decide +kernel)).2
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at hl hE hF
  have he := Real.exp_le_exp.mpr (neg_le_neg hE)
  have hf := Real.exp_le_exp.mpr (neg_le_neg hF)
  rw [Real.exp_neg (Real.log (100000000 / 1984171)),
    Real.exp_log (by norm_num only : (0 : ℝ) < 100000000 / 1984171)] at he
  rw [Real.exp_neg (Real.log (4000000 / 42389)),
    Real.exp_log (by norm_num only : (0 : ℝ) < 4000000 / 42389)] at hf
  apply gamma_lower_of_bounds (a := 1567987 / 200000) (b := 122499 / 15625)
    (E := 1984171 / 100000000) (F := 1059725 / 100000000)
    (by norm_num only) (by linarith only [hl.1]) (by linarith only [hl.2])
    (by norm_num only at he ⊢; exact he) (by norm_num only at hf ⊢; exact hf)
  all_goals norm_num only [Analysis.logPowerTailPoly]

end PseudoPrime.PrimeTestBounds.MillerRabin
