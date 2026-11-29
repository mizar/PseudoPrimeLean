/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

import PseudoPrime.Analysis.LogTaylorBounds
import PseudoPrime.AnalyticNumberTheory.Arithmetic.TruncatedEulerCertificates3
public import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterFiniteCell

/-! # Endpoint certificates for square recovery -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- A box for radii in [a, b]. Its fields bound the log at the right endpoint
and the three decreasing powers at the left endpoint. The box supplies
reflected, moment, and Euler bounds throughout its interval. -/
public structure SquareRadiusBox (a b L P Q V : ℝ) : Prop where
  log_le : Real.log (b ^ 2) ≤ L
  pow27_le : (a ^ 2) ^ (-(27 / 25 : ℝ)) ≤ P
  pow29_le : (a ^ 2) ^ (-(29 / 50 : ℝ)) ≤ Q
  pow83_le : (a ^ 2) ^ (-(83 / 100 : ℝ)) ≤ V

/-- The endpoint inequalities bound the three analytic costs on the whole box. -/
public theorem SquareRadiusBox.costs {a b L P Q V r : ℝ} (h : SquareRadiusBox a b L P Q V)
    (ha : 1 ≤ a) (hr : r ∈ Set.Icc a b) :
    let c := (27 / 25 : ℝ) ^ 5 / 120 * (58721 / 1000000) * P
    let z := 21 / 8 + L
    quarterReflectedScale r ≤ c * z ^ 5 ∧
      quarterMomentScale r ≤ c * quarterMomentPolynomial z ∧
      quarterEulerClosedTailCap (r ^ 2) ≤ quarterEulerClosedUpper L Q V := by
  have ha0 : 0 < a := by linarith only [ha]
  have hr1 : 1 ≤ r := ha.trans hr.1
  have hmin : a ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (by linarith only [ha]) hr.1 2
  have hmax : r ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ (by linarith only [hr1]) hr.2 2
  have hlogr := (Real.log_le_log (sq_pos_of_pos (by linarith only [hr1])) hmax).trans h.log_le
  have hp :=
    (Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos ha0) hmin
          (by norm_num only : (-(27 / 25 : ℝ)) ≤ 0)).trans
      h.pow27_le
  have hq :=
    (Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos ha0) hmin
          (by norm_num only : (-(29 / 50 : ℝ)) ≤ 0)).trans
      h.pow29_le
  have hv :=
    (Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos ha0) hmin
          (by norm_num only : (-(83 / 100 : ℝ)) ≤ 0)).trans
      h.pow83_le
  have hq0 : 0 ≤ Q := (Real.rpow_nonneg (sq_nonneg r) _).trans hq
  have hv0 : 0 ≤ V := (Real.rpow_nonneg (sq_nonneg r) _).trans hv
  have hru := quarter_finite_reflected_upper hr1 hlogr hp
  have hju :=
    quarter_euler_closed_upper (show (1 : ℝ) ≤ r ^ 2 by nlinarith only [hr1]) hlogr hq0 hv0 hq hv
  exact ⟨hru.1, hru.2, hju⟩

/-- The checked endpoint inputs for square recovery on [266, 268]. -/
public theorem square_box_266 :
    SquareRadiusBox 266 268 (1118199 / 100000) (57845 / 10000000000) (15386412 / 10000000000)
      (943403 / 10000000000) := by
  constructor
  · have h :=
      (Analysis.rationalLogIntervalCheck_sound (N := 71824) (j := 16) (n := 32) (lo := 0) (hi :=
          (1118199 / 100000)) (by decide +kernel)).2
    norm_num only [Rat.cast_div, Rat.cast_ofNat] at h ⊢
    exact h
  · have h :=
      (AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck_sound (b := 70756) (p := 27) (d :=
          25) (lo := 0) (hi := (57845 / 10000000000)) (by decide +kernel)).2
    norm_num only [Rat.cast_div, Rat.cast_ofNat] at h ⊢
    exact h
  · have h :=
      (AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck_sound (b := 70756) (p := 29) (d :=
          50) (lo := 0) (hi := (15386412 / 10000000000)) (by decide +kernel)).2
    norm_num only [Rat.cast_div, Rat.cast_ofNat] at h ⊢
    exact h
  · have h :=
      (AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck_sound (b := 70756) (p := 83) (d :=
          100) (lo := 0) (hi := (943403 / 10000000000)) (by decide +kernel)).2
    norm_num only [Rat.cast_div, Rat.cast_ofNat] at h ⊢
    exact h

/-- The checked endpoint inputs for square recovery on [268, 270]. -/
public theorem square_box_268 :
    SquareRadiusBox 268 270 (1119686 / 100000) (56917 / 10000000000) (15253295 / 10000000000)
      (931745 / 10000000000) := by
  constructor
  · have h :=
      (Analysis.rationalLogIntervalCheck_sound (N := 72900) (j := 16) (n := 32) (lo := 0) (hi :=
          (1119686 / 100000)) (by decide +kernel)).2
    norm_num only [Rat.cast_div, Rat.cast_ofNat] at h ⊢
    exact h
  · have h :=
      (AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck_sound (b := 71824) (p := 27) (d :=
          25) (lo := 0) (hi := (56917 / 10000000000)) (by decide +kernel)).2
    norm_num only [Rat.cast_div, Rat.cast_ofNat] at h ⊢
    exact h
  · have h :=
      (AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck_sound (b := 71824) (p := 29) (d :=
          50) (lo := 0) (hi := (15253295 / 10000000000)) (by decide +kernel)).2
    norm_num only [Rat.cast_div, Rat.cast_ofNat] at h ⊢
    exact h
  · have h :=
      (AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck_sound (b := 71824) (p := 83) (d :=
          100) (lo := 0) (hi := (931745 / 10000000000)) (by decide +kernel)).2
    norm_num only [Rat.cast_div, Rat.cast_ofNat] at h ⊢
    exact h

/-- The checked endpoint inputs for square recovery on [270, 274]. -/
public theorem square_box_270 :
    SquareRadiusBox 270 274 (1122627 / 100000) (56010 / 10000000000) (15122308 / 10000000000)
      (920316 / 10000000000) := by
  constructor
  · have h :=
      (Analysis.rationalLogIntervalCheck_sound (N := 75076) (j := 16) (n := 32) (lo := 0) (hi :=
          (1122627 / 100000)) (by decide +kernel)).2
    norm_num only [Rat.cast_div, Rat.cast_ofNat] at h ⊢
    exact h
  · have h :=
      (AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck_sound (b := 72900) (p := 27) (d :=
          25) (lo := 0) (hi := (56010 / 10000000000)) (by decide +kernel)).2
    norm_num only [Rat.cast_div, Rat.cast_ofNat] at h ⊢
    exact h
  · have h :=
      (AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck_sound (b := 72900) (p := 29) (d :=
          50) (lo := 0) (hi := (15122308 / 10000000000)) (by decide +kernel)).2
    norm_num only [Rat.cast_div, Rat.cast_ofNat] at h ⊢
    exact h
  · have h :=
      (AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck_sound (b := 72900) (p := 83) (d :=
          100) (lo := 0) (hi := (920316 / 10000000000)) (by decide +kernel)).2
    norm_num only [Rat.cast_div, Rat.cast_ofNat] at h ⊢
    exact h

/-- The checked endpoint inputs for square recovery on [274, 276]. -/
public theorem square_box_274 :
    SquareRadiusBox 274 276 (1124082 / 100000) (54259 / 10000000000) (14866522 / 10000000000)
      (898121 / 10000000000) := by
  constructor
  · have h :=
      (Analysis.rationalLogIntervalCheck_sound (N := 76176) (j := 16) (n := 32) (lo := 0) (hi :=
          (1124082 / 100000)) (by decide +kernel)).2
    norm_num only [Rat.cast_div, Rat.cast_ofNat] at h ⊢
    exact h
  · have h :=
      (AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck_sound (b := 75076) (p := 27) (d :=
          25) (lo := 0) (hi := (54259 / 10000000000)) (by decide +kernel)).2
    norm_num only [Rat.cast_div, Rat.cast_ofNat] at h ⊢
    exact h
  · have h :=
      (AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck_sound (b := 75076) (p := 29) (d :=
          50) (lo := 0) (hi := (14866522 / 10000000000)) (by decide +kernel)).2
    norm_num only [Rat.cast_div, Rat.cast_ofNat] at h ⊢
    exact h
  · have h :=
      (AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck_sound (b := 75076) (p := 83) (d :=
          100) (lo := 0) (hi := (898121 / 10000000000)) (by decide +kernel)).2
    norm_num only [Rat.cast_div, Rat.cast_ofNat] at h ⊢
    exact h

/-- The checked endpoint inputs for square recovery on [276, 277]. -/
public theorem square_box_276 :
    SquareRadiusBox 276 277 (1124805 / 100000) (53413 / 10000000000) (14741630 / 10000000000)
      (887343 / 10000000000) := by
  constructor
  · have h :=
      (Analysis.rationalLogIntervalCheck_sound (N := 76729) (j := 16) (n := 32) (lo := 0) (hi :=
          (1124805 / 100000)) (by decide +kernel)).2
    norm_num only [Rat.cast_div, Rat.cast_ofNat] at h ⊢
    exact h
  · have h :=
      (AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck_sound (b := 76176) (p := 27) (d :=
          25) (lo := 0) (hi := (53413 / 10000000000)) (by decide +kernel)).2
    norm_num only [Rat.cast_div, Rat.cast_ofNat] at h ⊢
    exact h
  · have h :=
      (AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck_sound (b := 76176) (p := 29) (d :=
          50) (lo := 0) (hi := (14741630 / 10000000000)) (by decide +kernel)).2
    norm_num only [Rat.cast_div, Rat.cast_ofNat] at h ⊢
    exact h
  · have h :=
      (AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck_sound (b := 76176) (p := 83) (d :=
          100) (lo := 0) (hi := (887343 / 10000000000)) (by decide +kernel)).2
    norm_num only [Rat.cast_div, Rat.cast_ofNat] at h ⊢
    exact h

/-- The checked endpoint inputs for square recovery on [277, 278]. -/
public theorem square_box_277 :
    SquareRadiusBox 277 278 (1125526 / 100000) (52998 / 10000000000) (14679914 / 10000000000)
      (882032 / 10000000000) := by
  constructor
  · have h :=
      (Analysis.rationalLogIntervalCheck_sound (N := 77284) (j := 16) (n := 32) (lo := 0) (hi :=
          (1125526 / 100000)) (by decide +kernel)).2
    norm_num only [Rat.cast_div, Rat.cast_ofNat] at h ⊢
    exact h
  · have h :=
      (AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck_sound (b := 76729) (p := 27) (d :=
          25) (lo := 0) (hi := (52998 / 10000000000)) (by decide +kernel)).2
    norm_num only [Rat.cast_div, Rat.cast_ofNat] at h ⊢
    exact h
  · have h :=
      (AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck_sound (b := 76729) (p := 29) (d :=
          50) (lo := 0) (hi := (14679914 / 10000000000)) (by decide +kernel)).2
    norm_num only [Rat.cast_div, Rat.cast_ofNat] at h ⊢
    exact h
  · have h :=
      (AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck_sound (b := 76729) (p := 83) (d :=
          100) (lo := 0) (hi := (882032 / 10000000000)) (by decide +kernel)).2
    norm_num only [Rat.cast_div, Rat.cast_ofNat] at h ⊢
    exact h

/-- The checked endpoint inputs for square recovery on [256, 260]. -/
public theorem square_box_256 :
    SquareRadiusBox 256 260 (1112137 / 100000) (62836 / 10000000000) (16085763 / 10000000000)
      (1005361 / 10000000000) := by
  constructor
  · have h :=
      (Analysis.rationalLogIntervalCheck_sound (N := 67600) (j := 16) (n := 32) (lo := 0) (hi :=
          1112137 / 100000) (by decide +kernel)).2
    norm_num only [Rat.cast_div, Rat.cast_ofNat] at h ⊢
    exact h
  · have h :=
      (AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck_sound (b := 65536) (p := 27) (d :=
          25) (lo := 0) (hi := 62836 / 10000000000) (by decide +kernel)).2
    norm_num only [Rat.cast_div, Rat.cast_ofNat] at h ⊢
    exact h
  · have h :=
      (AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck_sound (b := 65536) (p := 29) (d :=
          50) (lo := 0) (hi := 16085763 / 10000000000) (by decide +kernel)).2
    norm_num only [Rat.cast_div, Rat.cast_ofNat] at h ⊢
    exact h
  · have h :=
      (AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck_sound (b := 65536) (p := 83) (d :=
          100) (lo := 0) (hi := 1005361 / 10000000000) (by decide +kernel)).2
    norm_num only [Rat.cast_div, Rat.cast_ofNat] at h ⊢
    exact h

/-- The checked endpoint inputs for square recovery on [260, 263]. -/
public theorem square_box_260 :
    SquareRadiusBox 260 263 (1114431 / 100000) (60766 / 10000000000) (15799048 / 10000000000)
      (979816 / 10000000000) := by
  constructor
  · have h :=
      (Analysis.rationalLogIntervalCheck_sound (N := 69169) (j := 16) (n := 32) (lo := 0) (hi :=
          1114431 / 100000) (by decide +kernel)).2
    norm_num only [Rat.cast_div, Rat.cast_ofNat] at h ⊢
    exact h
  · have h :=
      (AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck_sound (b := 67600) (p := 27) (d :=
          25) (lo := 0) (hi := 60766 / 10000000000) (by decide +kernel)).2
    norm_num only [Rat.cast_div, Rat.cast_ofNat] at h ⊢
    exact h
  · have h :=
      (AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck_sound (b := 67600) (p := 29) (d :=
          50) (lo := 0) (hi := 15799048 / 10000000000) (by decide +kernel)).2
    norm_num only [Rat.cast_div, Rat.cast_ofNat] at h ⊢
    exact h
  · have h :=
      (AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck_sound (b := 67600) (p := 83) (d :=
          100) (lo := 0) (hi := 979816 / 10000000000) (by decide +kernel)).2
    norm_num only [Rat.cast_div, Rat.cast_ofNat] at h ⊢
    exact h

/-- The checked endpoint inputs for square recovery on [263, 266]. -/
public theorem square_box_263 :
    SquareRadiusBox 263 266 (1116700 / 100000) (59279 / 10000000000) (15590188 / 10000000000)
      (961333 / 10000000000) := by
  constructor
  · have h :=
      (Analysis.rationalLogIntervalCheck_sound (N := 70756) (j := 16) (n := 32) (lo := 0) (hi :=
          1116700 / 100000) (by decide +kernel)).2
    norm_num only [Rat.cast_div, Rat.cast_ofNat] at h ⊢
    exact h
  · have h :=
      (AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck_sound (b := 69169) (p := 27) (d :=
          25) (lo := 0) (hi := 59279 / 10000000000) (by decide +kernel)).2
    norm_num only [Rat.cast_div, Rat.cast_ofNat] at h ⊢
    exact h
  · have h :=
      (AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck_sound (b := 69169) (p := 29) (d :=
          50) (lo := 0) (hi := 15590188 / 10000000000) (by decide +kernel)).2
    norm_num only [Rat.cast_div, Rat.cast_ofNat] at h ⊢
    exact h
  · have h :=
      (AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck_sound (b := 69169) (p := 83) (d :=
          100) (lo := 0) (hi := 961333 / 10000000000) (by decide +kernel)).2
    norm_num only [Rat.cast_div, Rat.cast_ofNat] at h ⊢
    exact h

end PseudoPrime.PrimeTestBounds.MillerRabin
