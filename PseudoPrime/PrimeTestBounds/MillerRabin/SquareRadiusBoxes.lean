/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.Arithmetic.TruncatedEulerCertificates3
import PseudoPrime.Analysis.LogTaylorBounds

/-! # Endpoint certificates for square recovery -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- A box for radii in [a, b]. Its fields bound the log at the right endpoint
and the three decreasing powers at the left endpoint. The box supplies
reflected, moment, and Euler bounds throughout its interval. -/
public structure PowerBox (a b L P Q V : ℝ) : Prop where
  log_le : Real.log (b ^ 2) ≤ L
  pow27_le : (a ^ 2) ^ (-(27 / 25 : ℝ)) ≤ P
  pow29_le : (a ^ 2) ^ (-(29 / 50 : ℝ)) ≤ Q
  pow83_le : (a ^ 2) ^ (-(83 / 100 : ℝ)) ≤ V

/-- The checked endpoint inputs for square recovery on [266, 268]. -/
public theorem square_box_266 :
    PowerBox 266 268 (1118199 / 100000) (57845 / 10000000000) (15386412 / 10000000000)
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
    PowerBox 268 270 (1119686 / 100000) (56917 / 10000000000) (15253295 / 10000000000)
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
    PowerBox 270 274 (1122627 / 100000) (56010 / 10000000000) (15122308 / 10000000000)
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
    PowerBox 274 276 (1124082 / 100000) (54259 / 10000000000) (14866522 / 10000000000)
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
    PowerBox 276 277 (1124805 / 100000) (53413 / 10000000000) (14741630 / 10000000000)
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
    PowerBox 277 278 (1125526 / 100000) (52998 / 10000000000) (14679914 / 10000000000)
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

end PseudoPrime.PrimeTestBounds.MillerRabin
