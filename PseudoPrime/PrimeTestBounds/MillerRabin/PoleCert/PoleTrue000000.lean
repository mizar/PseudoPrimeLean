/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module
public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedPoleBlocks
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedPoleBlocks
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplinePoleCertificate
public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineSamples
/-! # Exact local Horner intervals for the spline pole -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin.PoleCert
deriving instance DecidableEq for Analysis.IntegerInterval

-- Kernel reduction traverses this block of rounded interval updates.
set_option maxRecDepth 4096 in
/-- Verify the rounded Horner computation for this local interval. -/
private theorem run_true_0 :
    refinedPoleRun refinedPoleScale (refinedPoleRatio true)
      ⟨201953460299939219303791931635024782987596, 201953460299939543860388244172199482681120⟩
      0 (0) 1 =
      (⟨201963321549494130979263315071988382765465, 201963321549494455553727039174395537449408⟩,
        754651876) := by
  decide +kernel

/-- The checked interval is valid for this spline block. -/
public theorem block_true_0 (seed : refinedSplineSample 0 = 0) :
    PoleBlock true 0 1
      ⟨201953460299939219303791931635024782987596, 201953460299939543860388244172199482681120⟩
    ⟨201963321549494130979263315071988382765465, 201963321549494455553727039174395537449408⟩ ∧
      refinedSplineSample 1 = 754651876 :=
  refined_pole_run_checked (by decide) seed run_true_0

-- Kernel reduction traverses this block of rounded interval updates.
set_option maxRecDepth 4096 in
/-- Verify the rounded Horner computation for this local interval. -/
private theorem run_true_1 :
    refinedPoleCubicBlock refinedPoleScale (refinedPoleRatio true)
      ⟨199444754212041715028302671672792511929641, 199444754212042035042638553086161567192941⟩
      0 1 256 =
      ⟨201953460299939219303791931635024782987596, 201953460299939543860388244172199482681120⟩ := by
  decide +kernel

/-- The checked interval is valid for this spline block. -/
public theorem block_true_1 :
    PoleBlock true 1 256
      ⟨199444754212041715028302671672792511929641, 199444754212042035042638553086161567192941⟩
    ⟨201953460299939219303791931635024782987596, 201953460299939543860388244172199482681120⟩ := by
  unfold PoleBlock
  rw [← refined_pole_cubic_eq refinedPoleScale (refinedPoleRatio true)
      ⟨199444754212041715028302671672792511929641, 199444754212042035042638553086161567192941⟩
    (k := 0) (by decide) (by decide) (by decide +kernel) (by decide +kernel)]
  exact run_true_1

-- Kernel reduction traverses this block of rounded interval updates.
set_option maxRecDepth 4096 in
/-- Verify the rounded Horner computation for this local interval. -/
private theorem run_true_257 :
    refinedPoleCubicBlock refinedPoleScale (refinedPoleRatio true)
      ⟨198202111775808367701155877309124972650485, 198202111775808685467953122604792479117034⟩
      1 257 128 =
      ⟨199444754212041715028302671672792511929641, 199444754212042035042638553086161567192941⟩ := by
  decide +kernel

/-- The checked interval is valid for this spline block. -/
public theorem block_true_257 :
    PoleBlock true 257 128
      ⟨198202111775808367701155877309124972650485, 198202111775808685467953122604792479117034⟩
    ⟨199444754212041715028302671672792511929641, 199444754212042035042638553086161567192941⟩ := by
  unfold PoleBlock
  rw [← refined_pole_cubic_eq refinedPoleScale (refinedPoleRatio true)
      ⟨198202111775808367701155877309124972650485, 198202111775808685467953122604792479117034⟩
    (k := 1) (by decide) (by decide) (by decide +kernel) (by decide +kernel)]
  exact run_true_257

-- Kernel reduction traverses this block of rounded interval updates.
set_option maxRecDepth 4096 in
/-- Verify the rounded Horner computation for this local interval. -/
private theorem run_true_385 :
    refinedPoleCubicBlock refinedPoleScale (refinedPoleRatio true)
      ⟨196967211625931316147184469651733322221634, 196967211625931631682026984382860061369903⟩
      2 385 128 =
      ⟨198202111775808367701155877309124972650485, 198202111775808685467953122604792479117034⟩ := by
  decide +kernel

/-- The checked interval is valid for this spline block. -/
public theorem block_true_385 :
    PoleBlock true 385 128
      ⟨196967211625931316147184469651733322221634, 196967211625931631682026984382860061369903⟩
    ⟨198202111775808367701155877309124972650485, 198202111775808685467953122604792479117034⟩ := by
  unfold PoleBlock
  rw [← refined_pole_cubic_eq refinedPoleScale (refinedPoleRatio true)
      ⟨196967211625931316147184469651733322221634, 196967211625931631682026984382860061369903⟩
    (k := 2) (by decide) (by decide) (by decide +kernel) (by decide +kernel)]
  exact run_true_385

end PseudoPrime.PrimeTestBounds.MillerRabin.PoleCert
