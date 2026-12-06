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
private theorem run_false_0 :
    refinedPoleRun refinedPoleScale (refinedPoleRatio false)
      ⟨400301695710136056369839196330162063798, 400301695710136214489455457603858703707⟩
      0 (0) 1 =
      (⟨400282150206089250617774089182618716431, 400282150206089408733672871515862512206⟩,
        754651876) := by
  decide +kernel

/-- The checked interval is valid for this spline block. -/
public theorem block_false_0 (seed : refinedSplineSample 0 = 0) :
    PoleBlock false 0 1
      ⟨400301695710136056369839196330162063798, 400301695710136214489455457603858703707⟩
    ⟨400282150206089250617774089182618716431, 400282150206089408733672871515862512206⟩ ∧
      refinedSplineSample 1 = 754651876 :=
  refined_pole_run_checked (by decide) seed run_false_0

-- Kernel reduction traverses this block of rounded interval updates.
set_option maxRecDepth 4096 in
/-- Verify the rounded Horner computation for this local interval. -/
private theorem run_false_1 :
    refinedPoleCubicBlock refinedPoleScale (refinedPoleRatio false)
      ⟨405336959349999955924640509031704721451, 405336959350000114995443512479727843469⟩
      0 1 256 =
      ⟨400301695710136056369839196330162063798, 400301695710136214489455457603858703707⟩ := by
  decide +kernel

/-- The checked interval is valid for this spline block. -/
public theorem block_false_1 :
    PoleBlock false 1 256
      ⟨405336959349999955924640509031704721451, 405336959350000114995443512479727843469⟩
    ⟨400301695710136056369839196330162063798, 400301695710136214489455457603858703707⟩ := by
  unfold PoleBlock
  rw [← refined_pole_cubic_eq refinedPoleScale (refinedPoleRatio false)
      ⟨405336959349999955924640509031704721451, 405336959350000114995443512479727843469⟩
    (k := 0) (by decide) (by decide) (by decide +kernel) (by decide +kernel)]
  exact run_false_1

-- Kernel reduction traverses this block of rounded interval updates.
set_option maxRecDepth 4096 in
/-- Verify the rounded Horner computation for this local interval. -/
private theorem run_false_257 :
    refinedPoleCubicBlock refinedPoleScale (refinedPoleRatio false)
      ⟨407878223454594570072454378153474221222, 407878223454594729618453598653034042170⟩
      1 257 128 =
      ⟨405336959349999955924640509031704721451, 405336959350000114995443512479727843469⟩ := by
  decide +kernel

/-- The checked interval is valid for this spline block. -/
public theorem block_false_257 :
    PoleBlock false 257 128
      ⟨407878223454594570072454378153474221222, 407878223454594729618453598653034042170⟩
    ⟨405336959349999955924640509031704721451, 405336959350000114995443512479727843469⟩ := by
  unfold PoleBlock
  rw [← refined_pole_cubic_eq refinedPoleScale (refinedPoleRatio false)
      ⟨407878223454594570072454378153474221222, 407878223454594729618453598653034042170⟩
    (k := 1) (by decide) (by decide) (by decide +kernel) (by decide +kernel)]
  exact run_false_257

-- Kernel reduction traverses this block of rounded interval updates.
set_option maxRecDepth 4096 in
/-- Verify the rounded Horner computation for this local interval. -/
private theorem run_false_385 :
    refinedPoleCubicBlock refinedPoleScale (refinedPoleRatio false)
      ⟨410435411148210144073045942264122846312, 410435411148210304093947290694008956624⟩
      2 385 128 =
      ⟨407878223454594570072454378153474221222, 407878223454594729618453598653034042170⟩ := by
  decide +kernel

/-- The checked interval is valid for this spline block. -/
public theorem block_false_385 :
    PoleBlock false 385 128
      ⟨410435411148210144073045942264122846312, 410435411148210304093947290694008956624⟩
    ⟨407878223454594570072454378153474221222, 407878223454594729618453598653034042170⟩ := by
  unfold PoleBlock
  rw [← refined_pole_cubic_eq refinedPoleScale (refinedPoleRatio false)
      ⟨410435411148210144073045942264122846312, 410435411148210304093947290694008956624⟩
    (k := 2) (by decide) (by decide) (by decide +kernel) (by decide +kernel)]
  exact run_false_385

end PseudoPrime.PrimeTestBounds.MillerRabin.PoleCert
