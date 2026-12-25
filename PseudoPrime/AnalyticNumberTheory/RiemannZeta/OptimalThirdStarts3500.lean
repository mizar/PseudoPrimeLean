/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalThirdStartTest
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalThirdStartTest
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalThirdChirpData
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalCenters

/-! # Initial column checks from index 3000 to 3499 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Limit the number of simultaneous kernel reductions of rational expressions.
set_option Elab.async false

/-- Check the 20 columns starting at index 3000. -/
private theorem group3000 : (List.range 20).all (fun i ↦ thirdStartTest (3000 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 3020. -/
private theorem group3020 : (List.range 20).all (fun i ↦ thirdStartTest (3020 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 3040. -/
private theorem group3040 : (List.range 20).all (fun i ↦ thirdStartTest (3040 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 3060. -/
private theorem group3060 : (List.range 20).all (fun i ↦ thirdStartTest (3060 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 3080. -/
private theorem group3080 : (List.range 20).all (fun i ↦ thirdStartTest (3080 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 3100. -/
private theorem group3100 : (List.range 20).all (fun i ↦ thirdStartTest (3100 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 3120. -/
private theorem group3120 : (List.range 20).all (fun i ↦ thirdStartTest (3120 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 3140. -/
private theorem group3140 : (List.range 20).all (fun i ↦ thirdStartTest (3140 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 3160. -/
private theorem group3160 : (List.range 20).all (fun i ↦ thirdStartTest (3160 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 3180. -/
private theorem group3180 : (List.range 20).all (fun i ↦ thirdStartTest (3180 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 3200. -/
private theorem group3200 : (List.range 20).all (fun i ↦ thirdStartTest (3200 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 3220. -/
private theorem group3220 : (List.range 20).all (fun i ↦ thirdStartTest (3220 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 3240. -/
private theorem group3240 : (List.range 20).all (fun i ↦ thirdStartTest (3240 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 3260. -/
private theorem group3260 : (List.range 20).all (fun i ↦ thirdStartTest (3260 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 3280. -/
private theorem group3280 : (List.range 20).all (fun i ↦ thirdStartTest (3280 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 3300. -/
private theorem group3300 : (List.range 20).all (fun i ↦ thirdStartTest (3300 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 3320. -/
private theorem group3320 : (List.range 20).all (fun i ↦ thirdStartTest (3320 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 3340. -/
private theorem group3340 : (List.range 20).all (fun i ↦ thirdStartTest (3340 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 3360. -/
private theorem group3360 : (List.range 20).all (fun i ↦ thirdStartTest (3360 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 3380. -/
private theorem group3380 : (List.range 20).all (fun i ↦ thirdStartTest (3380 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 3400. -/
private theorem group3400 : (List.range 20).all (fun i ↦ thirdStartTest (3400 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 3420. -/
private theorem group3420 : (List.range 20).all (fun i ↦ thirdStartTest (3420 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 3440. -/
private theorem group3440 : (List.range 20).all (fun i ↦ thirdStartTest (3440 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 3460. -/
private theorem group3460 : (List.range 20).all (fun i ↦ thirdStartTest (3460 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 3480. -/
private theorem group3480 : (List.range 20).all (fun i ↦ thirdStartTest (3480 + i)) = true := by
  decide +kernel

/-- Extend any verified prefix from 3000 to 3500 by joining consecutive groups. -/
theorem third_starts_3500 (h3000 : PhasePrefix thirdStartTest 3000) :
    PhasePrefix thirdStartTest 3500 := by
  have h3020 : PhasePrefix thirdStartTest 3020 := phase_prefix_group h3000 group3000
  have h3040 : PhasePrefix thirdStartTest 3040 := phase_prefix_group h3020 group3020
  have h3060 : PhasePrefix thirdStartTest 3060 := phase_prefix_group h3040 group3040
  have h3080 : PhasePrefix thirdStartTest 3080 := phase_prefix_group h3060 group3060
  have h3100 : PhasePrefix thirdStartTest 3100 := phase_prefix_group h3080 group3080
  have h3120 : PhasePrefix thirdStartTest 3120 := phase_prefix_group h3100 group3100
  have h3140 : PhasePrefix thirdStartTest 3140 := phase_prefix_group h3120 group3120
  have h3160 : PhasePrefix thirdStartTest 3160 := phase_prefix_group h3140 group3140
  have h3180 : PhasePrefix thirdStartTest 3180 := phase_prefix_group h3160 group3160
  have h3200 : PhasePrefix thirdStartTest 3200 := phase_prefix_group h3180 group3180
  have h3220 : PhasePrefix thirdStartTest 3220 := phase_prefix_group h3200 group3200
  have h3240 : PhasePrefix thirdStartTest 3240 := phase_prefix_group h3220 group3220
  have h3260 : PhasePrefix thirdStartTest 3260 := phase_prefix_group h3240 group3240
  have h3280 : PhasePrefix thirdStartTest 3280 := phase_prefix_group h3260 group3260
  have h3300 : PhasePrefix thirdStartTest 3300 := phase_prefix_group h3280 group3280
  have h3320 : PhasePrefix thirdStartTest 3320 := phase_prefix_group h3300 group3300
  have h3340 : PhasePrefix thirdStartTest 3340 := phase_prefix_group h3320 group3320
  have h3360 : PhasePrefix thirdStartTest 3360 := phase_prefix_group h3340 group3340
  have h3380 : PhasePrefix thirdStartTest 3380 := phase_prefix_group h3360 group3360
  have h3400 : PhasePrefix thirdStartTest 3400 := phase_prefix_group h3380 group3380
  have h3420 : PhasePrefix thirdStartTest 3420 := phase_prefix_group h3400 group3400
  have h3440 : PhasePrefix thirdStartTest 3440 := phase_prefix_group h3420 group3420
  have h3460 : PhasePrefix thirdStartTest 3460 := phase_prefix_group h3440 group3440
  have h3480 : PhasePrefix thirdStartTest 3480 := phase_prefix_group h3460 group3460
  have h3500 : PhasePrefix thirdStartTest 3500 := phase_prefix_group h3480 group3480
  exact h3500

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
