/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFourthStartTest
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFourthStartTest
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFourthChirpData
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalCenters

/-! # Initial column checks from index 1000 to 1334 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Limit the number of simultaneous kernel reductions of rational expressions.
set_option Elab.async false

/-- Check the 20 columns starting at index 1000. -/
private theorem group1000 : (List.range 20).all (fun i ↦ fourthStartTest (1000 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 1020. -/
private theorem group1020 : (List.range 20).all (fun i ↦ fourthStartTest (1020 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 1040. -/
private theorem group1040 : (List.range 20).all (fun i ↦ fourthStartTest (1040 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 1060. -/
private theorem group1060 : (List.range 20).all (fun i ↦ fourthStartTest (1060 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 1080. -/
private theorem group1080 : (List.range 20).all (fun i ↦ fourthStartTest (1080 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 1100. -/
private theorem group1100 : (List.range 20).all (fun i ↦ fourthStartTest (1100 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 1120. -/
private theorem group1120 : (List.range 20).all (fun i ↦ fourthStartTest (1120 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 1140. -/
private theorem group1140 : (List.range 20).all (fun i ↦ fourthStartTest (1140 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 1160. -/
private theorem group1160 : (List.range 20).all (fun i ↦ fourthStartTest (1160 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 1180. -/
private theorem group1180 : (List.range 20).all (fun i ↦ fourthStartTest (1180 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 1200. -/
private theorem group1200 : (List.range 20).all (fun i ↦ fourthStartTest (1200 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 1220. -/
private theorem group1220 : (List.range 20).all (fun i ↦ fourthStartTest (1220 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 1240. -/
private theorem group1240 : (List.range 20).all (fun i ↦ fourthStartTest (1240 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 1260. -/
private theorem group1260 : (List.range 20).all (fun i ↦ fourthStartTest (1260 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 1280. -/
private theorem group1280 : (List.range 20).all (fun i ↦ fourthStartTest (1280 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 1300. -/
private theorem group1300 : (List.range 20).all (fun i ↦ fourthStartTest (1300 + i)) = true := by
  decide +kernel

/-- Check the 15 columns starting at index 1320. -/
private theorem group1320 : (List.range 15).all (fun i ↦ fourthStartTest (1320 + i)) = true := by
  decide +kernel

/-- Extend any verified prefix from 1000 to 1335 by joining consecutive groups. -/
theorem fourth_starts_1335 (h1000 : PhasePrefix fourthStartTest 1000) :
    PhasePrefix fourthStartTest 1335 := by
  have h1020 : PhasePrefix fourthStartTest 1020 := phase_prefix_group h1000 group1000
  have h1040 : PhasePrefix fourthStartTest 1040 := phase_prefix_group h1020 group1020
  have h1060 : PhasePrefix fourthStartTest 1060 := phase_prefix_group h1040 group1040
  have h1080 : PhasePrefix fourthStartTest 1080 := phase_prefix_group h1060 group1060
  have h1100 : PhasePrefix fourthStartTest 1100 := phase_prefix_group h1080 group1080
  have h1120 : PhasePrefix fourthStartTest 1120 := phase_prefix_group h1100 group1100
  have h1140 : PhasePrefix fourthStartTest 1140 := phase_prefix_group h1120 group1120
  have h1160 : PhasePrefix fourthStartTest 1160 := phase_prefix_group h1140 group1140
  have h1180 : PhasePrefix fourthStartTest 1180 := phase_prefix_group h1160 group1160
  have h1200 : PhasePrefix fourthStartTest 1200 := phase_prefix_group h1180 group1180
  have h1220 : PhasePrefix fourthStartTest 1220 := phase_prefix_group h1200 group1200
  have h1240 : PhasePrefix fourthStartTest 1240 := phase_prefix_group h1220 group1220
  have h1260 : PhasePrefix fourthStartTest 1260 := phase_prefix_group h1240 group1240
  have h1280 : PhasePrefix fourthStartTest 1280 := phase_prefix_group h1260 group1260
  have h1300 : PhasePrefix fourthStartTest 1300 := phase_prefix_group h1280 group1280
  have h1320 : PhasePrefix fourthStartTest 1320 := phase_prefix_group h1300 group1300
  have h1335 : PhasePrefix fourthStartTest 1335 := phase_prefix_group h1320 group1320
  exact h1335

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
