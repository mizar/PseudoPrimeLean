/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalLastStartTest
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalLastStartTest
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalLastChirpData
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalCenters

/-! # Initial column checks from index 0 to 479 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Limit the number of simultaneous kernel reductions of rational expressions.
set_option Elab.async false

/-- Check the 20 columns starting at index 0. -/
private theorem group0 : (List.range 20).all (fun i ↦ lastStartTest (0 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 20. -/
private theorem group20 : (List.range 20).all (fun i ↦ lastStartTest (20 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 40. -/
private theorem group40 : (List.range 20).all (fun i ↦ lastStartTest (40 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 60. -/
private theorem group60 : (List.range 20).all (fun i ↦ lastStartTest (60 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 80. -/
private theorem group80 : (List.range 20).all (fun i ↦ lastStartTest (80 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 100. -/
private theorem group100 : (List.range 20).all (fun i ↦ lastStartTest (100 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 120. -/
private theorem group120 : (List.range 20).all (fun i ↦ lastStartTest (120 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 140. -/
private theorem group140 : (List.range 20).all (fun i ↦ lastStartTest (140 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 160. -/
private theorem group160 : (List.range 20).all (fun i ↦ lastStartTest (160 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 180. -/
private theorem group180 : (List.range 20).all (fun i ↦ lastStartTest (180 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 200. -/
private theorem group200 : (List.range 20).all (fun i ↦ lastStartTest (200 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 220. -/
private theorem group220 : (List.range 20).all (fun i ↦ lastStartTest (220 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 240. -/
private theorem group240 : (List.range 20).all (fun i ↦ lastStartTest (240 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 260. -/
private theorem group260 : (List.range 20).all (fun i ↦ lastStartTest (260 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 280. -/
private theorem group280 : (List.range 20).all (fun i ↦ lastStartTest (280 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 300. -/
private theorem group300 : (List.range 20).all (fun i ↦ lastStartTest (300 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 320. -/
private theorem group320 : (List.range 20).all (fun i ↦ lastStartTest (320 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 340. -/
private theorem group340 : (List.range 20).all (fun i ↦ lastStartTest (340 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 360. -/
private theorem group360 : (List.range 20).all (fun i ↦ lastStartTest (360 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 380. -/
private theorem group380 : (List.range 20).all (fun i ↦ lastStartTest (380 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 400. -/
private theorem group400 : (List.range 20).all (fun i ↦ lastStartTest (400 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 420. -/
private theorem group420 : (List.range 20).all (fun i ↦ lastStartTest (420 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 440. -/
private theorem group440 : (List.range 20).all (fun i ↦ lastStartTest (440 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 460. -/
private theorem group460 : (List.range 20).all (fun i ↦ lastStartTest (460 + i)) = true := by
  decide +kernel

/-- Extend any verified prefix from 0 to 480 by joining consecutive groups. -/
theorem last_starts_480 (h0 : PhasePrefix lastStartTest 0) : PhasePrefix lastStartTest 480 := by
  have h20 : PhasePrefix lastStartTest 20 := phase_prefix_group h0 group0
  have h40 : PhasePrefix lastStartTest 40 := phase_prefix_group h20 group20
  have h60 : PhasePrefix lastStartTest 60 := phase_prefix_group h40 group40
  have h80 : PhasePrefix lastStartTest 80 := phase_prefix_group h60 group60
  have h100 : PhasePrefix lastStartTest 100 := phase_prefix_group h80 group80
  have h120 : PhasePrefix lastStartTest 120 := phase_prefix_group h100 group100
  have h140 : PhasePrefix lastStartTest 140 := phase_prefix_group h120 group120
  have h160 : PhasePrefix lastStartTest 160 := phase_prefix_group h140 group140
  have h180 : PhasePrefix lastStartTest 180 := phase_prefix_group h160 group160
  have h200 : PhasePrefix lastStartTest 200 := phase_prefix_group h180 group180
  have h220 : PhasePrefix lastStartTest 220 := phase_prefix_group h200 group200
  have h240 : PhasePrefix lastStartTest 240 := phase_prefix_group h220 group220
  have h260 : PhasePrefix lastStartTest 260 := phase_prefix_group h240 group240
  have h280 : PhasePrefix lastStartTest 280 := phase_prefix_group h260 group260
  have h300 : PhasePrefix lastStartTest 300 := phase_prefix_group h280 group280
  have h320 : PhasePrefix lastStartTest 320 := phase_prefix_group h300 group300
  have h340 : PhasePrefix lastStartTest 340 := phase_prefix_group h320 group320
  have h360 : PhasePrefix lastStartTest 360 := phase_prefix_group h340 group340
  have h380 : PhasePrefix lastStartTest 380 := phase_prefix_group h360 group360
  have h400 : PhasePrefix lastStartTest 400 := phase_prefix_group h380 group380
  have h420 : PhasePrefix lastStartTest 420 := phase_prefix_group h400 group400
  have h440 : PhasePrefix lastStartTest 440 := phase_prefix_group h420 group420
  have h460 : PhasePrefix lastStartTest 460 := phase_prefix_group h440 group440
  have h480 : PhasePrefix lastStartTest 480 := phase_prefix_group h460 group460
  exact h480

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
