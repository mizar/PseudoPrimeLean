/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFirstStartTest
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFirstStartTest
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFirstChirpData
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalCenters

/-! # Initial column checks from index 0 to 999 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Limit the number of simultaneous kernel reductions of rational expressions.
set_option Elab.async false

/-- Check the 20 columns starting at index 0. -/
private theorem group0 : (List.range 20).all (fun i ↦ firstStartTest (0 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 20. -/
private theorem group20 : (List.range 20).all (fun i ↦ firstStartTest (20 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 40. -/
private theorem group40 : (List.range 20).all (fun i ↦ firstStartTest (40 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 60. -/
private theorem group60 : (List.range 20).all (fun i ↦ firstStartTest (60 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 80. -/
private theorem group80 : (List.range 20).all (fun i ↦ firstStartTest (80 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 100. -/
private theorem group100 : (List.range 20).all (fun i ↦ firstStartTest (100 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 120. -/
private theorem group120 : (List.range 20).all (fun i ↦ firstStartTest (120 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 140. -/
private theorem group140 : (List.range 20).all (fun i ↦ firstStartTest (140 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 160. -/
private theorem group160 : (List.range 20).all (fun i ↦ firstStartTest (160 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 180. -/
private theorem group180 : (List.range 20).all (fun i ↦ firstStartTest (180 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 200. -/
private theorem group200 : (List.range 20).all (fun i ↦ firstStartTest (200 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 220. -/
private theorem group220 : (List.range 20).all (fun i ↦ firstStartTest (220 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 240. -/
private theorem group240 : (List.range 20).all (fun i ↦ firstStartTest (240 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 260. -/
private theorem group260 : (List.range 20).all (fun i ↦ firstStartTest (260 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 280. -/
private theorem group280 : (List.range 20).all (fun i ↦ firstStartTest (280 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 300. -/
private theorem group300 : (List.range 20).all (fun i ↦ firstStartTest (300 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 320. -/
private theorem group320 : (List.range 20).all (fun i ↦ firstStartTest (320 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 340. -/
private theorem group340 : (List.range 20).all (fun i ↦ firstStartTest (340 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 360. -/
private theorem group360 : (List.range 20).all (fun i ↦ firstStartTest (360 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 380. -/
private theorem group380 : (List.range 20).all (fun i ↦ firstStartTest (380 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 400. -/
private theorem group400 : (List.range 20).all (fun i ↦ firstStartTest (400 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 420. -/
private theorem group420 : (List.range 20).all (fun i ↦ firstStartTest (420 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 440. -/
private theorem group440 : (List.range 20).all (fun i ↦ firstStartTest (440 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 460. -/
private theorem group460 : (List.range 20).all (fun i ↦ firstStartTest (460 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 480. -/
private theorem group480 : (List.range 20).all (fun i ↦ firstStartTest (480 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 500. -/
private theorem group500 : (List.range 20).all (fun i ↦ firstStartTest (500 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 520. -/
private theorem group520 : (List.range 20).all (fun i ↦ firstStartTest (520 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 540. -/
private theorem group540 : (List.range 20).all (fun i ↦ firstStartTest (540 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 560. -/
private theorem group560 : (List.range 20).all (fun i ↦ firstStartTest (560 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 580. -/
private theorem group580 : (List.range 20).all (fun i ↦ firstStartTest (580 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 600. -/
private theorem group600 : (List.range 20).all (fun i ↦ firstStartTest (600 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 620. -/
private theorem group620 : (List.range 20).all (fun i ↦ firstStartTest (620 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 640. -/
private theorem group640 : (List.range 20).all (fun i ↦ firstStartTest (640 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 660. -/
private theorem group660 : (List.range 20).all (fun i ↦ firstStartTest (660 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 680. -/
private theorem group680 : (List.range 20).all (fun i ↦ firstStartTest (680 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 700. -/
private theorem group700 : (List.range 20).all (fun i ↦ firstStartTest (700 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 720. -/
private theorem group720 : (List.range 20).all (fun i ↦ firstStartTest (720 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 740. -/
private theorem group740 : (List.range 20).all (fun i ↦ firstStartTest (740 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 760. -/
private theorem group760 : (List.range 20).all (fun i ↦ firstStartTest (760 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 780. -/
private theorem group780 : (List.range 20).all (fun i ↦ firstStartTest (780 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 800. -/
private theorem group800 : (List.range 20).all (fun i ↦ firstStartTest (800 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 820. -/
private theorem group820 : (List.range 20).all (fun i ↦ firstStartTest (820 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 840. -/
private theorem group840 : (List.range 20).all (fun i ↦ firstStartTest (840 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 860. -/
private theorem group860 : (List.range 20).all (fun i ↦ firstStartTest (860 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 880. -/
private theorem group880 : (List.range 20).all (fun i ↦ firstStartTest (880 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 900. -/
private theorem group900 : (List.range 20).all (fun i ↦ firstStartTest (900 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 920. -/
private theorem group920 : (List.range 20).all (fun i ↦ firstStartTest (920 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 940. -/
private theorem group940 : (List.range 20).all (fun i ↦ firstStartTest (940 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 960. -/
private theorem group960 : (List.range 20).all (fun i ↦ firstStartTest (960 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 980. -/
private theorem group980 : (List.range 20).all (fun i ↦ firstStartTest (980 + i)) = true := by
  decide +kernel

/-- Extend any verified prefix from 0 to 1000 by joining consecutive groups. -/
theorem first_starts_1000 (h0 : PhasePrefix firstStartTest 0) :
    PhasePrefix firstStartTest 1000 := by
  have h20 : PhasePrefix firstStartTest 20 := phase_prefix_group h0 group0
  have h40 : PhasePrefix firstStartTest 40 := phase_prefix_group h20 group20
  have h60 : PhasePrefix firstStartTest 60 := phase_prefix_group h40 group40
  have h80 : PhasePrefix firstStartTest 80 := phase_prefix_group h60 group60
  have h100 : PhasePrefix firstStartTest 100 := phase_prefix_group h80 group80
  have h120 : PhasePrefix firstStartTest 120 := phase_prefix_group h100 group100
  have h140 : PhasePrefix firstStartTest 140 := phase_prefix_group h120 group120
  have h160 : PhasePrefix firstStartTest 160 := phase_prefix_group h140 group140
  have h180 : PhasePrefix firstStartTest 180 := phase_prefix_group h160 group160
  have h200 : PhasePrefix firstStartTest 200 := phase_prefix_group h180 group180
  have h220 : PhasePrefix firstStartTest 220 := phase_prefix_group h200 group200
  have h240 : PhasePrefix firstStartTest 240 := phase_prefix_group h220 group220
  have h260 : PhasePrefix firstStartTest 260 := phase_prefix_group h240 group240
  have h280 : PhasePrefix firstStartTest 280 := phase_prefix_group h260 group260
  have h300 : PhasePrefix firstStartTest 300 := phase_prefix_group h280 group280
  have h320 : PhasePrefix firstStartTest 320 := phase_prefix_group h300 group300
  have h340 : PhasePrefix firstStartTest 340 := phase_prefix_group h320 group320
  have h360 : PhasePrefix firstStartTest 360 := phase_prefix_group h340 group340
  have h380 : PhasePrefix firstStartTest 380 := phase_prefix_group h360 group360
  have h400 : PhasePrefix firstStartTest 400 := phase_prefix_group h380 group380
  have h420 : PhasePrefix firstStartTest 420 := phase_prefix_group h400 group400
  have h440 : PhasePrefix firstStartTest 440 := phase_prefix_group h420 group420
  have h460 : PhasePrefix firstStartTest 460 := phase_prefix_group h440 group440
  have h480 : PhasePrefix firstStartTest 480 := phase_prefix_group h460 group460
  have h500 : PhasePrefix firstStartTest 500 := phase_prefix_group h480 group480
  have h520 : PhasePrefix firstStartTest 520 := phase_prefix_group h500 group500
  have h540 : PhasePrefix firstStartTest 540 := phase_prefix_group h520 group520
  have h560 : PhasePrefix firstStartTest 560 := phase_prefix_group h540 group540
  have h580 : PhasePrefix firstStartTest 580 := phase_prefix_group h560 group560
  have h600 : PhasePrefix firstStartTest 600 := phase_prefix_group h580 group580
  have h620 : PhasePrefix firstStartTest 620 := phase_prefix_group h600 group600
  have h640 : PhasePrefix firstStartTest 640 := phase_prefix_group h620 group620
  have h660 : PhasePrefix firstStartTest 660 := phase_prefix_group h640 group640
  have h680 : PhasePrefix firstStartTest 680 := phase_prefix_group h660 group660
  have h700 : PhasePrefix firstStartTest 700 := phase_prefix_group h680 group680
  have h720 : PhasePrefix firstStartTest 720 := phase_prefix_group h700 group700
  have h740 : PhasePrefix firstStartTest 740 := phase_prefix_group h720 group720
  have h760 : PhasePrefix firstStartTest 760 := phase_prefix_group h740 group740
  have h780 : PhasePrefix firstStartTest 780 := phase_prefix_group h760 group760
  have h800 : PhasePrefix firstStartTest 800 := phase_prefix_group h780 group780
  have h820 : PhasePrefix firstStartTest 820 := phase_prefix_group h800 group800
  have h840 : PhasePrefix firstStartTest 840 := phase_prefix_group h820 group820
  have h860 : PhasePrefix firstStartTest 860 := phase_prefix_group h840 group840
  have h880 : PhasePrefix firstStartTest 880 := phase_prefix_group h860 group860
  have h900 : PhasePrefix firstStartTest 900 := phase_prefix_group h880 group880
  have h920 : PhasePrefix firstStartTest 920 := phase_prefix_group h900 group900
  have h940 : PhasePrefix firstStartTest 940 := phase_prefix_group h920 group920
  have h960 : PhasePrefix firstStartTest 960 := phase_prefix_group h940 group940
  have h980 : PhasePrefix firstStartTest 980 := phase_prefix_group h960 group960
  have h1000 : PhasePrefix firstStartTest 1000 := phase_prefix_group h980 group980
  exact h1000

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
