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

/-! # Initial column checks from index 0 to 999 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Limit the number of simultaneous kernel reductions of rational expressions.
set_option Elab.async false

/-- Check the 20 columns starting at index 0. -/
private theorem group0 : (List.range 20).all (fun i ↦ thirdStartTest (0 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 20. -/
private theorem group20 : (List.range 20).all (fun i ↦ thirdStartTest (20 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 40. -/
private theorem group40 : (List.range 20).all (fun i ↦ thirdStartTest (40 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 60. -/
private theorem group60 : (List.range 20).all (fun i ↦ thirdStartTest (60 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 80. -/
private theorem group80 : (List.range 20).all (fun i ↦ thirdStartTest (80 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 100. -/
private theorem group100 : (List.range 20).all (fun i ↦ thirdStartTest (100 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 120. -/
private theorem group120 : (List.range 20).all (fun i ↦ thirdStartTest (120 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 140. -/
private theorem group140 : (List.range 20).all (fun i ↦ thirdStartTest (140 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 160. -/
private theorem group160 : (List.range 20).all (fun i ↦ thirdStartTest (160 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 180. -/
private theorem group180 : (List.range 20).all (fun i ↦ thirdStartTest (180 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 200. -/
private theorem group200 : (List.range 20).all (fun i ↦ thirdStartTest (200 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 220. -/
private theorem group220 : (List.range 20).all (fun i ↦ thirdStartTest (220 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 240. -/
private theorem group240 : (List.range 20).all (fun i ↦ thirdStartTest (240 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 260. -/
private theorem group260 : (List.range 20).all (fun i ↦ thirdStartTest (260 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 280. -/
private theorem group280 : (List.range 20).all (fun i ↦ thirdStartTest (280 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 300. -/
private theorem group300 : (List.range 20).all (fun i ↦ thirdStartTest (300 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 320. -/
private theorem group320 : (List.range 20).all (fun i ↦ thirdStartTest (320 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 340. -/
private theorem group340 : (List.range 20).all (fun i ↦ thirdStartTest (340 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 360. -/
private theorem group360 : (List.range 20).all (fun i ↦ thirdStartTest (360 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 380. -/
private theorem group380 : (List.range 20).all (fun i ↦ thirdStartTest (380 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 400. -/
private theorem group400 : (List.range 20).all (fun i ↦ thirdStartTest (400 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 420. -/
private theorem group420 : (List.range 20).all (fun i ↦ thirdStartTest (420 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 440. -/
private theorem group440 : (List.range 20).all (fun i ↦ thirdStartTest (440 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 460. -/
private theorem group460 : (List.range 20).all (fun i ↦ thirdStartTest (460 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 480. -/
private theorem group480 : (List.range 20).all (fun i ↦ thirdStartTest (480 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 500. -/
private theorem group500 : (List.range 20).all (fun i ↦ thirdStartTest (500 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 520. -/
private theorem group520 : (List.range 20).all (fun i ↦ thirdStartTest (520 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 540. -/
private theorem group540 : (List.range 20).all (fun i ↦ thirdStartTest (540 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 560. -/
private theorem group560 : (List.range 20).all (fun i ↦ thirdStartTest (560 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 580. -/
private theorem group580 : (List.range 20).all (fun i ↦ thirdStartTest (580 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 600. -/
private theorem group600 : (List.range 20).all (fun i ↦ thirdStartTest (600 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 620. -/
private theorem group620 : (List.range 20).all (fun i ↦ thirdStartTest (620 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 640. -/
private theorem group640 : (List.range 20).all (fun i ↦ thirdStartTest (640 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 660. -/
private theorem group660 : (List.range 20).all (fun i ↦ thirdStartTest (660 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 680. -/
private theorem group680 : (List.range 20).all (fun i ↦ thirdStartTest (680 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 700. -/
private theorem group700 : (List.range 20).all (fun i ↦ thirdStartTest (700 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 720. -/
private theorem group720 : (List.range 20).all (fun i ↦ thirdStartTest (720 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 740. -/
private theorem group740 : (List.range 20).all (fun i ↦ thirdStartTest (740 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 760. -/
private theorem group760 : (List.range 20).all (fun i ↦ thirdStartTest (760 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 780. -/
private theorem group780 : (List.range 20).all (fun i ↦ thirdStartTest (780 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 800. -/
private theorem group800 : (List.range 20).all (fun i ↦ thirdStartTest (800 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 820. -/
private theorem group820 : (List.range 20).all (fun i ↦ thirdStartTest (820 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 840. -/
private theorem group840 : (List.range 20).all (fun i ↦ thirdStartTest (840 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 860. -/
private theorem group860 : (List.range 20).all (fun i ↦ thirdStartTest (860 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 880. -/
private theorem group880 : (List.range 20).all (fun i ↦ thirdStartTest (880 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 900. -/
private theorem group900 : (List.range 20).all (fun i ↦ thirdStartTest (900 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 920. -/
private theorem group920 : (List.range 20).all (fun i ↦ thirdStartTest (920 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 940. -/
private theorem group940 : (List.range 20).all (fun i ↦ thirdStartTest (940 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 960. -/
private theorem group960 : (List.range 20).all (fun i ↦ thirdStartTest (960 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 980. -/
private theorem group980 : (List.range 20).all (fun i ↦ thirdStartTest (980 + i)) = true := by
  decide +kernel

/-- Extend any verified prefix from 0 to 1000 by joining consecutive groups. -/
theorem third_starts_1000 (h0 : PhasePrefix thirdStartTest 0) :
    PhasePrefix thirdStartTest 1000 := by
  have h20 : PhasePrefix thirdStartTest 20 := phase_prefix_group h0 group0
  have h40 : PhasePrefix thirdStartTest 40 := phase_prefix_group h20 group20
  have h60 : PhasePrefix thirdStartTest 60 := phase_prefix_group h40 group40
  have h80 : PhasePrefix thirdStartTest 80 := phase_prefix_group h60 group60
  have h100 : PhasePrefix thirdStartTest 100 := phase_prefix_group h80 group80
  have h120 : PhasePrefix thirdStartTest 120 := phase_prefix_group h100 group100
  have h140 : PhasePrefix thirdStartTest 140 := phase_prefix_group h120 group120
  have h160 : PhasePrefix thirdStartTest 160 := phase_prefix_group h140 group140
  have h180 : PhasePrefix thirdStartTest 180 := phase_prefix_group h160 group160
  have h200 : PhasePrefix thirdStartTest 200 := phase_prefix_group h180 group180
  have h220 : PhasePrefix thirdStartTest 220 := phase_prefix_group h200 group200
  have h240 : PhasePrefix thirdStartTest 240 := phase_prefix_group h220 group220
  have h260 : PhasePrefix thirdStartTest 260 := phase_prefix_group h240 group240
  have h280 : PhasePrefix thirdStartTest 280 := phase_prefix_group h260 group260
  have h300 : PhasePrefix thirdStartTest 300 := phase_prefix_group h280 group280
  have h320 : PhasePrefix thirdStartTest 320 := phase_prefix_group h300 group300
  have h340 : PhasePrefix thirdStartTest 340 := phase_prefix_group h320 group320
  have h360 : PhasePrefix thirdStartTest 360 := phase_prefix_group h340 group340
  have h380 : PhasePrefix thirdStartTest 380 := phase_prefix_group h360 group360
  have h400 : PhasePrefix thirdStartTest 400 := phase_prefix_group h380 group380
  have h420 : PhasePrefix thirdStartTest 420 := phase_prefix_group h400 group400
  have h440 : PhasePrefix thirdStartTest 440 := phase_prefix_group h420 group420
  have h460 : PhasePrefix thirdStartTest 460 := phase_prefix_group h440 group440
  have h480 : PhasePrefix thirdStartTest 480 := phase_prefix_group h460 group460
  have h500 : PhasePrefix thirdStartTest 500 := phase_prefix_group h480 group480
  have h520 : PhasePrefix thirdStartTest 520 := phase_prefix_group h500 group500
  have h540 : PhasePrefix thirdStartTest 540 := phase_prefix_group h520 group520
  have h560 : PhasePrefix thirdStartTest 560 := phase_prefix_group h540 group540
  have h580 : PhasePrefix thirdStartTest 580 := phase_prefix_group h560 group560
  have h600 : PhasePrefix thirdStartTest 600 := phase_prefix_group h580 group580
  have h620 : PhasePrefix thirdStartTest 620 := phase_prefix_group h600 group600
  have h640 : PhasePrefix thirdStartTest 640 := phase_prefix_group h620 group620
  have h660 : PhasePrefix thirdStartTest 660 := phase_prefix_group h640 group640
  have h680 : PhasePrefix thirdStartTest 680 := phase_prefix_group h660 group660
  have h700 : PhasePrefix thirdStartTest 700 := phase_prefix_group h680 group680
  have h720 : PhasePrefix thirdStartTest 720 := phase_prefix_group h700 group700
  have h740 : PhasePrefix thirdStartTest 740 := phase_prefix_group h720 group720
  have h760 : PhasePrefix thirdStartTest 760 := phase_prefix_group h740 group740
  have h780 : PhasePrefix thirdStartTest 780 := phase_prefix_group h760 group760
  have h800 : PhasePrefix thirdStartTest 800 := phase_prefix_group h780 group780
  have h820 : PhasePrefix thirdStartTest 820 := phase_prefix_group h800 group800
  have h840 : PhasePrefix thirdStartTest 840 := phase_prefix_group h820 group820
  have h860 : PhasePrefix thirdStartTest 860 := phase_prefix_group h840 group840
  have h880 : PhasePrefix thirdStartTest 880 := phase_prefix_group h860 group860
  have h900 : PhasePrefix thirdStartTest 900 := phase_prefix_group h880 group880
  have h920 : PhasePrefix thirdStartTest 920 := phase_prefix_group h900 group900
  have h940 : PhasePrefix thirdStartTest 940 := phase_prefix_group h920 group920
  have h960 : PhasePrefix thirdStartTest 960 := phase_prefix_group h940 group940
  have h980 : PhasePrefix thirdStartTest 980 := phase_prefix_group h960 group960
  have h1000 : PhasePrefix thirdStartTest 1000 := phase_prefix_group h980 group980
  exact h1000

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
