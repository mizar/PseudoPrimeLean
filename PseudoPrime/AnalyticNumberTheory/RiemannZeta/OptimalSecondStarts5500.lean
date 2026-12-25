/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondStartTest
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondStartTest
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondChirpData
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalCenters

/-! # Initial column checks from index 5000 to 5499 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Limit the number of simultaneous kernel reductions of rational expressions.
set_option Elab.async false

/-- Check the 20 columns starting at index 5000. -/
private theorem group5000 : (List.range 20).all (fun i ↦ secondStartTest (5000 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 5020. -/
private theorem group5020 : (List.range 20).all (fun i ↦ secondStartTest (5020 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 5040. -/
private theorem group5040 : (List.range 20).all (fun i ↦ secondStartTest (5040 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 5060. -/
private theorem group5060 : (List.range 20).all (fun i ↦ secondStartTest (5060 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 5080. -/
private theorem group5080 : (List.range 20).all (fun i ↦ secondStartTest (5080 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 5100. -/
private theorem group5100 : (List.range 20).all (fun i ↦ secondStartTest (5100 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 5120. -/
private theorem group5120 : (List.range 20).all (fun i ↦ secondStartTest (5120 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 5140. -/
private theorem group5140 : (List.range 20).all (fun i ↦ secondStartTest (5140 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 5160. -/
private theorem group5160 : (List.range 20).all (fun i ↦ secondStartTest (5160 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 5180. -/
private theorem group5180 : (List.range 20).all (fun i ↦ secondStartTest (5180 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 5200. -/
private theorem group5200 : (List.range 20).all (fun i ↦ secondStartTest (5200 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 5220. -/
private theorem group5220 : (List.range 20).all (fun i ↦ secondStartTest (5220 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 5240. -/
private theorem group5240 : (List.range 20).all (fun i ↦ secondStartTest (5240 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 5260. -/
private theorem group5260 : (List.range 20).all (fun i ↦ secondStartTest (5260 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 5280. -/
private theorem group5280 : (List.range 20).all (fun i ↦ secondStartTest (5280 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 5300. -/
private theorem group5300 : (List.range 20).all (fun i ↦ secondStartTest (5300 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 5320. -/
private theorem group5320 : (List.range 20).all (fun i ↦ secondStartTest (5320 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 5340. -/
private theorem group5340 : (List.range 20).all (fun i ↦ secondStartTest (5340 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 5360. -/
private theorem group5360 : (List.range 20).all (fun i ↦ secondStartTest (5360 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 5380. -/
private theorem group5380 : (List.range 20).all (fun i ↦ secondStartTest (5380 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 5400. -/
private theorem group5400 : (List.range 20).all (fun i ↦ secondStartTest (5400 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 5420. -/
private theorem group5420 : (List.range 20).all (fun i ↦ secondStartTest (5420 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 5440. -/
private theorem group5440 : (List.range 20).all (fun i ↦ secondStartTest (5440 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 5460. -/
private theorem group5460 : (List.range 20).all (fun i ↦ secondStartTest (5460 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 5480. -/
private theorem group5480 : (List.range 20).all (fun i ↦ secondStartTest (5480 + i)) = true := by
  decide +kernel

/-- Extend any verified prefix from 5000 to 5500 by joining consecutive groups. -/
theorem second_starts_5500 (h5000 : PhasePrefix secondStartTest 5000) :
    PhasePrefix secondStartTest 5500 := by
  have h5020 : PhasePrefix secondStartTest 5020 := phase_prefix_group h5000 group5000
  have h5040 : PhasePrefix secondStartTest 5040 := phase_prefix_group h5020 group5020
  have h5060 : PhasePrefix secondStartTest 5060 := phase_prefix_group h5040 group5040
  have h5080 : PhasePrefix secondStartTest 5080 := phase_prefix_group h5060 group5060
  have h5100 : PhasePrefix secondStartTest 5100 := phase_prefix_group h5080 group5080
  have h5120 : PhasePrefix secondStartTest 5120 := phase_prefix_group h5100 group5100
  have h5140 : PhasePrefix secondStartTest 5140 := phase_prefix_group h5120 group5120
  have h5160 : PhasePrefix secondStartTest 5160 := phase_prefix_group h5140 group5140
  have h5180 : PhasePrefix secondStartTest 5180 := phase_prefix_group h5160 group5160
  have h5200 : PhasePrefix secondStartTest 5200 := phase_prefix_group h5180 group5180
  have h5220 : PhasePrefix secondStartTest 5220 := phase_prefix_group h5200 group5200
  have h5240 : PhasePrefix secondStartTest 5240 := phase_prefix_group h5220 group5220
  have h5260 : PhasePrefix secondStartTest 5260 := phase_prefix_group h5240 group5240
  have h5280 : PhasePrefix secondStartTest 5280 := phase_prefix_group h5260 group5260
  have h5300 : PhasePrefix secondStartTest 5300 := phase_prefix_group h5280 group5280
  have h5320 : PhasePrefix secondStartTest 5320 := phase_prefix_group h5300 group5300
  have h5340 : PhasePrefix secondStartTest 5340 := phase_prefix_group h5320 group5320
  have h5360 : PhasePrefix secondStartTest 5360 := phase_prefix_group h5340 group5340
  have h5380 : PhasePrefix secondStartTest 5380 := phase_prefix_group h5360 group5360
  have h5400 : PhasePrefix secondStartTest 5400 := phase_prefix_group h5380 group5380
  have h5420 : PhasePrefix secondStartTest 5420 := phase_prefix_group h5400 group5400
  have h5440 : PhasePrefix secondStartTest 5440 := phase_prefix_group h5420 group5420
  have h5460 : PhasePrefix secondStartTest 5460 := phase_prefix_group h5440 group5440
  have h5480 : PhasePrefix secondStartTest 5480 := phase_prefix_group h5460 group5460
  have h5500 : PhasePrefix secondStartTest 5500 := phase_prefix_group h5480 group5480
  exact h5500

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
