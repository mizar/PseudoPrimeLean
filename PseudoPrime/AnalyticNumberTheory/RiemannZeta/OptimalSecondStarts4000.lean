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

/-! # Initial column checks from index 3000 to 3999 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Limit the number of simultaneous kernel reductions of rational expressions.
set_option Elab.async false

/-- Check the 20 columns starting at index 3000. -/
private theorem group3000 : (List.range 20).all (fun i ↦ secondStartTest (3000 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 3020. -/
private theorem group3020 : (List.range 20).all (fun i ↦ secondStartTest (3020 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 3040. -/
private theorem group3040 : (List.range 20).all (fun i ↦ secondStartTest (3040 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 3060. -/
private theorem group3060 : (List.range 20).all (fun i ↦ secondStartTest (3060 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 3080. -/
private theorem group3080 : (List.range 20).all (fun i ↦ secondStartTest (3080 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 3100. -/
private theorem group3100 : (List.range 20).all (fun i ↦ secondStartTest (3100 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 3120. -/
private theorem group3120 : (List.range 20).all (fun i ↦ secondStartTest (3120 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 3140. -/
private theorem group3140 : (List.range 20).all (fun i ↦ secondStartTest (3140 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 3160. -/
private theorem group3160 : (List.range 20).all (fun i ↦ secondStartTest (3160 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 3180. -/
private theorem group3180 : (List.range 20).all (fun i ↦ secondStartTest (3180 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 3200. -/
private theorem group3200 : (List.range 20).all (fun i ↦ secondStartTest (3200 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 3220. -/
private theorem group3220 : (List.range 20).all (fun i ↦ secondStartTest (3220 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 3240. -/
private theorem group3240 : (List.range 20).all (fun i ↦ secondStartTest (3240 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 3260. -/
private theorem group3260 : (List.range 20).all (fun i ↦ secondStartTest (3260 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 3280. -/
private theorem group3280 : (List.range 20).all (fun i ↦ secondStartTest (3280 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 3300. -/
private theorem group3300 : (List.range 20).all (fun i ↦ secondStartTest (3300 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 3320. -/
private theorem group3320 : (List.range 20).all (fun i ↦ secondStartTest (3320 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 3340. -/
private theorem group3340 : (List.range 20).all (fun i ↦ secondStartTest (3340 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 3360. -/
private theorem group3360 : (List.range 20).all (fun i ↦ secondStartTest (3360 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 3380. -/
private theorem group3380 : (List.range 20).all (fun i ↦ secondStartTest (3380 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 3400. -/
private theorem group3400 : (List.range 20).all (fun i ↦ secondStartTest (3400 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 3420. -/
private theorem group3420 : (List.range 20).all (fun i ↦ secondStartTest (3420 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 3440. -/
private theorem group3440 : (List.range 20).all (fun i ↦ secondStartTest (3440 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 3460. -/
private theorem group3460 : (List.range 20).all (fun i ↦ secondStartTest (3460 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 3480. -/
private theorem group3480 : (List.range 20).all (fun i ↦ secondStartTest (3480 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 3500. -/
private theorem group3500 : (List.range 20).all (fun i ↦ secondStartTest (3500 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 3520. -/
private theorem group3520 : (List.range 20).all (fun i ↦ secondStartTest (3520 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 3540. -/
private theorem group3540 : (List.range 20).all (fun i ↦ secondStartTest (3540 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 3560. -/
private theorem group3560 : (List.range 20).all (fun i ↦ secondStartTest (3560 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 3580. -/
private theorem group3580 : (List.range 20).all (fun i ↦ secondStartTest (3580 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 3600. -/
private theorem group3600 : (List.range 20).all (fun i ↦ secondStartTest (3600 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 3620. -/
private theorem group3620 : (List.range 20).all (fun i ↦ secondStartTest (3620 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 3640. -/
private theorem group3640 : (List.range 20).all (fun i ↦ secondStartTest (3640 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 3660. -/
private theorem group3660 : (List.range 20).all (fun i ↦ secondStartTest (3660 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 3680. -/
private theorem group3680 : (List.range 20).all (fun i ↦ secondStartTest (3680 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 3700. -/
private theorem group3700 : (List.range 20).all (fun i ↦ secondStartTest (3700 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 3720. -/
private theorem group3720 : (List.range 20).all (fun i ↦ secondStartTest (3720 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 3740. -/
private theorem group3740 : (List.range 20).all (fun i ↦ secondStartTest (3740 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 3760. -/
private theorem group3760 : (List.range 20).all (fun i ↦ secondStartTest (3760 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 3780. -/
private theorem group3780 : (List.range 20).all (fun i ↦ secondStartTest (3780 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 3800. -/
private theorem group3800 : (List.range 20).all (fun i ↦ secondStartTest (3800 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 3820. -/
private theorem group3820 : (List.range 20).all (fun i ↦ secondStartTest (3820 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 3840. -/
private theorem group3840 : (List.range 20).all (fun i ↦ secondStartTest (3840 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 3860. -/
private theorem group3860 : (List.range 20).all (fun i ↦ secondStartTest (3860 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 3880. -/
private theorem group3880 : (List.range 20).all (fun i ↦ secondStartTest (3880 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 3900. -/
private theorem group3900 : (List.range 20).all (fun i ↦ secondStartTest (3900 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 3920. -/
private theorem group3920 : (List.range 20).all (fun i ↦ secondStartTest (3920 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 3940. -/
private theorem group3940 : (List.range 20).all (fun i ↦ secondStartTest (3940 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 3960. -/
private theorem group3960 : (List.range 20).all (fun i ↦ secondStartTest (3960 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 3980. -/
private theorem group3980 : (List.range 20).all (fun i ↦ secondStartTest (3980 + i)) = true := by
  decide +kernel

/-- Extend any verified prefix from 3000 to 4000 by joining consecutive groups. -/
theorem second_starts_4000 (h3000 : PhasePrefix secondStartTest 3000) :
    PhasePrefix secondStartTest 4000 := by
  have h3020 : PhasePrefix secondStartTest 3020 := phase_prefix_group h3000 group3000
  have h3040 : PhasePrefix secondStartTest 3040 := phase_prefix_group h3020 group3020
  have h3060 : PhasePrefix secondStartTest 3060 := phase_prefix_group h3040 group3040
  have h3080 : PhasePrefix secondStartTest 3080 := phase_prefix_group h3060 group3060
  have h3100 : PhasePrefix secondStartTest 3100 := phase_prefix_group h3080 group3080
  have h3120 : PhasePrefix secondStartTest 3120 := phase_prefix_group h3100 group3100
  have h3140 : PhasePrefix secondStartTest 3140 := phase_prefix_group h3120 group3120
  have h3160 : PhasePrefix secondStartTest 3160 := phase_prefix_group h3140 group3140
  have h3180 : PhasePrefix secondStartTest 3180 := phase_prefix_group h3160 group3160
  have h3200 : PhasePrefix secondStartTest 3200 := phase_prefix_group h3180 group3180
  have h3220 : PhasePrefix secondStartTest 3220 := phase_prefix_group h3200 group3200
  have h3240 : PhasePrefix secondStartTest 3240 := phase_prefix_group h3220 group3220
  have h3260 : PhasePrefix secondStartTest 3260 := phase_prefix_group h3240 group3240
  have h3280 : PhasePrefix secondStartTest 3280 := phase_prefix_group h3260 group3260
  have h3300 : PhasePrefix secondStartTest 3300 := phase_prefix_group h3280 group3280
  have h3320 : PhasePrefix secondStartTest 3320 := phase_prefix_group h3300 group3300
  have h3340 : PhasePrefix secondStartTest 3340 := phase_prefix_group h3320 group3320
  have h3360 : PhasePrefix secondStartTest 3360 := phase_prefix_group h3340 group3340
  have h3380 : PhasePrefix secondStartTest 3380 := phase_prefix_group h3360 group3360
  have h3400 : PhasePrefix secondStartTest 3400 := phase_prefix_group h3380 group3380
  have h3420 : PhasePrefix secondStartTest 3420 := phase_prefix_group h3400 group3400
  have h3440 : PhasePrefix secondStartTest 3440 := phase_prefix_group h3420 group3420
  have h3460 : PhasePrefix secondStartTest 3460 := phase_prefix_group h3440 group3440
  have h3480 : PhasePrefix secondStartTest 3480 := phase_prefix_group h3460 group3460
  have h3500 : PhasePrefix secondStartTest 3500 := phase_prefix_group h3480 group3480
  have h3520 : PhasePrefix secondStartTest 3520 := phase_prefix_group h3500 group3500
  have h3540 : PhasePrefix secondStartTest 3540 := phase_prefix_group h3520 group3520
  have h3560 : PhasePrefix secondStartTest 3560 := phase_prefix_group h3540 group3540
  have h3580 : PhasePrefix secondStartTest 3580 := phase_prefix_group h3560 group3560
  have h3600 : PhasePrefix secondStartTest 3600 := phase_prefix_group h3580 group3580
  have h3620 : PhasePrefix secondStartTest 3620 := phase_prefix_group h3600 group3600
  have h3640 : PhasePrefix secondStartTest 3640 := phase_prefix_group h3620 group3620
  have h3660 : PhasePrefix secondStartTest 3660 := phase_prefix_group h3640 group3640
  have h3680 : PhasePrefix secondStartTest 3680 := phase_prefix_group h3660 group3660
  have h3700 : PhasePrefix secondStartTest 3700 := phase_prefix_group h3680 group3680
  have h3720 : PhasePrefix secondStartTest 3720 := phase_prefix_group h3700 group3700
  have h3740 : PhasePrefix secondStartTest 3740 := phase_prefix_group h3720 group3720
  have h3760 : PhasePrefix secondStartTest 3760 := phase_prefix_group h3740 group3740
  have h3780 : PhasePrefix secondStartTest 3780 := phase_prefix_group h3760 group3760
  have h3800 : PhasePrefix secondStartTest 3800 := phase_prefix_group h3780 group3780
  have h3820 : PhasePrefix secondStartTest 3820 := phase_prefix_group h3800 group3800
  have h3840 : PhasePrefix secondStartTest 3840 := phase_prefix_group h3820 group3820
  have h3860 : PhasePrefix secondStartTest 3860 := phase_prefix_group h3840 group3840
  have h3880 : PhasePrefix secondStartTest 3880 := phase_prefix_group h3860 group3860
  have h3900 : PhasePrefix secondStartTest 3900 := phase_prefix_group h3880 group3880
  have h3920 : PhasePrefix secondStartTest 3920 := phase_prefix_group h3900 group3900
  have h3940 : PhasePrefix secondStartTest 3940 := phase_prefix_group h3920 group3920
  have h3960 : PhasePrefix secondStartTest 3960 := phase_prefix_group h3940 group3940
  have h3980 : PhasePrefix secondStartTest 3980 := phase_prefix_group h3960 group3960
  have h4000 : PhasePrefix secondStartTest 4000 := phase_prefix_group h3980 group3980
  exact h4000

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
