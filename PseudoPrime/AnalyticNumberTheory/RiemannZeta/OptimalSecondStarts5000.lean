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

/-! # Initial column checks from index 4000 to 4999 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Limit the number of simultaneous kernel reductions of rational expressions.
set_option Elab.async false

/-- Check the 20 columns starting at index 4000. -/
private theorem group4000 : (List.range 20).all (fun i ↦ secondStartTest (4000 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 4020. -/
private theorem group4020 : (List.range 20).all (fun i ↦ secondStartTest (4020 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 4040. -/
private theorem group4040 : (List.range 20).all (fun i ↦ secondStartTest (4040 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 4060. -/
private theorem group4060 : (List.range 20).all (fun i ↦ secondStartTest (4060 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 4080. -/
private theorem group4080 : (List.range 20).all (fun i ↦ secondStartTest (4080 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 4100. -/
private theorem group4100 : (List.range 20).all (fun i ↦ secondStartTest (4100 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 4120. -/
private theorem group4120 : (List.range 20).all (fun i ↦ secondStartTest (4120 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 4140. -/
private theorem group4140 : (List.range 20).all (fun i ↦ secondStartTest (4140 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 4160. -/
private theorem group4160 : (List.range 20).all (fun i ↦ secondStartTest (4160 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 4180. -/
private theorem group4180 : (List.range 20).all (fun i ↦ secondStartTest (4180 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 4200. -/
private theorem group4200 : (List.range 20).all (fun i ↦ secondStartTest (4200 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 4220. -/
private theorem group4220 : (List.range 20).all (fun i ↦ secondStartTest (4220 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 4240. -/
private theorem group4240 : (List.range 20).all (fun i ↦ secondStartTest (4240 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 4260. -/
private theorem group4260 : (List.range 20).all (fun i ↦ secondStartTest (4260 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 4280. -/
private theorem group4280 : (List.range 20).all (fun i ↦ secondStartTest (4280 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 4300. -/
private theorem group4300 : (List.range 20).all (fun i ↦ secondStartTest (4300 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 4320. -/
private theorem group4320 : (List.range 20).all (fun i ↦ secondStartTest (4320 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 4340. -/
private theorem group4340 : (List.range 20).all (fun i ↦ secondStartTest (4340 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 4360. -/
private theorem group4360 : (List.range 20).all (fun i ↦ secondStartTest (4360 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 4380. -/
private theorem group4380 : (List.range 20).all (fun i ↦ secondStartTest (4380 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 4400. -/
private theorem group4400 : (List.range 20).all (fun i ↦ secondStartTest (4400 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 4420. -/
private theorem group4420 : (List.range 20).all (fun i ↦ secondStartTest (4420 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 4440. -/
private theorem group4440 : (List.range 20).all (fun i ↦ secondStartTest (4440 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 4460. -/
private theorem group4460 : (List.range 20).all (fun i ↦ secondStartTest (4460 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 4480. -/
private theorem group4480 : (List.range 20).all (fun i ↦ secondStartTest (4480 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 4500. -/
private theorem group4500 : (List.range 20).all (fun i ↦ secondStartTest (4500 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 4520. -/
private theorem group4520 : (List.range 20).all (fun i ↦ secondStartTest (4520 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 4540. -/
private theorem group4540 : (List.range 20).all (fun i ↦ secondStartTest (4540 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 4560. -/
private theorem group4560 : (List.range 20).all (fun i ↦ secondStartTest (4560 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 4580. -/
private theorem group4580 : (List.range 20).all (fun i ↦ secondStartTest (4580 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 4600. -/
private theorem group4600 : (List.range 20).all (fun i ↦ secondStartTest (4600 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 4620. -/
private theorem group4620 : (List.range 20).all (fun i ↦ secondStartTest (4620 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 4640. -/
private theorem group4640 : (List.range 20).all (fun i ↦ secondStartTest (4640 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 4660. -/
private theorem group4660 : (List.range 20).all (fun i ↦ secondStartTest (4660 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 4680. -/
private theorem group4680 : (List.range 20).all (fun i ↦ secondStartTest (4680 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 4700. -/
private theorem group4700 : (List.range 20).all (fun i ↦ secondStartTest (4700 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 4720. -/
private theorem group4720 : (List.range 20).all (fun i ↦ secondStartTest (4720 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 4740. -/
private theorem group4740 : (List.range 20).all (fun i ↦ secondStartTest (4740 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 4760. -/
private theorem group4760 : (List.range 20).all (fun i ↦ secondStartTest (4760 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 4780. -/
private theorem group4780 : (List.range 20).all (fun i ↦ secondStartTest (4780 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 4800. -/
private theorem group4800 : (List.range 20).all (fun i ↦ secondStartTest (4800 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 4820. -/
private theorem group4820 : (List.range 20).all (fun i ↦ secondStartTest (4820 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 4840. -/
private theorem group4840 : (List.range 20).all (fun i ↦ secondStartTest (4840 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 4860. -/
private theorem group4860 : (List.range 20).all (fun i ↦ secondStartTest (4860 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 4880. -/
private theorem group4880 : (List.range 20).all (fun i ↦ secondStartTest (4880 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 4900. -/
private theorem group4900 : (List.range 20).all (fun i ↦ secondStartTest (4900 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 4920. -/
private theorem group4920 : (List.range 20).all (fun i ↦ secondStartTest (4920 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 4940. -/
private theorem group4940 : (List.range 20).all (fun i ↦ secondStartTest (4940 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 4960. -/
private theorem group4960 : (List.range 20).all (fun i ↦ secondStartTest (4960 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 4980. -/
private theorem group4980 : (List.range 20).all (fun i ↦ secondStartTest (4980 + i)) = true := by
  decide +kernel

/-- Extend any verified prefix from 4000 to 5000 by joining consecutive groups. -/
theorem second_starts_5000 (h4000 : PhasePrefix secondStartTest 4000) :
    PhasePrefix secondStartTest 5000 := by
  have h4020 : PhasePrefix secondStartTest 4020 := phase_prefix_group h4000 group4000
  have h4040 : PhasePrefix secondStartTest 4040 := phase_prefix_group h4020 group4020
  have h4060 : PhasePrefix secondStartTest 4060 := phase_prefix_group h4040 group4040
  have h4080 : PhasePrefix secondStartTest 4080 := phase_prefix_group h4060 group4060
  have h4100 : PhasePrefix secondStartTest 4100 := phase_prefix_group h4080 group4080
  have h4120 : PhasePrefix secondStartTest 4120 := phase_prefix_group h4100 group4100
  have h4140 : PhasePrefix secondStartTest 4140 := phase_prefix_group h4120 group4120
  have h4160 : PhasePrefix secondStartTest 4160 := phase_prefix_group h4140 group4140
  have h4180 : PhasePrefix secondStartTest 4180 := phase_prefix_group h4160 group4160
  have h4200 : PhasePrefix secondStartTest 4200 := phase_prefix_group h4180 group4180
  have h4220 : PhasePrefix secondStartTest 4220 := phase_prefix_group h4200 group4200
  have h4240 : PhasePrefix secondStartTest 4240 := phase_prefix_group h4220 group4220
  have h4260 : PhasePrefix secondStartTest 4260 := phase_prefix_group h4240 group4240
  have h4280 : PhasePrefix secondStartTest 4280 := phase_prefix_group h4260 group4260
  have h4300 : PhasePrefix secondStartTest 4300 := phase_prefix_group h4280 group4280
  have h4320 : PhasePrefix secondStartTest 4320 := phase_prefix_group h4300 group4300
  have h4340 : PhasePrefix secondStartTest 4340 := phase_prefix_group h4320 group4320
  have h4360 : PhasePrefix secondStartTest 4360 := phase_prefix_group h4340 group4340
  have h4380 : PhasePrefix secondStartTest 4380 := phase_prefix_group h4360 group4360
  have h4400 : PhasePrefix secondStartTest 4400 := phase_prefix_group h4380 group4380
  have h4420 : PhasePrefix secondStartTest 4420 := phase_prefix_group h4400 group4400
  have h4440 : PhasePrefix secondStartTest 4440 := phase_prefix_group h4420 group4420
  have h4460 : PhasePrefix secondStartTest 4460 := phase_prefix_group h4440 group4440
  have h4480 : PhasePrefix secondStartTest 4480 := phase_prefix_group h4460 group4460
  have h4500 : PhasePrefix secondStartTest 4500 := phase_prefix_group h4480 group4480
  have h4520 : PhasePrefix secondStartTest 4520 := phase_prefix_group h4500 group4500
  have h4540 : PhasePrefix secondStartTest 4540 := phase_prefix_group h4520 group4520
  have h4560 : PhasePrefix secondStartTest 4560 := phase_prefix_group h4540 group4540
  have h4580 : PhasePrefix secondStartTest 4580 := phase_prefix_group h4560 group4560
  have h4600 : PhasePrefix secondStartTest 4600 := phase_prefix_group h4580 group4580
  have h4620 : PhasePrefix secondStartTest 4620 := phase_prefix_group h4600 group4600
  have h4640 : PhasePrefix secondStartTest 4640 := phase_prefix_group h4620 group4620
  have h4660 : PhasePrefix secondStartTest 4660 := phase_prefix_group h4640 group4640
  have h4680 : PhasePrefix secondStartTest 4680 := phase_prefix_group h4660 group4660
  have h4700 : PhasePrefix secondStartTest 4700 := phase_prefix_group h4680 group4680
  have h4720 : PhasePrefix secondStartTest 4720 := phase_prefix_group h4700 group4700
  have h4740 : PhasePrefix secondStartTest 4740 := phase_prefix_group h4720 group4720
  have h4760 : PhasePrefix secondStartTest 4760 := phase_prefix_group h4740 group4740
  have h4780 : PhasePrefix secondStartTest 4780 := phase_prefix_group h4760 group4760
  have h4800 : PhasePrefix secondStartTest 4800 := phase_prefix_group h4780 group4780
  have h4820 : PhasePrefix secondStartTest 4820 := phase_prefix_group h4800 group4800
  have h4840 : PhasePrefix secondStartTest 4840 := phase_prefix_group h4820 group4820
  have h4860 : PhasePrefix secondStartTest 4860 := phase_prefix_group h4840 group4840
  have h4880 : PhasePrefix secondStartTest 4880 := phase_prefix_group h4860 group4860
  have h4900 : PhasePrefix secondStartTest 4900 := phase_prefix_group h4880 group4880
  have h4920 : PhasePrefix secondStartTest 4920 := phase_prefix_group h4900 group4900
  have h4940 : PhasePrefix secondStartTest 4940 := phase_prefix_group h4920 group4920
  have h4960 : PhasePrefix secondStartTest 4960 := phase_prefix_group h4940 group4940
  have h4980 : PhasePrefix secondStartTest 4980 := phase_prefix_group h4960 group4960
  have h5000 : PhasePrefix secondStartTest 5000 := phase_prefix_group h4980 group4980
  exact h5000

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
