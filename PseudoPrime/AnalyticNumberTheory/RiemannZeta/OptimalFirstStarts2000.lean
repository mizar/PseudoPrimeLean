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

/-! # Initial column checks from index 1000 to 1999 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Limit the number of simultaneous kernel reductions of rational expressions.
set_option Elab.async false

/-- Check the 20 columns starting at index 1000. -/
private theorem group1000 : (List.range 20).all (fun i ↦ firstStartTest (1000 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 1020. -/
private theorem group1020 : (List.range 20).all (fun i ↦ firstStartTest (1020 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 1040. -/
private theorem group1040 : (List.range 20).all (fun i ↦ firstStartTest (1040 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 1060. -/
private theorem group1060 : (List.range 20).all (fun i ↦ firstStartTest (1060 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 1080. -/
private theorem group1080 : (List.range 20).all (fun i ↦ firstStartTest (1080 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 1100. -/
private theorem group1100 : (List.range 20).all (fun i ↦ firstStartTest (1100 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 1120. -/
private theorem group1120 : (List.range 20).all (fun i ↦ firstStartTest (1120 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 1140. -/
private theorem group1140 : (List.range 20).all (fun i ↦ firstStartTest (1140 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 1160. -/
private theorem group1160 : (List.range 20).all (fun i ↦ firstStartTest (1160 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 1180. -/
private theorem group1180 : (List.range 20).all (fun i ↦ firstStartTest (1180 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 1200. -/
private theorem group1200 : (List.range 20).all (fun i ↦ firstStartTest (1200 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 1220. -/
private theorem group1220 : (List.range 20).all (fun i ↦ firstStartTest (1220 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 1240. -/
private theorem group1240 : (List.range 20).all (fun i ↦ firstStartTest (1240 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 1260. -/
private theorem group1260 : (List.range 20).all (fun i ↦ firstStartTest (1260 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 1280. -/
private theorem group1280 : (List.range 20).all (fun i ↦ firstStartTest (1280 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 1300. -/
private theorem group1300 : (List.range 20).all (fun i ↦ firstStartTest (1300 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 1320. -/
private theorem group1320 : (List.range 20).all (fun i ↦ firstStartTest (1320 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 1340. -/
private theorem group1340 : (List.range 20).all (fun i ↦ firstStartTest (1340 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 1360. -/
private theorem group1360 : (List.range 20).all (fun i ↦ firstStartTest (1360 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 1380. -/
private theorem group1380 : (List.range 20).all (fun i ↦ firstStartTest (1380 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 1400. -/
private theorem group1400 : (List.range 20).all (fun i ↦ firstStartTest (1400 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 1420. -/
private theorem group1420 : (List.range 20).all (fun i ↦ firstStartTest (1420 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 1440. -/
private theorem group1440 : (List.range 20).all (fun i ↦ firstStartTest (1440 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 1460. -/
private theorem group1460 : (List.range 20).all (fun i ↦ firstStartTest (1460 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 1480. -/
private theorem group1480 : (List.range 20).all (fun i ↦ firstStartTest (1480 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 1500. -/
private theorem group1500 : (List.range 20).all (fun i ↦ firstStartTest (1500 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 1520. -/
private theorem group1520 : (List.range 20).all (fun i ↦ firstStartTest (1520 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 1540. -/
private theorem group1540 : (List.range 20).all (fun i ↦ firstStartTest (1540 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 1560. -/
private theorem group1560 : (List.range 20).all (fun i ↦ firstStartTest (1560 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 1580. -/
private theorem group1580 : (List.range 20).all (fun i ↦ firstStartTest (1580 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 1600. -/
private theorem group1600 : (List.range 20).all (fun i ↦ firstStartTest (1600 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 1620. -/
private theorem group1620 : (List.range 20).all (fun i ↦ firstStartTest (1620 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 1640. -/
private theorem group1640 : (List.range 20).all (fun i ↦ firstStartTest (1640 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 1660. -/
private theorem group1660 : (List.range 20).all (fun i ↦ firstStartTest (1660 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 1680. -/
private theorem group1680 : (List.range 20).all (fun i ↦ firstStartTest (1680 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 1700. -/
private theorem group1700 : (List.range 20).all (fun i ↦ firstStartTest (1700 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 1720. -/
private theorem group1720 : (List.range 20).all (fun i ↦ firstStartTest (1720 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 1740. -/
private theorem group1740 : (List.range 20).all (fun i ↦ firstStartTest (1740 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 1760. -/
private theorem group1760 : (List.range 20).all (fun i ↦ firstStartTest (1760 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 1780. -/
private theorem group1780 : (List.range 20).all (fun i ↦ firstStartTest (1780 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 1800. -/
private theorem group1800 : (List.range 20).all (fun i ↦ firstStartTest (1800 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 1820. -/
private theorem group1820 : (List.range 20).all (fun i ↦ firstStartTest (1820 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 1840. -/
private theorem group1840 : (List.range 20).all (fun i ↦ firstStartTest (1840 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 1860. -/
private theorem group1860 : (List.range 20).all (fun i ↦ firstStartTest (1860 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 1880. -/
private theorem group1880 : (List.range 20).all (fun i ↦ firstStartTest (1880 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 1900. -/
private theorem group1900 : (List.range 20).all (fun i ↦ firstStartTest (1900 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 1920. -/
private theorem group1920 : (List.range 20).all (fun i ↦ firstStartTest (1920 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 1940. -/
private theorem group1940 : (List.range 20).all (fun i ↦ firstStartTest (1940 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 1960. -/
private theorem group1960 : (List.range 20).all (fun i ↦ firstStartTest (1960 + i)) = true := by
  decide +kernel

/-- Check the 20 columns starting at index 1980. -/
private theorem group1980 : (List.range 20).all (fun i ↦ firstStartTest (1980 + i)) = true := by
  decide +kernel

/-- Extend any verified prefix from 1000 to 2000 by joining consecutive groups. -/
theorem first_starts_2000 (h1000 : PhasePrefix firstStartTest 1000) :
    PhasePrefix firstStartTest 2000 := by
  have h1020 : PhasePrefix firstStartTest 1020 := phase_prefix_group h1000 group1000
  have h1040 : PhasePrefix firstStartTest 1040 := phase_prefix_group h1020 group1020
  have h1060 : PhasePrefix firstStartTest 1060 := phase_prefix_group h1040 group1040
  have h1080 : PhasePrefix firstStartTest 1080 := phase_prefix_group h1060 group1060
  have h1100 : PhasePrefix firstStartTest 1100 := phase_prefix_group h1080 group1080
  have h1120 : PhasePrefix firstStartTest 1120 := phase_prefix_group h1100 group1100
  have h1140 : PhasePrefix firstStartTest 1140 := phase_prefix_group h1120 group1120
  have h1160 : PhasePrefix firstStartTest 1160 := phase_prefix_group h1140 group1140
  have h1180 : PhasePrefix firstStartTest 1180 := phase_prefix_group h1160 group1160
  have h1200 : PhasePrefix firstStartTest 1200 := phase_prefix_group h1180 group1180
  have h1220 : PhasePrefix firstStartTest 1220 := phase_prefix_group h1200 group1200
  have h1240 : PhasePrefix firstStartTest 1240 := phase_prefix_group h1220 group1220
  have h1260 : PhasePrefix firstStartTest 1260 := phase_prefix_group h1240 group1240
  have h1280 : PhasePrefix firstStartTest 1280 := phase_prefix_group h1260 group1260
  have h1300 : PhasePrefix firstStartTest 1300 := phase_prefix_group h1280 group1280
  have h1320 : PhasePrefix firstStartTest 1320 := phase_prefix_group h1300 group1300
  have h1340 : PhasePrefix firstStartTest 1340 := phase_prefix_group h1320 group1320
  have h1360 : PhasePrefix firstStartTest 1360 := phase_prefix_group h1340 group1340
  have h1380 : PhasePrefix firstStartTest 1380 := phase_prefix_group h1360 group1360
  have h1400 : PhasePrefix firstStartTest 1400 := phase_prefix_group h1380 group1380
  have h1420 : PhasePrefix firstStartTest 1420 := phase_prefix_group h1400 group1400
  have h1440 : PhasePrefix firstStartTest 1440 := phase_prefix_group h1420 group1420
  have h1460 : PhasePrefix firstStartTest 1460 := phase_prefix_group h1440 group1440
  have h1480 : PhasePrefix firstStartTest 1480 := phase_prefix_group h1460 group1460
  have h1500 : PhasePrefix firstStartTest 1500 := phase_prefix_group h1480 group1480
  have h1520 : PhasePrefix firstStartTest 1520 := phase_prefix_group h1500 group1500
  have h1540 : PhasePrefix firstStartTest 1540 := phase_prefix_group h1520 group1520
  have h1560 : PhasePrefix firstStartTest 1560 := phase_prefix_group h1540 group1540
  have h1580 : PhasePrefix firstStartTest 1580 := phase_prefix_group h1560 group1560
  have h1600 : PhasePrefix firstStartTest 1600 := phase_prefix_group h1580 group1580
  have h1620 : PhasePrefix firstStartTest 1620 := phase_prefix_group h1600 group1600
  have h1640 : PhasePrefix firstStartTest 1640 := phase_prefix_group h1620 group1620
  have h1660 : PhasePrefix firstStartTest 1660 := phase_prefix_group h1640 group1640
  have h1680 : PhasePrefix firstStartTest 1680 := phase_prefix_group h1660 group1660
  have h1700 : PhasePrefix firstStartTest 1700 := phase_prefix_group h1680 group1680
  have h1720 : PhasePrefix firstStartTest 1720 := phase_prefix_group h1700 group1700
  have h1740 : PhasePrefix firstStartTest 1740 := phase_prefix_group h1720 group1720
  have h1760 : PhasePrefix firstStartTest 1760 := phase_prefix_group h1740 group1740
  have h1780 : PhasePrefix firstStartTest 1780 := phase_prefix_group h1760 group1760
  have h1800 : PhasePrefix firstStartTest 1800 := phase_prefix_group h1780 group1780
  have h1820 : PhasePrefix firstStartTest 1820 := phase_prefix_group h1800 group1800
  have h1840 : PhasePrefix firstStartTest 1840 := phase_prefix_group h1820 group1820
  have h1860 : PhasePrefix firstStartTest 1860 := phase_prefix_group h1840 group1840
  have h1880 : PhasePrefix firstStartTest 1880 := phase_prefix_group h1860 group1860
  have h1900 : PhasePrefix firstStartTest 1900 := phase_prefix_group h1880 group1880
  have h1920 : PhasePrefix firstStartTest 1920 := phase_prefix_group h1900 group1900
  have h1940 : PhasePrefix firstStartTest 1940 := phase_prefix_group h1920 group1920
  have h1960 : PhasePrefix firstStartTest 1960 := phase_prefix_group h1940 group1940
  have h1980 : PhasePrefix firstStartTest 1980 := phase_prefix_group h1960 group1960
  have h2000 : PhasePrefix firstStartTest 2000 := phase_prefix_group h1980 group1980
  exact h2000

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
