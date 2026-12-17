/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortPowerBlock
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidRow00
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidRow01
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidRow02
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidRow00
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidRow01
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidRow02

/-! # Power credits through 2399401 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem point2193361 : PowerPoint 2193361 1460 (78870739 / 2000000000) := by
  exact
    power_point 1481 2 2193361 1460 11 21 (78870739 / 2000000000) (730047279 / 100000000)
      (1481000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point2199289 : PowerPoint 2199289 1460 (196947331 / 5000000000) := by
  exact
    power_point 1483 2 2199289 1460 11 21 (196947331 / 5000000000) (91272779 / 12500000)
      (1483000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point2211169 : PowerPoint 2211169 1460 (49122501 / 1250000000) := by
  exact
    power_point 1487 2 2211169 1460 11 21 (49122501 / 1250000000) (91306449 / 12500000)
      (1487000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point2217121 : PowerPoint 2217121 1461 (392524379 / 10000000000) := by
  exact
    power_point 1489 2 2217121 1461 11 21 (392524379 / 10000000000) (730586001 / 100000000)
      (1489000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point2229049 : PowerPoint 2229049 1461 (391616491 / 10000000000) := by
  exact
    power_point 1493 2 2229049 1461 11 21 (391616491 / 10000000000) (730854277 / 100000000)
      (1493000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point2247001 : PowerPoint 2247001 1462 (195131513 / 5000000000) := by
  exact
    power_point 1499 2 2247001 1462 11 21 (195131513 / 5000000000) (731255347 / 100000000)
      (1499000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point2248091 : PowerPoint 2248091 1462 (52024179 / 2000000000) := by
  exact
    power_point 131 3 2248091 1462 7 21 (52024179 / 2000000000) (48751973 / 10000000)
      (374840883 / 250000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point2283121 : PowerPoint 2283121 1464 (387585807 / 10000000000) := by
  exact
    power_point 1511 2 2283121 1464 11 21 (387585807 / 10000000000) (366026347 / 50000000)
      (1511000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point2319529 : PowerPoint 2319529 1465 (192473731 / 5000000000) := by
  exact
    power_point 1523 2 2319529 1465 11 21 (192473731 / 5000000000) (732843733 / 100000000)
      (1523000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point2343961 : PowerPoint 2343961 1466 (191604869 / 5000000000) := by
  exact
    power_point 1531 2 2343961 1466 11 21 (191604869 / 5000000000) (733367637 / 100000000)
      (1531000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point2380849 : PowerPoint 2380849 1468 (380634287 / 10000000000) := by
  exact
    power_point 1543 2 2380849 1468 11 21 (380634287 / 10000000000) (734148383 / 100000000)
      (1543000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point2399401 : PowerPoint 2399401 1469 (379360351 / 10000000000) := by
  exact
    power_point 1549 2 2399401 1469 11 21 (379360351 / 10000000000) (367268241 / 50000000)
      (1549000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

/-- On row 0, collect the positive credits for powers above 2163841
through 2399401. Both endpoint lags are checked at every step. -/
theorem power_0_2399401 :
    PowerBlock midRow0 2163841 2399401 (1434482203401561 / 100000000000000000000) := by
  have h := PowerBlock.start midRow0 2163841
  have h :=
    h.step
      (point2193361.credit mid_row_0_valid (by decide +kernel) (293023 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (23110940553997 / 20000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point2199289.credit mid_row_0_valid (by decide +kernel) (293023 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (230974898313211 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point2211169.credit mid_row_0_valid (by decide +kernel) (293023 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (69225415839479 / 20000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point2217121.credit mid_row_0_valid (by decide +kernel) (306457 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (233209461406299 / 50000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point2229049.credit mid_row_0_valid (by decide +kernel) (306457 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (117286507558997 / 20000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point2247001.credit mid_row_0_valid (by decide +kernel) (63493 / 2000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (28413095573763 / 4000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point2248091.credit mid_row_0_valid (by decide +kernel) (63493 / 2000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (3171626677101 / 400000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point2283121.credit mid_row_0_valid (by decide +kernel) (33257 / 1000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (23045152027731 / 2500000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point2319529.credit mid_row_0_valid (by decide +kernel) (539 / 16000000) (by decide +kernel)
        (by decide +kernel))
      (by decide) (105148525737049 / 10000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point2343961.credit mid_row_0_valid (by decide +kernel) (169583 / 5000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (590728485684499 / 50000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point2380849.credit mid_row_0_valid (by decide +kernel) (67037 / 2000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (1309039874857093 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point2399401.credit mid_row_0_valid (by decide +kernel) (82667 / 2500000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (1434482203401561 / 100000000000000000000) (by decide +kernel)
  exact h.extend (by decide)

/-- On row 1, collect the positive credits for powers above 2163841
through 2399401. Both endpoint lags are checked at every step. -/
theorem power_1_2399401 :
    PowerBlock midRow1 2163841 2399401 (478228992818071 / 100000000000000000000) := by
  have h := PowerBlock.start midRow1 2163841
  have h :=
    h.step
      (point2217121.credit mid_row_1_valid (by decide +kernel) (37609 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (14762449369811 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point2229049.credit mid_row_1_valid (by decide +kernel) (37609 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (2949075397983 / 10000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point2247001.credit mid_row_1_valid (by decide +kernel) (4753 / 625000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (29584738290539 / 50000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point2248091.credit mid_row_1_valid (by decide +kernel) (4753 / 625000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (39475575202019 / 50000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point2283121.credit mid_row_1_valid (by decide +kernel) (14501 / 1000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (33788742069277 / 25000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point2319529.credit mid_row_1_valid (by decide +kernel) (43859 / 2500000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (10134430561027 / 5000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point2343961.credit mid_row_1_valid (by decide +kernel) (20313 / 1000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (219164066641 / 78125000000000000) (by decide +kernel)
  have h :=
    h.step
      (point2380849.credit mid_row_1_valid (by decide +kernel) (125177 / 5000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (187911660794039 / 50000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point2399401.credit mid_row_1_valid (by decide +kernel) (269943 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (478228992818071 / 100000000000000000000) (by decide +kernel)
  exact h.extend (by decide)

/-- On row 2, collect the positive credits for powers above 2163841
through 2399401. Both endpoint lags are checked at every step. -/
theorem power_2_2399401 : PowerBlock midRow2 2163841 2399401 (0) := by
  have h := PowerBlock.start midRow2 2163841
  exact h.extend (by decide)

end PseudoPrime.PrimeTestBounds.MillerRabin
