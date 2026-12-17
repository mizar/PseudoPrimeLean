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

/-! # Power credits through 2588881 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem point2411809 : PowerPoint 2411809 1469 (3785161 / 100000000) := by
  exact
    power_point 1553 2 2411809 1469 11 21 (3785161 / 100000000) (36739719 / 5000000)
      (1553000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point2430481 : PowerPoint 2430481 1470 (377257207 / 10000000000) := by
  exact
    power_point 1559 2 2430481 1470 11 21 (377257207 / 10000000000) (45948749 / 6250000)
      (1559000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point2455489 : PowerPoint 2455489 1471 (187796253 / 5000000000) := by
  exact
    power_point 1567 2 2455489 1471 11 21 (187796253 / 5000000000) (367845911 / 50000000)
      (1567000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point2468041 : PowerPoint 2468041 1471 (187383007 / 5000000000) := by
  exact
    power_point 1571 2 2468041 1471 11 21 (187383007 / 5000000000) (735946761 / 100000000)
      (1571000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point2476099 : PowerPoint 2476099 1472 (37423857 / 2500000000) := by
  exact
    power_point 19 5 2476099 1472 4 21 (37423857 / 2500000000) (58888779 / 20000000)
      (1573562519 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point2493241 : PowerPoint 2493241 1472 (373124609 / 10000000000) := by
  exact
    power_point 1579 2 2493241 1472 11 21 (373124609 / 10000000000) (736454699 / 100000000)
      (1579000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point2505889 : PowerPoint 2505889 1473 (372309641 / 10000000000) := by
  exact
    power_point 1583 2 2505889 1473 11 21 (372309641 / 10000000000) (736707703 / 100000000)
      (1583000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point2550409 : PowerPoint 2550409 1475 (369486893 / 10000000000) := by
  exact
    power_point 1597 2 2550409 1475 11 21 (369486893 / 10000000000) (184397053 / 25000000)
      (1597000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point2563201 : PowerPoint 2563201 1475 (368688753 / 10000000000) := by
  exact
    power_point 1601 2 2563201 1475 11 21 (368688753 / 10000000000) (737838369 / 100000000)
      (1601000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point2571353 : PowerPoint 2571353 1475 (122727689 / 5000000000) := by
  exact
    power_point 137 3 2571353 1475 7 21 (122727689 / 5000000000) (49199809 / 10000000)
      (100221493 / 62500) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point2582449 : PowerPoint 2582449 1476 (367498411 / 10000000000) := by
  exact
    power_point 1607 2 2582449 1476 11 21 (367498411 / 10000000000) (369106217 / 50000000)
      (1607000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point2588881 : PowerPoint 2588881 1476 (45887931 / 1250000000) := by
  exact
    power_point 1609 2 2588881 1476 11 21 (45887931 / 1250000000) (184584203 / 25000000)
      (1609000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

/-- On row 0, collect the positive credits for powers above 2399401
through 2588881. Both endpoint lags are checked at every step. -/
theorem power_0_2588881 :
    PowerBlock midRow0 2399401 2588881 (1230946791993203 / 100000000000000000000) := by
  have h := PowerBlock.start midRow0 2399401
  have h :=
    h.step
      (point2411809.credit mid_row_0_valid (by decide +kernel) (82667 / 2500000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (312907904387 / 250000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point2430481.credit mid_row_0_valid (by decide +kernel) (162387 / 5000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (123843246950509 / 50000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point2455489.credit mid_row_0_valid (by decide +kernel) (317637 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (18349428536467 / 5000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point2468041.credit mid_row_0_valid (by decide +kernel) (317637 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (243014061559129 / 50000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point2476099.credit mid_row_0_valid (by decide +kernel) (154693 / 5000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (266170896402733 / 50000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point2493241.credit mid_row_0_valid (by decide +kernel) (154693 / 5000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (32389066154277 / 5000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point2505889.credit mid_row_0_valid (by decide +kernel) (300153 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (759531178760613 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point2550409.credit mid_row_0_valid (by decide +kernel) (279247 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (107838660646273 / 12500000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point2563201.credit mid_row_0_valid (by decide +kernel) (279247 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (38626580535167 / 4000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point2571353.credit mid_row_0_valid (by decide +kernel) (279247 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (1034207191319541 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point2582449.credit mid_row_0_valid (by decide +kernel) (133909 / 5000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (1132629880756739 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point2588881.credit mid_row_0_valid (by decide +kernel) (133909 / 5000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (1230946791993203 / 100000000000000000000) (by decide +kernel)
  exact h.extend (by decide)

/-- On row 1, collect the positive credits for powers above 2399401
through 2588881. Both endpoint lags are checked at every step. -/
theorem power_1_2588881 :
    PowerBlock midRow1 2399401 2588881 (1298930389530981 / 100000000000000000000) := by
  have h := PowerBlock.start midRow1 2399401
  have h :=
    h.step
      (point2411809.credit mid_row_1_valid (by decide +kernel) (269943 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (1021777715823 / 1000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point2430481.credit mid_row_1_valid (by decide +kernel) (143459 / 5000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (105209827450163 / 50000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point2455489.credit mid_row_1_valid (by decide +kernel) (301343 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (80900456858971 / 25000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point2468041.credit mid_row_1_valid (by decide +kernel) (301343 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (218267471196343 / 50000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point2476099.credit mid_row_1_valid (by decide +kernel) (3133 / 100000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (241717259992543 / 50000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point2493241.credit mid_row_1_valid (by decide +kernel) (3133 / 100000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (300167229992393 / 50000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point2505889.credit mid_row_1_valid (by decide +kernel) (161439 / 5000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (11258516441431 / 1562500000000000000) (by decide +kernel)
  have h :=
    h.step
      (point2550409.credit mid_row_1_valid (by decide +kernel) (335303 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (844435115935163 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point2563201.credit mid_row_1_valid (by decide +kernel) (335303 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (484028780441161 / 50000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point2571353.credit mid_row_1_valid (by decide +kernel) (335303 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (65647467843241 / 6250000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point2582449.credit mid_row_1_valid (by decide +kernel) (2707 / 80000000) (by decide +kernel)
        (by decide +kernel))
      (by decide) (1174711760313981 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point2588881.credit mid_row_1_valid (by decide +kernel) (2707 / 80000000) (by decide +kernel)
        (by decide +kernel))
      (by decide) (1298930389530981 / 100000000000000000000) (by decide +kernel)
  exact h.extend (by decide)

/-- On row 2, collect the positive credits for powers above 2399401
through 2588881. Both endpoint lags are checked at every step. -/
theorem power_2_2588881 :
    PowerBlock midRow2 2399401 2588881 (65007584234391 / 12500000000000000000) := by
  have h := PowerBlock.start midRow2 2399401
  have h :=
    h.step
      (point2430481.credit mid_row_2_valid (by decide +kernel) (5607 / 2500000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (2115281159649 / 25000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point2455489.credit mid_row_2_valid (by decide +kernel) (62911 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (16045012391781 / 50000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point2468041.credit mid_row_2_valid (by decide +kernel) (62911 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (13916732372579 / 25000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point2476099.credit mid_row_2_valid (by decide +kernel) (25207 / 2500000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (707604201047 / 1000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point2493241.credit mid_row_2_valid (by decide +kernel) (25207 / 2500000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (13547728522619 / 12500000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point2505889.credit mid_row_2_valid (by decide +kernel) (136101 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (159053542630693 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point2550409.credit mid_row_2_valid (by decide +kernel) (99259 / 5000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (232403341655267 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point2563201.credit mid_row_2_valid (by decide +kernel) (99259 / 5000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (305594695523321 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point2571353.credit mid_row_2_valid (by decide +kernel) (99259 / 5000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (113383042001 / 32000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point2582449.credit mid_row_2_valid (by decide +kernel) (225617 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (13663621726491 / 3125000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point2588881.credit mid_row_2_valid (by decide +kernel) (225617 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (65007584234391 / 12500000000000000000) (by decide +kernel)
  exact h.extend (by decide)

end PseudoPrime.PrimeTestBounds.MillerRabin
