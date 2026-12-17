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

/-! # Power credits through 1510441 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem point1352569 : PowerPoint 1352569 1411 (242777579 / 5000000000) := by
  exact
    power_point 1163 2 1352569 1411 10 20 (242777579 / 5000000000) (705875813 / 100000000)
      (1163000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point1371241 : PowerPoint 1371241 1413 (48270629 / 1000000000) := by
  exact
    power_point 1171 2 1371241 1413 10 20 (48270629 / 1000000000) (353280667 / 50000000)
      (1171000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point1394761 : PowerPoint 1394761 1414 (2994969 / 62500000) := by
  exact
    power_point 1181 2 1394761 1414 10 20 (2994969 / 62500000) (707411679 / 100000000)
      (1181000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point1408969 : PowerPoint 1408969 1415 (477114363 / 10000000000) := by
  exact
    power_point 1187 2 1408969 1415 10 21 (477114363 / 10000000000) (707918437 / 100000000)
      (1187000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point1419857 : PowerPoint 1419857 1416 (95107981 / 5000000000) := by
  exact
    power_point 17 5 1419857 1416 4 21 (95107981 / 5000000000) (70830333 / 25000000)
      (595788763 / 500000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point1423249 : PowerPoint 1423249 1416 (475052901 / 10000000000) := by
  exact
    power_point 1193 2 1423249 1416 10 21 (475052901 / 10000000000) (8855283 / 1250000)
      (1193000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point1442401 : PowerPoint 1442401 1418 (118083427 / 2500000000) := by
  exact
    power_point 1201 2 1442401 1418 10 21 (118083427 / 2500000000) (35454549 / 5000000)
      (1201000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point1442897 : PowerPoint 1442897 1418 (314842643 / 10000000000) := by
  exact
    power_point 113 3 1442897 1418 7 21 (314842643 / 10000000000) (472738779 / 100000000)
      (1201206477 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point1471369 : PowerPoint 1471369 1420 (234158347 / 5000000000) := by
  exact
    power_point 1213 2 1471369 1420 10 21 (234158347 / 5000000000) (177521297 / 25000000)
      (1213000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point1481089 : PowerPoint 1481089 1420 (466993857 / 10000000000) := by
  exact
    power_point 1217 2 1481089 1420 10 21 (466993857 / 10000000000) (710414407 / 100000000)
      (1217000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point1495729 : PowerPoint 1495729 1421 (465024503 / 10000000000) := by
  exact
    power_point 1223 2 1495729 1421 10 21 (465024503 / 10000000000) (710906211 / 100000000)
      (1223000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point1510441 : PowerPoint 1510441 1422 (463072811 / 10000000000) := by
  exact
    power_point 1229 2 1510441 1422 10 21 (463072811 / 10000000000) (88924451 / 12500000)
      (1229000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

/-- On row 0, collect the positive credits for powers above 1329409
through 1510441. Both endpoint lags are checked at every step. -/
theorem power_0_1510441 :
    PowerBlock midRow0 1329409 1510441 (366082085707361 / 50000000000000000000) := by
  have h := PowerBlock.start midRow0 1329409
  have h :=
    h.step
      (point1352569.credit mid_row_0_valid (by decide +kernel) (921049 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (223610046360371 / 50000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point1371241.credit mid_row_0_valid (by decide +kernel) (8103 / 200000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (321394273057121 / 50000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point1394761.credit mid_row_0_valid (by decide +kernel) (11657 / 625000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (366082085707361 / 50000000000000000000) (by decide +kernel)
  exact h.extend (by decide)

/-- On row 1, collect the positive credits for powers above 1329409
through 1510441. Both endpoint lags are checked at every step. -/
theorem power_1_1510441 :
    PowerBlock midRow1 1329409 1510441 (1218544558977111 / 10000000000000000000) := by
  have h := PowerBlock.start midRow1 1329409
  have h :=
    h.step
      (point1352569.credit mid_row_1_valid (by decide +kernel) (2604651 / 5000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (632350863919929 / 25000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point1371241.credit mid_row_1_valid (by decide +kernel) (4019749 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (2234880791100463 / 50000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point1394761.credit mid_row_1_valid (by decide +kernel) (3486683 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (3070281390926623 / 50000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point1408969.credit mid_row_1_valid (by decide +kernel) (1496321 / 5000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (1892098815842573 / 25000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point1419857.credit mid_row_1_valid (by decide +kernel) (2536053 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (4025396512224139 / 50000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point1423249.credit mid_row_1_valid (by decide +kernel) (2536053 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (9255552359188031 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point1442401.credit mid_row_1_valid (by decide +kernel) (1729 / 10000000) (by decide +kernel)
        (by decide +kernel))
      (by decide) (10072217340320031 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point1442897.credit mid_row_1_valid (by decide +kernel) (1729 / 10000000) (by decide +kernel)
        (by decide +kernel))
      (by decide) (10616580270067031 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point1471369.credit mid_row_1_valid (by decide +kernel) (1053217 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (11109819373571629 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point1481089.credit mid_row_1_valid (by decide +kernel) (1053217 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (5800832621329799 / 50000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point1495729.credit mid_row_1_valid (by decide +kernel) (760781 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (11955447049076441 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point1510441.credit mid_row_1_valid (by decide +kernel) (496679 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (1218544558977111 / 10000000000000000000) (by decide +kernel)
  exact h.extend (by decide)

/-- On row 2, collect the positive credits for powers above 1329409
through 1510441. Both endpoint lags are checked at every step. -/
theorem power_2_1510441 :
    PowerBlock midRow2 1329409 1510441 (8599908004021849 / 20000000000000000000) := by
  have h := PowerBlock.start midRow2 1329409
  have h :=
    h.step
      (point1352569.credit mid_row_2_valid (by decide +kernel) (3429239 / 2500000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (832542342232381 / 12500000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point1371241.credit mid_row_2_valid (by decide +kernel) (11555873 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (6119215660700109 / 50000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point1394761.credit mid_row_2_valid (by decide +kernel) (5280281 / 5000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (8649500125706349 / 50000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point1408969.credit mid_row_2_valid (by decide +kernel) (9619921 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (21888802731438021 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point1419857.credit mid_row_2_valid (by decide +kernel) (8732329 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (23549831092673519 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point1423249.credit mid_row_2_valid (by decide +kernel) (8732329 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (6924537329152487 / 25000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point1442401.credit mid_row_2_valid (by decide +kernel) (710981 / 1000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (7764088059271357 / 25000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point1442897.credit mid_row_2_valid (by decide +kernel) (710981 / 1000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (16647411804356629 / 50000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point1471369.credit mid_row_2_valid (by decide +kernel) (5680043 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (359548825682511 / 1000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point1481089.credit mid_row_2_valid (by decide +kernel) (5680043 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (38607427756746951 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point1495729.credit mid_row_2_valid (by decide +kernel) (2516699 / 5000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (8189616232019629 / 20000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point1510441.credit mid_row_2_valid (by decide +kernel) (44301 / 100000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (8599908004021849 / 20000000000000000000) (by decide +kernel)
  exact h.extend (by decide)

end PseudoPrime.PrimeTestBounds.MillerRabin
