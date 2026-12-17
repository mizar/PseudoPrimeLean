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

/-! # Power credits through 769129 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem point674041 : PowerPoint 674041 1342 (653887753 / 10000000000) := by
  exact
    power_point 821 2 674041 1342 10 19 (653887753 / 10000000000) (167763077 / 25000000)
      (821000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point677329 : PowerPoint 677329 1342 (652535229 / 10000000000) := by
  exact
    power_point 823 2 677329 1342 10 19 (652535229 / 10000000000) (335647809 / 50000000)
      (823000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point683929 : PowerPoint 683929 1343 (649848093 / 10000000000) := by
  exact
    power_point 827 2 683929 1343 10 19 (649848093 / 10000000000) (671780467 / 100000000)
      (827000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point687241 : PowerPoint 687241 1344 (648513401 / 10000000000) := by
  exact
    power_point 829 2 687241 1344 10 19 (648513401 / 10000000000) (672022013 / 100000000)
      (829000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point703921 : PowerPoint 703921 1346 (8024089 / 125000000) := by
  exact
    power_point 839 2 703921 1346 10 20 (8024089 / 125000000) (168305267 / 25000000)
      (839000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point704969 : PowerPoint 704969 1346 (427680449 / 10000000000) := by
  exact
    power_point 89 3 704969 1346 7 20 (427680449 / 10000000000) (224431817 / 50000000)
      (839624321 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point707281 : PowerPoint 707281 1346 (40039189 / 1250000000) := by
  exact
    power_point 29 4 707281 1346 5 20 (40039189 / 1250000000) (16836479 / 5000000)
      (841000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point727609 : PowerPoint 727609 1349 (632943447 / 10000000000) := by
  exact
    power_point 853 2 727609 1349 10 20 (632943447 / 10000000000) (42179747 / 6250000)
      (853000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point734449 : PowerPoint 734449 1350 (630425939 / 10000000000) := by
  exact
    power_point 857 2 734449 1350 10 20 (630425939 / 10000000000) (675343789 / 100000000)
      (857000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point737881 : PowerPoint 737881 1351 (39323451 / 625000000) := by
  exact
    power_point 859 2 737881 1351 10 20 (39323451 / 625000000) (67557689 / 10000000)
      (859000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point744769 : PowerPoint 744769 1352 (125337931 / 2000000000) := by
  exact
    power_point 863 2 744769 1352 10 20 (125337931 / 2000000000) (676041467 / 100000000)
      (863000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point769129 : PowerPoint 769129 1355 (154538357 / 2500000000) := by
  exact
    power_point 877 2 769129 1355 10 20 (154538357 / 2500000000) (677650697 / 100000000)
      (877000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

/-- On row 0, collect the positive credits for powers above 657721
through 769129. Both endpoint lags are checked at every step. -/
theorem power_0_769129 :
    PowerBlock midRow0 657721 769129 (515680899014006443 / 50000000000000000000) := by
  have h := PowerBlock.start midRow0 657721
  have h :=
    h.step
      (point674041.credit mid_row_0_valid (by decide +kernel) (21470547 / 1250000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (14039327733510891 / 12500000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point677329.credit mid_row_0_valid (by decide +kernel) (21470547 / 1250000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (14024808018455577 / 6250000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point683929.credit mid_row_0_valid (by decide +kernel) (33216713 / 2000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (332326016289180777 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point687241.credit mid_row_0_valid (by decide +kernel) (80260789 / 5000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (87285282154369511 / 20000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point703921.credit mid_row_0_valid (by decide +kernel) (74875413 / 5000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (21302221088945947 / 4000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point704969.credit mid_row_0_valid (by decide +kernel) (74875413 / 5000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (596601027725449549 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point707281.credit mid_row_0_valid (by decide +kernel) (74875413 / 5000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (644568240726410461 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point727609.credit mid_row_0_valid (by decide +kernel) (134465063 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (364838510601351311 / 50000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point734449.credit mid_row_0_valid (by decide +kernel) (25919679 / 2000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (811379211063470527 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point737881.credit mid_row_0_valid (by decide +kernel) (124844503 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (35597131128196327 / 4000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point744769.credit mid_row_0_valid (by decide +kernel) (120202449 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (96525790949887327 / 10000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point769129.credit mid_row_0_valid (by decide +kernel) (13367209 / 1250000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (515680899014006443 / 50000000000000000000) (by decide +kernel)
  exact h.extend (by decide)

/-- On row 1, collect the positive credits for powers above 657721
through 769129. Both endpoint lags are checked at every step. -/
theorem power_1_769129 :
    PowerBlock midRow1 657721 769129 (1431623609726927347 / 100000000000000000000) := by
  have h := PowerBlock.start midRow1 657721
  have h :=
    h.step
      (point674041.credit mid_row_1_valid (by decide +kernel) (117020111 / 5000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (76518017437600583 / 50000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point677329.credit mid_row_1_valid (by decide +kernel) (117020111 / 5000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (76438881183295501 / 25000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point683929.credit mid_row_1_valid (by decide +kernel) (22714217 / 1000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (226681715373781907 / 50000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point687241.credit mid_row_1_valid (by decide +kernel) (220370199 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (596276457980100613 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point703921.credit mid_row_1_valid (by decide +kernel) (51800499 / 2500000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (729285038530632133 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point704969.credit mid_row_1_valid (by decide +kernel) (51800499 / 2500000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (817901281213608337 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point707281.credit mid_row_1_valid (by decide +kernel) (51800499 / 2500000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (884270880245778289 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point727609.credit mid_row_1_valid (by decide +kernel) (94189567 / 5000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (1003504218662613187 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point734449.credit mid_row_1_valid (by decide +kernel) (91174961 / 5000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (223692467893207989 / 20000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point737881.credit mid_row_1_valid (by decide +kernel) (88221017 / 5000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (1229475294319469289 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point744769.credit mid_row_1_valid (by decide +kernel) (85327357 / 5000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (1336422838160252959 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point769129.credit mid_row_1_valid (by decide +kernel) (154008321 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (1431623609726927347 / 100000000000000000000) (by decide +kernel)
  exact h.extend (by decide)

/-- On row 2, collect the positive credits for powers above 657721
through 769129. Both endpoint lags are checked at every step. -/
theorem power_2_769129 :
    PowerBlock midRow2 657721 769129 (478593813063821319 / 25000000000000000000) := by
  have h := PowerBlock.start midRow2 657721
  have h :=
    h.step
      (point674041.credit mid_row_2_valid (by decide +kernel) (154095501 / 5000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (100761160896299253 / 50000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point677329.credit mid_row_2_valid (by decide +kernel) (154095501 / 5000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (100656951964601991 / 25000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point683929.credit mid_row_2_valid (by decide +kernel) (937573 / 31250000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (149399354052465111 / 25000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point687241.credit mid_row_2_valid (by decide +kernel) (291987091 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (157390991528473387 / 20000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point703921.credit mid_row_2_valid (by decide +kernel) (138153481 / 5000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (7714591119959811 / 800000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point704969.credit mid_row_2_valid (by decide +kernel) (138153481 / 5000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (1082494975564962313 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point707281.credit mid_row_2_valid (by decide +kernel) (138153481 / 5000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (1170999828953232857 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point727609.credit mid_row_2_valid (by decide +kernel) (126880411 / 5000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (1331616078343466291 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point734449.credit mid_row_2_valid (by decide +kernel) (123251593 / 5000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (297403616168801589 / 20000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point737881.credit mid_row_2_valid (by decide +kernel) (239373529 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (1637625972657265209 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point744769.credit mid_row_2_valid (by decide +kernel) (46474257 / 2000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (445812663271455471 / 25000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point769129.credit mid_row_2_valid (by decide +kernel) (26515383 / 1250000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (478593813063821319 / 25000000000000000000) (by decide +kernel)
  exact h.extend (by decide)

end PseudoPrime.PrimeTestBounds.MillerRabin
