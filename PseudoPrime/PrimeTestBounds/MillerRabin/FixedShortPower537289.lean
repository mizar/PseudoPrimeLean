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

/-! # Power credits through 537289 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem point452929 : PowerPoint 452929 1302 (774055903 / 10000000000) := by
  exact
    power_point 673 2 452929 1302 9 19 (774055903 / 10000000000) (65117453 / 10000000)
      (673000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point458329 : PowerPoint 458329 1303 (192545679 / 2500000000) := by
  exact
    power_point 677 2 458329 1303 9 19 (192545679 / 2500000000) (5214137 / 800000)
      (677000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point466489 : PowerPoint 466489 1305 (152890069 / 2000000000) := by
  exact
    power_point 683 2 466489 1305 10 19 (152890069 / 2000000000) (652649483 / 100000000)
      (683000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point477481 : PowerPoint 477481 1307 (378474083 / 5000000000) := by
  exact
    power_point 691 2 477481 1307 10 19 (378474083 / 5000000000) (32690699 / 5000000)
      (691000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point491401 : PowerPoint 491401 1310 (93473721 / 1250000000) := by
  exact
    power_point 701 2 491401 1310 10 19 (93473721 / 1250000000) (327625393 / 50000000)
      (701000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point493039 : PowerPoint 493039 1310 (497824089 / 10000000000) := by
  exact
    power_point 79 3 493039 1310 6 19 (497824089 / 10000000000) (436944783 / 100000000)
      (702167359 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point502681 : PowerPoint 502681 1312 (148126499 / 2000000000) := by
  exact
    power_point 709 2 502681 1312 10 19 (148126499 / 2000000000) (13127711 / 2000000)
      (709000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point516961 : PowerPoint 516961 1315 (731889993 / 10000000000) := by
  exact
    power_point 719 2 516961 1315 10 19 (731889993 / 10000000000) (657786133 / 100000000)
      (719000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point524288 : PowerPoint 524288 1316 (15316533 / 2000000000) := by
  exact
    power_point 2 19 524288 1316 1 19 (15316533 / 2000000000) (17328679 / 25000000)
      (22627417 / 31250) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point528529 : PowerPoint 528529 1317 (725053803 / 10000000000) := by
  exact
    power_point 727 2 528529 1317 10 19 (725053803 / 10000000000) (131778529 / 20000000)
      (727000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point531441 : PowerPoint 531441 1318 (15070127 / 1250000000) := by
  exact
    power_point 3 12 531441 1318 2 19 (15070127 / 1250000000) (54930613 / 50000000)
      (729000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point537289 : PowerPoint 537289 1319 (360007949 / 5000000000) := by
  exact
    power_point 733 2 537289 1319 10 19 (360007949 / 5000000000) (82464321 / 12500000)
      (733000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

/-- On row 0, collect the positive credits for powers above 436921
through 537289. Both endpoint lags are checked at every step. -/
theorem power_0_537289 :
    PowerBlock midRow0 436921 537289 (125257318510647151 / 4000000000000000000) := by
  have h := PowerBlock.start midRow0 436921
  have h :=
    h.step
      (point452929.credit mid_row_0_valid (by decide +kernel) (50330517 / 1000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (38958633784891851 / 10000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point458329.credit mid_row_0_valid (by decide +kernel) (49243553 / 1000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (76885167179921799 / 10000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point466489.credit mid_row_0_valid (by decide +kernel) (58887507 / 1250000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (112898427213793731 / 10000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point477481.credit mid_row_0_valid (by decide +kernel) (450303093 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (367460093132103687 / 25000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point491401.credit mid_row_0_valid (by decide +kernel) (210058409 / 5000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (445999857598383243 / 25000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point493039.credit mid_row_0_valid (by decide +kernel) (210058409 / 5000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (996571851293980887 / 50000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point502681.credit mid_row_0_valid (by decide +kernel) (400664451 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (2289888814589897019 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point516961.credit mid_row_0_valid (by decide +kernel) (74498167 / 2000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (1281255564605305587 / 50000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point524288.credit mid_row_0_valid (by decide +kernel) (363366851 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (2590338731032849089 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point528529.credit mid_row_0_valid (by decide +kernel) (11074253 / 312500000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (2847280467129942177 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point531441.credit mid_row_0_valid (by decide +kernel) (172759153 / 5000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (2888936505147901073 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point537289.credit mid_row_0_valid (by decide +kernel) (336793199 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (125257318510647151 / 4000000000000000000) (by decide +kernel)
  exact h.extend (by decide)

/-- On row 1, collect the positive credits for powers above 436921
through 537289. Both endpoint lags are checked at every step. -/
theorem power_1_537289 :
    PowerBlock midRow1 436921 537289 (975558969779200647 / 25000000000000000000) := by
  have h := PowerBlock.start midRow1 436921
  have h :=
    h.step
      (point452929.credit mid_row_1_valid (by decide +kernel) (123582767 / 2000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (95659970305423601 / 20000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point458329.credit mid_row_1_valid (by decide +kernel) (302852431 / 5000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (944803267236683197 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point466489.credit mid_row_1_valid (by decide +kernel) (290843577 / 5000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (1389474212794051327 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point477481.credit mid_row_1_valid (by decide +kernel) (139551191 / 2500000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (1812006285156314151 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point491401.credit mid_row_1_valid (by decide +kernel) (523988439 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (2203839478390806303 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point493039.credit mid_row_1_valid (by decide +kernel) (523988439 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (1232346772841256687 / 50000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point502681.credit mid_row_1_valid (by decide +kernel) (250925397 / 5000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (709095137840116101 / 25000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point516961.credit mid_row_1_valid (by decide +kernel) (11741399 / 250000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (795029262159318171 / 25000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point524288.credit mid_row_1_valid (by decide +kernel) (459194259 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (3215283368744192919 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point528529.credit mid_row_1_valid (by decide +kernel) (448867503 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (885184114709364207 / 25000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point531441.credit mid_row_1_valid (by decide +kernel) (438675653 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (898405910314400069 / 25000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point537289.credit mid_row_1_valid (by decide +kernel) (107154661 / 2500000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (975558969779200647 / 25000000000000000000) (by decide +kernel)
  exact h.extend (by decide)

/-- On row 2, collect the positive credits for powers above 436921
through 537289. Both endpoint lags are checked at every step. -/
theorem power_2_537289 :
    PowerBlock midRow2 436921 537289 (4765164553716275593 / 100000000000000000000) := by
  have h := PowerBlock.start midRow2 436921
  have h :=
    h.step
      (point452929.credit mid_row_2_valid (by decide +kernel) (744746449 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (576475385086738447 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point458329.credit mid_row_2_valid (by decide +kernel) (73123369 / 1000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (1139658934481640487 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point466489.credit mid_row_2_valid (by decide +kernel) (140919549 / 2000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (26223264433329883 / 1562500000000000000) (by decide +kernel)
  have h :=
    h.step
      (point477481.credit mid_row_2_valid (by decide +kernel) (135696897 / 2000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (1095933255156658511 / 50000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point491401.credit mid_row_2_valid (by decide +kernel) (160075579 / 2500000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (267067803064481971 / 10000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point493039.credit mid_row_2_valid (by decide +kernel) (160075579 / 2500000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (1494717973896054917 / 50000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point502681.credit mid_row_2_valid (by decide +kernel) (307755257 / 5000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (430662879434332783 / 12500000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point516961.credit mid_row_2_valid (by decide +kernel) (579323767 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (773860860649805179 / 20000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point524288.credit mid_row_2_valid (by decide +kernel) (7094119 / 125000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (782553445271359339 / 20000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point528529.credit mid_row_2_valid (by decide +kernel) (277934827 / 5000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (4315802632961790857 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point531441.credit mid_row_2_valid (by decide +kernel) (544344359 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (4381429341936699601 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point537289.credit mid_row_2_valid (by decide +kernel) (133238451 / 2500000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (4765164553716275593 / 100000000000000000000) (by decide +kernel)
  exact h.extend (by decide)

end PseudoPrime.PrimeTestBounds.MillerRabin
