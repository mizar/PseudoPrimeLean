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

/-! # Power credits through 1038361 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem point912673 : PowerPoint 912673 1372 (383085791 / 10000000000) := by
  exact
    power_point 97 3 912673 1372 7 20 (383085791 / 10000000000) (91494219 / 20000000)
      (955339207 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point923521 : PowerPoint 923521 1373 (285867819 / 10000000000) := by
  exact
    power_point 31 4 923521 1373 5 20 (285867819 / 10000000000) (171699359 / 50000000)
      (961000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point935089 : PowerPoint 935089 1374 (284351539 / 5000000000) := by
  exact
    power_point 967 2 935089 1374 10 20 (284351539 / 5000000000) (687419847 / 100000000)
      (967000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point942841 : PowerPoint 942841 1375 (566700427 / 10000000000) := by
  exact
    power_point 971 2 942841 1375 10 20 (566700427 / 10000000000) (171958161 / 25000000)
      (971000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point954529 : PowerPoint 954529 1376 (112744919 / 2000000000) := by
  exact
    power_point 977 2 954529 1376 10 20 (112744919 / 2000000000) (688448663 / 100000000)
      (977000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point966289 : PowerPoint 966289 1378 (560782021 / 10000000000) := by
  exact
    power_point 983 2 966289 1378 10 20 (560782021 / 10000000000) (68906091 / 10000000)
      (983000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point982081 : PowerPoint 982081 1379 (17403417 / 312500000) := by
  exact
    power_point 991 2 982081 1379 10 20 (17403417 / 312500000) (689871451 / 100000000)
      (991000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point994009 : PowerPoint 994009 1380 (110808437 / 2000000000) := by
  exact
    power_point 997 2 994009 1380 10 20 (110808437 / 2000000000) (345237537 / 50000000)
      (997000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point1018081 : PowerPoint 1018081 1383 (109680317 / 2000000000) := by
  exact
    power_point 1009 2 1018081 1383 10 20 (109680317 / 2000000000) (1383343 / 200000)
      (1009000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point1026169 : PowerPoint 1026169 1384 (273274293 / 5000000000) := by
  exact
    power_point 1013 2 1026169 1384 10 20 (273274293 / 5000000000) (173016787 / 25000000)
      (1013000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point1030301 : PowerPoint 1030301 1384 (181869961 / 5000000000) := by
  exact
    power_point 101 3 1030301 1384 7 20 (181869961 / 5000000000) (461512049 / 100000000)
      (507518719 / 500000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point1038361 : PowerPoint 1038361 1385 (67974259 / 1250000000) := by
  exact
    power_point 1019 2 1038361 1385 10 20 (67974259 / 1250000000) (692657701 / 100000000)
      (1019000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

/-- On row 0, collect the positive credits for powers above 908209
through 1038361. Both endpoint lags are checked at every step. -/
theorem power_0_1038361 :
    PowerBlock midRow0 908209 1038361 (207470318822512603 / 100000000000000000000) := by
  have h := PowerBlock.start midRow0 908209
  have h :=
    h.step
      (point912673.credit mid_row_0_valid (by decide +kernel) (12311313 / 2500000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (4716289078853583 / 25000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point923521.credit mid_row_0_valid (by decide +kernel) (11675901 / 2500000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (4027026716291751 / 12500000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point935089.credit mid_row_0_valid (by decide +kernel) (44248657 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (28690280581800127 / 50000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point942841.credit mid_row_0_valid (by decide +kernel) (41879067 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (81113446314861863 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point954529.credit mid_row_0_valid (by decide +kernel) (39593471 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (25858314929745277 / 25000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point966289.credit mid_row_0_valid (by decide +kernel) (35268731 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (123211329967266459 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point982081.credit mid_row_0_valid (by decide +kernel) (33226779 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (28343126732677887 / 20000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point994009.credit mid_row_0_valid (by decide +kernel) (3907901 / 1250000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (31807353946763783 / 20000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point1018081.credit mid_row_0_valid (by decide +kernel) (1291413 / 500000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (34640205691122203 / 20000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point1026169.credit mid_row_0_valid (by decide +kernel) (24163619 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (186407620252703749 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point1030301.credit mid_row_0_valid (by decide +kernel) (24163619 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (195196893143001467 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point1038361.credit mid_row_0_valid (by decide +kernel) (5642497 / 2500000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (207470318822512603 / 100000000000000000000) (by decide +kernel)
  exact h.extend (by decide)

/-- On row 1, collect the positive credits for powers above 908209
through 1038361. Both endpoint lags are checked at every step. -/
theorem power_1_1038361 :
    PowerBlock midRow1 908209 1038361 (351042788087238119 / 100000000000000000000) := by
  have h := PowerBlock.start midRow1 908209
  have h :=
    h.step
      (point912673.credit mid_row_1_valid (by decide +kernel) (78898087 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (30224736066781817 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point923521.credit mid_row_1_valid (by decide +kernel) (7543511 / 1000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (51789206438506907 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point935089.credit mid_row_1_valid (by decide +kernel) (36035693 / 5000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (18555285098486603 / 20000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point942841.credit mid_row_1_valid (by decide +kernel) (68805737 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (65884333015191357 / 50000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point954529.credit mid_row_1_valid (by decide +kernel) (65636967 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (168769838669486079 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point966289.credit mid_row_1_valid (by decide +kernel) (14896297 / 2500000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (202184140817791027 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point982081.credit mid_row_1_valid (by decide +kernel) (28349847 / 5000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (233760730208331763 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point994009.credit mid_row_1_valid (by decide +kernel) (842283 / 156250000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (263626990285666483 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point1018081.credit mid_row_1_valid (by decide +kernel) (1151597 / 250000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (288888495088916283 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point1026169.credit mid_row_1_valid (by decide +kernel) (43624901 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (312731623044856269 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point1030301.credit mid_row_1_valid (by decide +kernel) (43624901 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (328599741131853991 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point1038361.credit mid_row_1_valid (by decide +kernel) (5158903 / 1250000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (351042788087238119 / 100000000000000000000) (by decide +kernel)
  exact h.extend (by decide)

/-- On row 2, collect the positive credits for powers above 908209
through 1038361. Both endpoint lags are checked at every step. -/
theorem power_2_1038361 :
    PowerBlock midRow2 908209 1038361 (547211835779381893 / 100000000000000000000) := by
  have h := PowerBlock.start midRow2 908209
  have h :=
    h.step
      (point912673.credit mid_row_2_valid (by decide +kernel) (118037279 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (45218404393202689 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point923521.credit mid_row_2_valid (by decide +kernel) (5677267 / 500000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (77677363096616149 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point935089.credit mid_row_2_valid (by decide +kernel) (5458173 / 500000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (139758958803746029 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point942841.credit mid_row_2_valid (by decide +kernel) (20978127 / 2000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (99600263223273587 / 50000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point954529.credit mid_row_2_valid (by decide +kernel) (100725841 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (255982160370306569 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point966289.credit mid_row_2_valid (by decide +kernel) (18543231 / 2000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (19248482071909739 / 6250000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point982081.credit mid_row_2_valid (by decide +kernel) (710953 / 80000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (22341734953509989 / 6250000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point994009.credit mid_row_2_valid (by decide +kernel) (42562923 / 5000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (202315534486986667 / 50000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point1018081.credit mid_row_2_valid (by decide +kernel) (74507267 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (445490972290791529 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point1026169.credit mid_row_2_valid (by decide +kernel) (71167651 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (96877510262756603 / 20000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point1030301.credit mid_row_2_valid (by decide +kernel) (71167651 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (510274067137446237 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point1038361.credit mid_row_2_valid (by decide +kernel) (67926023 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (547211835779381893 / 100000000000000000000) (by decide +kernel)
  exact h.extend (by decide)

end PseudoPrime.PrimeTestBounds.MillerRabin
