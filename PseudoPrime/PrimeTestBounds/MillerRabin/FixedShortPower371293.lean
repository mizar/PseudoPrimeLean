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

/-! # Power credits through 371293 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem point310249 : PowerPoint 310249 1264 (454044179 / 5000000000) := by
  exact
    power_point 557 2 310249 1264 9 18 (454044179 / 5000000000) (632256521 / 100000000)
      (557000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point316969 : PowerPoint 316969 1266 (224983289 / 2500000000) := by
  exact
    power_point 563 2 316969 1266 9 18 (224983289 / 2500000000) (15833199 / 2500000)
      (563000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point323761 : PowerPoint 323761 1268 (35677359 / 400000000) := by
  exact
    power_point 569 2 323761 1268 9 18 (35677359 / 400000000) (634388041 / 100000000)
      (569000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point326041 : PowerPoint 326041 1269 (889301459 / 10000000000) := by
  exact
    power_point 571 2 326041 1269 9 18 (889301459 / 10000000000) (317369459 / 50000000)
      (571000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point332929 : PowerPoint 332929 1271 (176300651 / 2000000000) := by
  exact
    power_point 577 2 332929 1271 9 18 (176300651 / 2000000000) (19868257 / 3125000)
      (577000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point344569 : PowerPoint 344569 1275 (217206977 / 2500000000) := by
  exact
    power_point 587 2 344569 1275 9 18 (217206977 / 2500000000) (637502479 / 100000000)
      (587000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point351649 : PowerPoint 351649 1277 (861409019 / 10000000000) := by
  exact
    power_point 593 2 351649 1277 9 19 (861409019 / 10000000000) (638519437 / 100000000)
      (593000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point357911 : PowerPoint 357911 1278 (11400271 / 200000000) := by
  exact
    power_point 71 3 357911 1278 6 19 (11400271 / 200000000) (85253597 / 20000000)
      (299128317 / 500000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point358801 : PowerPoint 358801 1279 (854125083 / 10000000000) := by
  exact
    power_point 599 2 358801 1279 9 19 (854125083 / 10000000000) (639526157 / 100000000)
      (599000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point361201 : PowerPoint 361201 1279 (425863221 / 5000000000) := by
  exact
    power_point 601 2 361201 1279 9 19 (425863221 / 5000000000) (639859491 / 100000000)
      (601000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point368449 : PowerPoint 368449 1281 (2639427 / 31250000) := by
  exact
    power_point 607 2 368449 1281 9 19 (2639427 / 31250000) (640852877 / 100000000)
      (607000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point371293 : PowerPoint 371293 1282 (84188041 / 2500000000) := by
  exact
    power_point 13 5 371293 1282 4 19 (84188041 / 2500000000) (256494933 / 100000000)
      (304669083 / 500000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

/-- On row 0, collect the positive credits for powers above 300763
through 371293. Both endpoint lags are checked at every step. -/
theorem power_0_371293 :
    PowerBlock midRow0 300763 371293 (84256650134850979 / 1000000000000000000) := by
  have h := PowerBlock.start midRow0 300763
  have h :=
    h.step
      (point310249.credit mid_row_0_valid (by decide +kernel) (1013356427 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (460108586931588433 / 50000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point316969.credit mid_row_0_valid (by decide +kernel) (982021659 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (180397102470740267 / 10000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point323761.credit mid_row_0_valid (by decide +kernel) (475576823 / 5000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (33154215962749069 / 1250000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point326041.credit mid_row_0_valid (by decide +kernel) (467948463 / 5000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (1742315889392670277 / 50000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point332929.credit mid_row_0_valid (by decide +kernel) (181148473 / 2000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (4283046621724238629 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point344569.credit mid_row_0_valid (by decide +kernel) (105861427 / 1250000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (5018849518990676357 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point351649.credit mid_row_0_valid (by decide +kernel) (409103567 / 5000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (5723660523628417903 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point357911.credit mid_row_0_valid (by decide +kernel) (201013189 / 2500000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (6181981489463261703 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point358801.credit mid_row_0_valid (by decide +kernel) (790024429 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (685676117045491431 / 10000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point361201.credit mid_row_0_valid (by decide +kernel) (790024429 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (941205733307520741 / 12500000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point368449.credit mid_row_0_valid (by decide +kernel) (5955847 / 78125000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (1021692253011426021 / 12500000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point371293.credit mid_row_0_valid (by decide +kernel) (748701913 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (84256650134850979 / 1000000000000000000) (by decide +kernel)
  exact h.extend (by decide)

/-- On row 1, collect the positive credits for powers above 300763
through 371293. Both endpoint lags are checked at every step. -/
theorem power_1_371293 :
    PowerBlock midRow1 300763 371293 (154470641134686819 / 1562500000000000000) := by
  have h := PowerBlock.start midRow1 300763
  have h :=
    h.step
      (point310249.credit mid_row_1_valid (by decide +kernel) (293892869 / 2500000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (133440346419059551 / 12500000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point316969.credit mid_row_1_valid (by decide +kernel) (570997813 / 5000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (65476328099901627 / 3125000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point323761.credit mid_row_1_valid (by decide +kernel) (1108846647 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (3084260496720983889 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point326041.credit mid_row_1_valid (by decide +kernel) (1092435053 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (506970572902078277 / 12500000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point332929.credit mid_row_1_valid (by decide +kernel) (211988619 / 2000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (4990107871573900441 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point344569.credit mid_row_1_valid (by decide +kernel) (498156583 / 5000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (5855732555302537169 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point351649.credit mid_row_1_valid (by decide +kernel) (241297747 / 2500000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (6687156777423257941 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point357911.credit mid_row_1_valid (by decide +kernel) (237451593 / 2500000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (7228559279339598541 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point358801.credit mid_row_1_valid (by decide +kernel) (934540591 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (4013386919597171297 / 50000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point361201.credit mid_row_1_valid (by decide +kernel) (934540591 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (1102843346458918727 / 12500000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point368449.credit mid_row_1_valid (by decide +kernel) (904368963 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (1198323980815086767 / 12500000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point371293.credit mid_row_1_valid (by decide +kernel) (88946477 / 1000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (154470641134686819 / 1562500000000000000) (by decide +kernel)
  exact h.extend (by decide)

/-- On row 2, collect the positive credits for powers above 300763
through 371293. Both endpoint lags are checked at every step. -/
theorem power_2_371293 :
    PowerBlock midRow2 300763 371293 (178826554383122957 / 1562500000000000000) := by
  have h := PowerBlock.start midRow2 300763
  have h :=
    h.step
      (point310249.credit mid_row_2_valid (by decide +kernel) (134694461 / 1000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (61157235960592519 / 5000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point316969.credit mid_row_2_valid (by decide +kernel) (1311369207 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (300411168543572209 / 12500000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point323761.credit mid_row_2_valid (by decide +kernel) (638086097 / 5000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (1770775343063734411 / 50000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point326041.credit mid_row_2_valid (by decide +kernel) (629359479 / 5000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (72827051436684821 / 1562500000000000000) (by decide +kernel)
  have h :=
    h.step
      (point332929.credit mid_row_2_valid (by decide +kernel) (1224109581 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (5739987872076014699 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point344569.credit mid_row_2_valid (by decide +kernel) (1156114491 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (6744452406700029527 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point351649.credit mid_row_2_valid (by decide +kernel) (561374071 / 5000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (308463911291372889 / 4000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point357911.credit mid_row_2_valid (by decide +kernel) (553113413 / 5000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (333686482499112581 / 4000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point358801.credit mid_row_2_valid (by decide +kernel) (1089814903 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (4636500153478663237 / 50000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point361201.credit mid_row_2_valid (by decide +kernel) (1089814903 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (25503061191820229 / 250000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point368449.credit mid_row_2_valid (by decide +kernel) (1057323563 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (138678219398774749 / 1250000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point371293.credit mid_row_2_valid (by decide +kernel) (260311563 / 2500000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (178826554383122957 / 1562500000000000000) (by decide +kernel)
  exact h.extend (by decide)

end PseudoPrime.PrimeTestBounds.MillerRabin
