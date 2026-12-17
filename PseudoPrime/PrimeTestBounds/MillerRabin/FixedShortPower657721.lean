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

/-! # Power credits through 657721 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem point546121 : PowerPoint 546121 1321 (143010509 / 2000000000) := by
  exact
    power_point 739 2 546121 1321 10 19 (143010509 / 2000000000) (66052979 / 10000000)
      (739000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point552049 : PowerPoint 552049 1322 (711784227 / 10000000000) := by
  exact
    power_point 743 2 552049 1322 10 19 (711784227 / 10000000000) (330534801 / 50000000)
      (743000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point564001 : PowerPoint 564001 1324 (705342809 / 10000000000) := by
  exact
    power_point 751 2 564001 1324 10 19 (705342809 / 10000000000) (662140563 / 100000000)
      (751000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point571787 : PowerPoint 571787 1325 (467499533 / 10000000000) := by
  exact
    power_point 83 3 571787 1325 6 19 (467499533 / 10000000000) (220942029 / 50000000)
      (189041497 / 250000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point573049 : PowerPoint 573049 1325 (700593207 / 10000000000) := by
  exact
    power_point 757 2 573049 1325 10 19 (700593207 / 10000000000) (662936323 / 100000000)
      (757000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point579121 : PowerPoint 579121 1326 (348732369 / 5000000000) := by
  exact
    power_point 761 2 579121 1326 10 19 (348732369 / 5000000000) (663463333 / 100000000)
      (761000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point591361 : PowerPoint 591361 1329 (138259369 / 2000000000) := by
  exact
    power_point 769 2 591361 1329 10 19 (138259369 / 2000000000) (332254547 / 50000000)
      (769000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point597529 : PowerPoint 597529 1330 (8603207 / 125000000) := by
  exact
    power_point 773 2 597529 1330 10 19 (8603207 / 125000000) (332513951 / 50000000)
      (773000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point619369 : PowerPoint 619369 1333 (677837683 / 10000000000) := by
  exact
    power_point 787 2 619369 1333 10 19 (677837683 / 10000000000) (333411411 / 50000000)
      (787000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point635209 : PowerPoint 635209 1336 (335300107 / 5000000000) := by
  exact
    power_point 797 2 635209 1336 10 19 (335300107 / 5000000000) (133617093 / 20000000)
      (797000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point654481 : PowerPoint 654481 1339 (132426183 / 2000000000) := by
  exact
    power_point 809 2 654481 1339 10 19 (132426183 / 2000000000) (669579889 / 100000000)
      (809000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point657721 : PowerPoint 657721 1339 (132148321 / 2000000000) := by
  exact
    power_point 811 2 657721 1339 10 19 (132148321 / 2000000000) (669826803 / 100000000)
      (811000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

/-- On row 0, collect the positive credits for powers above 537289
through 657721. Both endpoint lags are checked at every step. -/
theorem power_0_657721 :
    PowerBlock midRow0 537289 657721 (208328734953216073 / 10000000000000000000) := by
  have h := PowerBlock.start midRow0 537289
  have h :=
    h.step
      (point546121.credit mid_row_0_valid (by decide +kernel) (319739783 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (45726149114379547 / 20000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point552049.credit mid_row_0_valid (by decide +kernel) (311410799 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (112572010104391277 / 25000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point564001.credit mid_row_0_valid (by decide +kernel) (147573211 / 5000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (329233723388672253 / 50000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point571787.credit mid_row_0_valid (by decide +kernel) (287210223 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (158547618380534073 / 20000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point573049.credit mid_row_0_valid (by decide +kernel) (287210223 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (496977811558712763 / 50000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point579121.credit mid_row_0_valid (by decide +kernel) (279404113 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (29720753489677323 / 2500000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point591361.credit mid_row_0_valid (by decide +kernel) (32095207 / 1250000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (17079108278710853 / 1250000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point597529.credit mid_row_0_valid (by decide +kernel) (124735569 / 5000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (19225360119450419 / 1250000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point619369.credit mid_row_0_valid (by decide +kernel) (114181481 / 5000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (846410915300565283 / 50000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point635209.credit mid_row_0_valid (by decide +kernel) (104193753 / 5000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (36651330734393137 / 2000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point654481.credit mid_row_0_valid (by decide +kernel) (189527569 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (391611719879870497 / 20000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point657721.credit mid_row_0_valid (by decide +kernel) (189527569 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (208328734953216073 / 10000000000000000000) (by decide +kernel)
  exact h.extend (by decide)

/-- On row 1, collect the positive credits for powers above 537289
through 657721. Both endpoint lags are checked at every step. -/
theorem power_1_657721 :
    PowerBlock midRow1 537289 657721 (2716769491078730317 / 100000000000000000000) := by
  have h := PowerBlock.start midRow1 537289
  have h :=
    h.step
      (point546121.credit mid_row_1_valid (by decide +kernel) (408908781 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (58478252905379529 / 20000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point552049.credit mid_row_1_valid (by decide +kernel) (399255683 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (288287581113204843 / 50000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point564001.credit mid_row_1_valid (by decide +kernel) (380352379 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (844853977640102297 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point571787.credit mid_row_1_valid (by decide +kernel) (74220359 / 2000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (31823246671814501 / 3125000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point573049.credit mid_row_1_valid (by decide +kernel) (74220359 / 2000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (1278335290180570597 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point579121.credit mid_row_1_valid (by decide +kernel) (180992483 / 5000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (306161407930339901 / 20000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point591361.credit mid_row_1_valid (by decide +kernel) (83858613 / 2500000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (352538363604720689 / 20000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point597529.credit mid_row_1_valid (by decide +kernel) (13073999 / 400000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (397529691490637889 / 20000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point619369.credit mid_row_1_valid (by decide +kernel) (150944489 / 5000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (2192280182823947419 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point635209.credit mid_row_1_valid (by decide +kernel) (278108527 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (2378779820545372197 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point654481.credit mid_row_1_valid (by decide +kernel) (255496781 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (636988034482114203 / 25000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point657721.credit mid_row_1_valid (by decide +kernel) (255496781 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (2716769491078730317 / 100000000000000000000) (by decide +kernel)
  exact h.extend (by decide)

/-- On row 2, collect the positive credits for powers above 537289
through 657721. Both endpoint lags are checked at every step. -/
theorem power_2_657721 :
    PowerBlock midRow2 537289 657721 (862374591901105269 / 25000000000000000000) := by
  have h := PowerBlock.start midRow2 537289
  have h :=
    h.step
      (point546121.credit mid_row_2_valid (by decide +kernel) (25528873 / 500000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (3650897121926357 / 1000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point552049.credit mid_row_2_valid (by decide +kernel) (499591887 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (720691337296402049 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point564001.credit mid_row_2_valid (by decide +kernel) (478026299 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (52893187490446797 / 5000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point571787.credit mid_row_2_valid (by decide +kernel) (116861589 / 2500000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (159549337867685961 / 12500000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point573049.credit mid_row_2_valid (by decide +kernel) (116861589 / 2500000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (80194222229599569 / 5000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point579121.credit mid_row_2_valid (by decide +kernel) (457001657 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (961313492778531123 / 50000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point591361.credit mid_row_2_valid (by decide +kernel) (426478681 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (2217450352192123691 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point597529.credit mid_row_2_valid (by decide +kernel) (833149 / 20000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (2504160484545843691 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point619369.credit mid_row_2_valid (by decide +kernel) (387670783 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (69173458746533987 / 2500000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point635209.credit mid_row_2_valid (by decide +kernel) (179988347 / 5000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (752084699473192999 / 25000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point654481.credit mid_row_2_valid (by decide +kernel) (333486079 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (3229150240520804281 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point657721.credit mid_row_2_valid (by decide +kernel) (333486079 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (862374591901105269 / 25000000000000000000) (by decide +kernel)
  exact h.extend (by decide)

end PseudoPrime.PrimeTestBounds.MillerRabin
