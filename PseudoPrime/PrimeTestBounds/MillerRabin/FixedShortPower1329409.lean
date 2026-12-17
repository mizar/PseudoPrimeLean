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

/-! # Power credits through 1329409 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem point1190281 : PowerPoint 1190281 1398 (12822823 / 250000000) := by
  exact
    power_point 1091 2 1190281 1398 10 20 (12822823 / 250000000) (174871249 / 25000000)
      (1091000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point1194649 : PowerPoint 1194649 1399 (32006777 / 625000000) := by
  exact
    power_point 1093 2 1194649 1399 10 20 (32006777 / 625000000) (349834073 / 50000000)
      (1093000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point1203409 : PowerPoint 1203409 1400 (127626881 / 2500000000) := by
  exact
    power_point 1097 2 1203409 1400 10 20 (127626881 / 2500000000) (175008361 / 25000000)
      (1097000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point1216609 : PowerPoint 1216609 1401 (508126127 / 10000000000) := by
  exact
    power_point 1103 2 1216609 1401 10 20 (508126127 / 10000000000) (700578899 / 100000000)
      (1103000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point1225043 : PowerPoint 1225043 1401 (84437273 / 2500000000) := by
  exact
    power_point 107 3 1225043 1401 7 20 (84437273 / 2500000000) (467282881 / 100000000)
      (1106816607 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point1229881 : PowerPoint 1229881 1402 (126442091 / 2500000000) := by
  exact
    power_point 1109 2 1229881 1402 10 20 (126442091 / 2500000000) (175280349 / 25000000)
      (1109000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point1247689 : PowerPoint 1247689 1403 (62832603 / 1250000000) := by
  exact
    power_point 1117 2 1247689 1403 10 20 (62832603 / 1250000000) (701840177 / 100000000)
      (1117000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point1261129 : PowerPoint 1261129 1404 (62544603 / 1250000000) := by
  exact
    power_point 1123 2 1261129 1404 10 20 (62544603 / 1250000000) (702375893 / 100000000)
      (1123000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point1274641 : PowerPoint 1274641 1405 (49807529 / 1000000000) := by
  exact
    power_point 1129 2 1274641 1405 10 20 (49807529 / 1000000000) (351454377 / 50000000)
      (1129000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point1295029 : PowerPoint 1295029 1407 (82449473 / 2500000000) := by
  exact
    power_point 109 3 1295029 1407 7 20 (82449473 / 2500000000) (234567393 / 50000000)
      (113799341 / 100000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point1324801 : PowerPoint 1324801 1409 (489896533 / 10000000000) := by
  exact
    power_point 1151 2 1324801 1409 10 20 (489896533 / 10000000000) (352419319 / 50000000)
      (1151000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point1329409 : PowerPoint 1329409 1410 (97833443 / 2000000000) := by
  exact
    power_point 1153 2 1329409 1410 10 20 (97833443 / 2000000000) (2820049 / 400000)
      (1153000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

/-- On row 0, collect the positive credits for powers above 1181569
through 1329409. Both endpoint lags are checked at every step. -/
theorem power_0_1329409 :
    PowerBlock midRow0 1181569 1329409 (12653674551928529 / 50000000000000000000) := by
  have h := PowerBlock.start midRow0 1181569
  have h :=
    h.step
      (point1190281.credit mid_row_0_valid (by decide +kernel) (7609771 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (97578746603533 / 2500000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point1194649.credit mid_row_0_valid (by decide +kernel) (6846381 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (926154912865739 / 12500000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point1203409.credit mid_row_0_valid (by decide +kernel) (1532577 / 2500000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (1317350957670413 / 12500000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point1216609.credit mid_row_0_valid (by decide +kernel) (5459943 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (2662629470318813 / 20000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point1225043.credit mid_row_0_valid (by decide +kernel) (5459943 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (15157238142215821 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point1229881.credit mid_row_0_valid (by decide +kernel) (4833681 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (3520392214736741 / 20000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point1247689.credit mid_row_0_valid (by decide +kernel) (2124961 / 5000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (19738230368139433 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point1261129.credit mid_row_0_valid (by decide +kernel) (3707073 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (4318617928151117 / 20000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point1274641.credit mid_row_0_valid (by decide +kernel) (3203551 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (185509593872883 / 800000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point1295029.credit mid_row_0_valid (by decide +kernel) (1154101 / 5000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (23949939388020559 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point1324801.credit mid_row_0_valid (by decide +kernel) (1551433 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (6177495258975587 / 25000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point1329409.credit mid_row_0_valid (by decide +kernel) (610597 / 5000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (12653674551928529 / 50000000000000000000) (by decide +kernel)
  exact h.extend (by decide)

/-- On row 1, collect the positive credits for powers above 1181569
through 1329409. Both endpoint lags are checked at every step. -/
theorem power_1_1329409 :
    PowerBlock midRow1 1181569 1329409 (6882040496262983 / 10000000000000000000) := by
  have h := PowerBlock.start midRow1 1181569
  have h :=
    h.step
      (point1190281.credit mid_row_1_valid (by decide +kernel) (3557709 / 2000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (45619872792507 / 500000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point1194649.credit mid_row_1_valid (by decide +kernel) (4119393 / 2500000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (2195284764823563 / 12500000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point1203409.credit mid_row_1_valid (by decide +kernel) (7614841 / 5000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (791785792741121 / 3125000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point1216609.credit mid_row_1_valid (by decide +kernel) (14043291 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (32472908433879829 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point1225043.credit mid_row_1_valid (by decide +kernel) (14043291 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (37216017217821601 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point1229881.credit mid_row_1_valid (by decide +kernel) (1291681 / 1000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (43748931079620441 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point1247689.credit mid_row_1_valid (by decide +kernel) (11848641 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (79527645964737 / 160000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point1261129.credit mid_row_1_valid (by decide +kernel) (541859 / 500000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (11025447138775389 / 20000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point1274641.credit mid_row_1_valid (by decide +kernel) (9880819 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (12009725496547891 / 20000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point1295029.credit mid_row_1_valid (by decide +kernel) (8126939 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (62728874833352043 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point1324801.credit mid_row_1_valid (by decide +kernel) (3287037 / 5000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (13189898178727497 / 20000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point1329409.credit mid_row_1_valid (by decide +kernel) (5868983 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (6882040496262983 / 10000000000000000000) (by decide +kernel)
  exact h.extend (by decide)

/-- On row 2, collect the positive credits for powers above 1181569
through 1329409. Both endpoint lags are checked at every step. -/
theorem power_2_1329409 :
    PowerBlock midRow2 1181569 1329409 (143075614740692551 / 100000000000000000000) := by
  have h := PowerBlock.start midRow2 1181569
  have h :=
    h.step
      (point1190281.credit mid_row_2_valid (by decide +kernel) (17063657 / 5000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (218804253443711 / 1250000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point1194649.credit mid_row_2_valid (by decide +kernel) (6424489 / 2000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (13263482506427 / 39062500000000000) (by decide +kernel)
  have h :=
    h.step
      (point1203409.credit mid_row_2_valid (by decide +kernel) (6039113 / 2000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (2468478917019209 / 5000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point1216609.credit mid_row_2_valid (by decide +kernel) (7086301 / 2500000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (124555697398299 / 195312500000000000) (by decide +kernel)
  have h :=
    h.step
      (point1225043.credit mid_row_2_valid (by decide +kernel) (7086301 / 2500000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (4584130248842741 / 6250000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point1229881.credit mid_row_2_valid (by decide +kernel) (26569879 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (21696072053747953 / 25000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point1247689.credit mid_row_2_valid (by decide +kernel) (6217023 / 2500000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (4964225191550981 / 5000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point1261129.credit mid_row_2_valid (by decide +kernel) (23238329 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (27727990081131679 / 25000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point1274641.credit mid_row_2_valid (by decide +kernel) (4335813 / 2000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (60854883455665283 / 50000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point1295029.credit mid_row_2_valid (by decide +kernel) (2345733 / 1250000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (63949354650044627 / 50000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point1324801.credit mid_row_2_valid (by decide +kernel) (8058017 / 5000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (8487118655149961 / 6250000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point1329409.credit mid_row_2_valid (by decide +kernel) (2977189 / 2000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (143075614740692551 / 100000000000000000000) (by decide +kernel)
  exact h.extend (by decide)

end PseudoPrime.PrimeTestBounds.MillerRabin
