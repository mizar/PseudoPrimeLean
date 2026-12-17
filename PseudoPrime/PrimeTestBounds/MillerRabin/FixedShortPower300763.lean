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

/-! # Power credits through 300763 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem point237169 : PowerPoint 237169 1237 (508276311 / 5000000000) := by
  exact
    power_point 487 2 237169 1237 9 18 (508276311 / 5000000000) (61882641 / 10000000)
      (487000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point241081 : PowerPoint 241081 1239 (252400981 / 2500000000) := by
  exact
    power_point 491 2 241081 1239 9 18 (252400981 / 2500000000) (61964441 / 10000000)
      (491000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point249001 : PowerPoint 249001 1242 (996008987 / 10000000000) := by
  exact
    power_point 499 2 249001 1242 9 18 (996008987 / 10000000000) (621260607 / 100000000)
      (499000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point253009 : PowerPoint 253009 1244 (15458723 / 156250000) := by
  exact
    power_point 503 2 253009 1244 9 18 (15458723 / 156250000) (124411803 / 20000000)
      (503000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point259081 : PowerPoint 259081 1246 (979559603 / 10000000000) := by
  exact
    power_point 509 2 259081 1246 9 18 (979559603 / 10000000000) (623244799 / 100000000)
      (509000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point262144 : PowerPoint 262144 1247 (108304243 / 10000000000) := by
  exact
    power_point 2 18 262144 1247 1 18 (108304243 / 10000000000) (17328679 / 25000000)
      (512000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point271441 : PowerPoint 271441 1251 (120071977 / 1250000000) := by
  exact
    power_point 521 2 271441 1251 9 18 (120071977 / 1250000000) (312787501 / 50000000)
      (521000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point273529 : PowerPoint 273529 1251 (478744277 / 5000000000) := by
  exact
    power_point 523 2 273529 1251 9 18 (478744277 / 5000000000) (2445149 / 390625)
      (523000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point279841 : PowerPoint 279841 1254 (237088407 / 5000000000) := by
  exact
    power_point 23 4 279841 1254 5 18 (237088407 / 5000000000) (313549419 / 100000000)
      (529000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point292681 : PowerPoint 292681 1258 (930635007 / 10000000000) := by
  exact
    power_point 541 2 292681 1258 9 18 (930635007 / 10000000000) (25173677 / 4000000)
      (541000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point299209 : PowerPoint 299209 1260 (922040039 / 10000000000) := by
  exact
    power_point 547 2 299209 1260 9 18 (922040039 / 10000000000) (315222439 / 50000000)
      (547000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point300763 : PowerPoint 300763 1261 (153338793 / 2500000000) := by
  exact
    power_point 67 3 300763 1261 6 18 (153338793 / 2500000000) (420469259 / 100000000)
      (137104659 / 250000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

/-- On row 0, collect the positive credits for powers above 229441
through 300763. Both endpoint lags are checked at every step. -/
theorem power_0_300763 :
    PowerBlock midRow0 229441 300763 (6346553742253202251 / 50000000000000000000) := by
  have h := PowerBlock.start midRow0 229441
  have h :=
    h.step
      (point237169.credit mid_row_0_valid (by decide +kernel) (738841533 / 5000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (375535648806824763 / 25000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point241081.credit mid_row_0_valid (by decide +kernel) (1440930393 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (92403486694092537 / 3125000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point249001.credit mid_row_0_valid (by decide +kernel) (173304147 / 1250000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (542226434672739237 / 12500000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point253009.credit mid_row_0_valid (by decide +kernel) (67527011 / 500000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (709247451963451717 / 12500000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point259081.credit mid_row_0_valid (by decide +kernel) (1315011483 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (1392422348387106997 / 20000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point262144.credit mid_row_0_valid (by decide +kernel) (162173397 / 1250000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (7102624277910122753 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point271441.credit mid_row_0_valid (by decide +kernel) (613927509 / 5000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (8282072113755167441 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point273529.credit mid_row_0_valid (by decide +kernel) (613927509 / 5000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (9457729239461631413 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point279841.credit mid_row_0_valid (by decide +kernel) (1176755269 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (10015719303773764379 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point292681.credit mid_row_0_valid (by decide +kernel) (277521029 / 2500000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (11048802442838013191 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point299209.credit mid_row_0_valid (by decide +kernel) (1077395733 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (6021102223255883389 / 50000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point300763.credit mid_row_0_valid (by decide +kernel) (1061217167 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (6346553742253202251 / 50000000000000000000) (by decide +kernel)
  exact h.extend (by decide)

/-- On row 1, collect the positive credits for powers above 229441
through 300763. Both endpoint lags are checked at every step. -/
theorem power_1_300763 :
    PowerBlock midRow1 229441 300763 (14461903413321992251 / 100000000000000000000) := by
  have h := PowerBlock.start midRow1 229441
  have h :=
    h.step
      (point237169.credit mid_row_1_valid (by decide +kernel) (832673273 / 5000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (423228099468735903 / 25000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point241081.credit mid_row_1_valid (by decide +kernel) (1627065811 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (416950553158348247 / 12500000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point249001.credit mid_row_1_valid (by decide +kernel) (785078563 / 5000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (2449747516882438669 / 50000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point253009.credit mid_row_1_valid (by decide +kernel) (30651591 / 200000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (3207882644527707469 / 50000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point259081.credit mid_row_1_valid (by decide +kernel) (14953067 / 100000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (3940253663235327519 / 50000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point262144.credit mid_row_1_valid (by decide +kernel) (295357717 / 2000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (8040449796240121193 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point271441.credit mid_row_1_valid (by decide +kernel) (1403541389 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (9388657711268569617 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point273529.credit mid_row_1_valid (by decide +kernel) (1403541389 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (10732532526301331123 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point279841.credit mid_row_1_valid (by decide +kernel) (337378699 / 2500000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (11372441152714471067 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point292681.credit mid_row_1_valid (by decide +kernel) (1278765169 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (50250019138872569 / 400000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point299209.credit mid_row_1_valid (by decide +kernel) (1243966111 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (13709491346219260579 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point300763.credit mid_row_1_valid (by decide +kernel) (613357563 / 5000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (14461903413321992251 / 100000000000000000000) (by decide +kernel)
  exact h.extend (by decide)

/-- On row 2, collect the positive credits for powers above 229441
through 300763. Both endpoint lags are checked at every step. -/
theorem power_2_300763 :
    PowerBlock midRow2 229441 300763 (16299637879366231041 / 100000000000000000000) := by
  have h := PowerBlock.start midRow2 229441
  have h :=
    h.step
      (point237169.credit mid_row_2_valid (by decide +kernel) (1858066383 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (944411126744353113 / 50000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point241081.credit mid_row_2_valid (by decide +kernel) (1818615107 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (1862451600880793047 / 50000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point249001.credit mid_row_2_valid (by decide +kernel) (879907659 / 5000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (8558898553046639 / 156250000000000000) (by decide +kernel)
  have h :=
    h.step
      (point253009.credit mid_row_2_valid (by decide +kernel) (1720889313 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (112191736733793689 / 1562500000000000000) (by decide +kernel)
  have h :=
    h.step
      (point259081.credit mid_row_2_valid (by decide +kernel) (336439983 / 2000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (8828086231866829841 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point262144.credit mid_row_2_valid (by decide +kernel) (831474267 / 5000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (9008190613989659603 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point271441.credit mid_row_2_valid (by decide +kernel) (31732137 / 200000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (10532246783599599203 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point273529.credit mid_row_2_valid (by decide +kernel) (31732137 / 200000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (12051404682172594103 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point279841.credit mid_row_2_valid (by decide +kernel) (382524041 / 2500000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (12776940806331735599 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point292681.credit mid_row_2_valid (by decide +kernel) (1455828287 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (883236598399673663 / 6250000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point299209.credit mid_row_2_valid (by decide +kernel) (283837159 / 2000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (15440331700164824613 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point300763.credit mid_row_2_valid (by decide +kernel) (1400992799 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (16299637879366231041 / 100000000000000000000) (by decide +kernel)
  exact h.extend (by decide)

end PseudoPrime.PrimeTestBounds.MillerRabin
