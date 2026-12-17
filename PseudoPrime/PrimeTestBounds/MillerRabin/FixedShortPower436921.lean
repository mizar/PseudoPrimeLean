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

/-! # Power credits through 436921 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem point375769 : PowerPoint 375769 1283 (167526653 / 2000000000) := by
  exact
    power_point 613 2 375769 1283 9 19 (167526653 / 2000000000) (641836491 / 100000000)
      (613000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point380689 : PowerPoint 380689 1284 (416523111 / 5000000000) := by
  exact
    power_point 617 2 380689 1284 9 19 (416523111 / 5000000000) (6424869 / 1000000)
      (617000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point383161 : PowerPoint 383161 1285 (83077289 / 1000000000) := by
  exact
    power_point 619 2 383161 1285 9 19 (83077289 / 1000000000) (25712421 / 4000000)
      (619000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point389017 : PowerPoint 389017 1287 (68789081 / 1250000000) := by
  exact
    power_point 73 3 389017 1287 6 19 (68789081 / 1250000000) (214522971 / 50000000)
      (311856137 / 500000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point390625 : PowerPoint 390625 1287 (206008049 / 10000000000) := by
  exact
    power_point 5 8 390625 1287 2 19 (206008049 / 10000000000) (160943789 / 100000000)
      (625000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point398161 : PowerPoint 398161 1289 (817408029 / 10000000000) := by
  exact
    power_point 631 2 398161 1289 9 19 (817408029 / 10000000000) (80591323 / 12500000)
      (631000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point410881 : PowerPoint 410881 1292 (25206823 / 312500000) := by
  exact
    power_point 641 2 410881 1292 9 19 (25206823 / 312500000) (646302943 / 100000000)
      (641000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point413449 : PowerPoint 413449 1293 (402248503 / 5000000000) := by
  exact
    power_point 643 2 413449 1293 9 19 (402248503 / 5000000000) (64661447 / 10000000)
      (643000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point418609 : PowerPoint 418609 1294 (800290109 / 10000000000) := by
  exact
    power_point 647 2 418609 1294 9 19 (800290109 / 10000000000) (647234627 / 100000000)
      (647000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point426409 : PowerPoint 426409 1296 (794067637 / 10000000000) := by
  exact
    power_point 653 2 426409 1296 9 19 (794067637 / 10000000000) (64815771 / 10000000)
      (653000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point434281 : PowerPoint 434281 1298 (12311691 / 156250000) := by
  exact
    power_point 659 2 434281 1298 9 19 (12311691 / 156250000) (649072351 / 100000000)
      (659000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point436921 : PowerPoint 436921 1298 (196482717 / 2500000000) := by
  exact
    power_point 661 2 436921 1298 9 19 (196482717 / 2500000000) (649375381 / 100000000)
      (661000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

/-- On row 0, collect the positive credits for powers above 371293
through 436921. Both endpoint lags are checked at every step. -/
theorem power_0_436921 :
    PowerBlock midRow0 371293 436921 (5639419806240152063 / 100000000000000000000) := by
  have h := PowerBlock.start midRow0 371293
  have h :=
    h.step
      (point375769.credit mid_row_0_valid (by decide +kernel) (73518383 / 1000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (12316288637962099 / 2000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point380689.credit mid_row_0_valid (by decide +kernel) (360897349 / 5000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (608551389063317953 / 50000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point383161.credit mid_row_0_valid (by decide +kernel) (354267513 / 5000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (902867234671440523 / 50000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point389017.credit mid_row_0_valid (by decide +kernel) (34120299 / 500000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (1090635555603858043 / 50000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point390625.credit mid_row_0_valid (by decide +kernel) (34120299 / 500000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (1160926117886724553 / 50000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point398161.credit mid_row_0_valid (by decide +kernel) (656800283 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (2858726060547121313 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point410881.credit mid_row_0_valid (by decide +kernel) (154844983 / 2500000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (671665854129750893 / 20000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point413449.credit mid_row_0_valid (by decide +kernel) (607171389 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (3846796835228115799 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point418609.credit mid_row_0_valid (by decide +kernel) (595095809 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (216152306253908449 / 5000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point426409.credit mid_row_0_valid (by decide +kernel) (571344591 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (4776732374366270447 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point434281.credit mid_row_0_valid (by decide +kernel) (137032037 / 2500000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (5208628975107279599 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point436921.credit mid_row_0_valid (by decide +kernel) (137032037 / 2500000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (5639419806240152063 / 100000000000000000000) (by decide +kernel)
  exact h.extend (by decide)

/-- On row 1, collect the positive credits for powers above 371293
through 436921. Both endpoint lags are checked at every step. -/
theorem power_1_436921 :
    PowerBlock midRow1 371293 436921 (1696479070899362027 / 25000000000000000000) := by
  have h := PowerBlock.start midRow1 371293
  have h :=
    h.step
      (point375769.credit mid_row_1_valid (by decide +kernel) (874682723 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (146532669021116119 / 20000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point380689.credit mid_row_1_valid (by decide +kernel) (860023591 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (1449102748419003797 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point383161.credit mid_row_1_valid (by decide +kernel) (21137203 / 250000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (2151511357332070597 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point389017.credit mid_row_1_valid (by decide +kernel) (816791029 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (2601001791363705389 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point390625.credit mid_row_1_valid (by decide +kernel) (816791029 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (276926731768869781 / 10000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point398161.credit mid_row_1_valid (by decide +kernel) (15771939 / 200000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (42673409953295117 / 1250000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point410881.credit mid_row_1_valid (by decide +kernel) (29890403 / 400000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (50207830931491807 / 1250000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point413449.credit mid_row_1_valid (by decide +kernel) (73373793 / 1000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (230345822119649107 / 5000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point418609.credit mid_row_1_valid (by decide +kernel) (7203451 / 100000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (129585037524739951 / 2500000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point426409.credit mid_row_1_valid (by decide +kernel) (173487349 / 2500000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (1433611064517223823 / 25000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point434281.credit mid_row_1_valid (by decide +kernel) (167019187 / 2500000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (1565213536287797711 / 25000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point436921.credit mid_row_1_valid (by decide +kernel) (167019187 / 2500000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (1696479070899362027 / 25000000000000000000) (by decide +kernel)
  exact h.extend (by decide)

/-- On row 2, collect the positive credits for powers above 371293
through 436921. Both endpoint lags are checked at every step. -/
theorem power_2_436921 :
    PowerBlock midRow2 371293 436921 (1607073371843850021 / 20000000000000000000) := by
  have h := PowerBlock.start midRow2 371293
  have h :=
    h.step
      (point375769.credit mid_row_2_valid (by decide +kernel) (1025282547 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (171762153478225191 / 20000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point380689.credit mid_row_2_valid (by decide +kernel) (504716723 / 5000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (1699715485941866967 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point383161.credit mid_row_2_valid (by decide +kernel) (248424981 / 2500000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (2525254443596127327 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point389017.credit mid_row_2_valid (by decide +kernel) (192516679 / 2000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (3054976260619407287 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point390625.credit mid_row_2_valid (by decide +kernel) (192516679 / 2000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (1626638093911576821 / 50000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point398161.credit mid_row_2_valid (by decide +kernel) (931940303 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (4015051674044046429 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point410881.credit mid_row_2_valid (by decide +kernel) (886878509 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (4730424141207787453 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point413449.credit mid_row_2_valid (by decide +kernel) (872101947 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (1086405509299211627 / 20000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point418609.credit mid_row_2_valid (by decide +kernel) (857448703 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (3059117631240918381 / 50000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point426409.credit mid_row_2_valid (by decide +kernel) (165703023 / 2000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (6776132302068670017 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point434281.credit mid_row_2_valid (by decide +kernel) (400041707 / 5000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (7406556607181826753 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point436921.credit mid_row_2_valid (by decide +kernel) (400041707 / 5000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (1607073371843850021 / 20000000000000000000) (by decide +kernel)
  exact h.extend (by decide)

end PseudoPrime.PrimeTestBounds.MillerRabin
