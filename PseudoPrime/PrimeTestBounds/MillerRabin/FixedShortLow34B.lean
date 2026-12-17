/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLow34A
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLowRow34
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortPowers
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMask

/-! # Direct score updates for row 34 at multiplier 3 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem gains :
    directGain lowRow34 1302 1332 = 497557473966874199120239886580349633678560 ∧
      directGain lowRow34 1332 1371 = 191989175849192324244607131551610821426610 ∧
      directGain lowRow34 1371 1386 = 190173272843183425290894396389504315788105 ∧
      directGain lowRow34 1386 1401 = 93578229603683954264678447389416036401828 ∧
      directGain lowRow34 1401 1409 = 92904768128948674618619056686686414582404 ∧
      directGain lowRow34 1409 1423 = 91974014201971973911452586556354604668625 ∧
      directGain lowRow34 1423 1427 = 91710613454945809162550337722169205069290 ∧
      directGain lowRow34 1427 1429 = 91579349455045781092441306258933989865850 ∧
      directGain lowRow34 1429 1433 = 91317689088595893432903811747141067433150 ∧
      directGain lowRow34 1433 1439 = 90927283584559152323524829931164984866323 ∧
      directGain lowRow34 1439 1447 = 90410589834277481530625005568996420016472 ∧
      directGain lowRow34 1447 1454 = 180179901208846521736383824954265066078400 ∧
      directGain lowRow34 1454 1474 = 178530354523627218674546804748481103654454 ∧
      directGain lowRow34 1474 1489 = 352062338123029367112186456451855755140161 ∧
      directGain lowRow34 1489 1518 = 261110099391870012954391122083131065963664 ∧
      directGain lowRow34 1518 1539 = 170953360081722226021897868767317600136564 ∧
      directGain lowRow34 1539 1553 = 252685468721105432320036702236694973895072 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 1302) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 1332) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 1371) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 1386) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 1401) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 1409) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 1423) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 1427) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 1429) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 1433) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 1439) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 1447) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 1454) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 1474) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 1489) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 1518) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 1539) _]
  decide +kernel

/-- Score at cutoff 1332 after accounting for bases above 1302. -/
theorem low_34_score_1332 :
    directScore lowRow34 3 1332 = 152364035400650411834921284509322947204103413 := by
  exact direct_score_update (by decide) low_34_score_1302 gains.1 (by decide)

/-- Score at cutoff 1371 after accounting for bases above 1332. -/
theorem low_34_score_1371 :
    directScore lowRow34 3 1371 = 153131992104047181131899713035529390489809853 := by
  exact direct_score_update (by decide) low_34_score_1332 gains.2.1 (by decide)

/-- Score at cutoff 1386 after accounting for bases above 1371. -/
theorem low_34_score_1386 :
    directScore lowRow34 3 1386 = 153892685195419914833063290621087407752962273 := by
  exact direct_score_update (by decide) low_34_score_1371 gains.2.2.1 (by decide)

/-- Score at cutoff 1401 after accounting for bases above 1386. -/
theorem low_34_score_1401 :
    directScore lowRow34 3 1401 = 154266998113834650650122004410645071898569585 := by
  exact direct_score_update (by decide) low_34_score_1386 gains.2.2.2.1 (by decide)

/-- Score at cutoff 1409 after accounting for bases above 1401. -/
theorem low_34_score_1409 :
    directScore lowRow34 3 1409 = 154638617186350445348596480637391817556899201 := by
  exact direct_score_update (by decide) low_34_score_1401 gains.2.2.2.2.1 (by decide)

/-- Score at cutoff 1423 after accounting for bases above 1409. -/
theorem low_34_score_1423 :
    directScore lowRow34 3 1423 = 155006513243158333244242290983617235975573701 := by
  exact direct_score_update (by decide) low_34_score_1409 gains.2.2.2.2.2.1 (by decide)

/-- Score at cutoff 1427 after accounting for bases above 1423. -/
theorem low_34_score_1427 :
    directScore lowRow34 3 1427 = 155373355696978116480892492334505912795850861 := by
  exact direct_score_update (by decide) low_34_score_1423 gains.2.2.2.2.2.2.1 (by decide)

/-- Score at cutoff 1429 after accounting for bases above 1427. -/
theorem low_34_score_1429 :
    directScore lowRow34 3 1429 = 155739673094798299605262257559541648755314261 := by
  exact direct_score_update (by decide) low_34_score_1427 gains.2.2.2.2.2.2.2.1 (by decide)

/-- Score at cutoff 1433 after accounting for bases above 1429. -/
theorem low_34_score_1433 :
    directScore lowRow34 3 1433 = 156104943851152683178993872806530213025046861 := by
  exact direct_score_update (by decide) low_34_score_1429 gains.2.2.2.2.2.2.2.2.1 (by decide)

/-- Score at cutoff 1439 after accounting for bases above 1433. -/
theorem low_34_score_1439 :
    directScore lowRow34 3 1439 = 156468652985490919788287972126254872964512153 := by
  exact direct_score_update (by decide) low_34_score_1433 gains.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Score at cutoff 1447 after accounting for bases above 1439. -/
theorem low_34_score_1447 :
    directScore lowRow34 3 1447 = 156830295344828029714410472148530858644578041 := by
  exact direct_score_update (by decide) low_34_score_1439 gains.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Score at cutoff 1454 after accounting for bases above 1447. -/
theorem low_34_score_1454 :
    directScore lowRow34 3 1454 = 157551014949663415801356007448347918908891641 := by
  exact direct_score_update (by decide) low_34_score_1447 gains.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Score at cutoff 1474 after accounting for bases above 1454. -/
theorem low_34_score_1474 :
    directScore lowRow34 3 1474 = 158265136367757924676054194667341843323509457 := by
  exact
    direct_score_update (by decide) low_34_score_1454 gains.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Score at cutoff 1489 after accounting for bases above 1474. -/
theorem low_34_score_1489 :
    directScore lowRow34 3 1489 = 159673385720250042144502940493149266344070101 := by
  exact
    direct_score_update (by decide) low_34_score_1474 gains.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Score at cutoff 1518 after accounting for bases above 1489. -/
theorem low_34_score_1518 :
    directScore lowRow34 3 1518 = 160717826117817522196320504981481790607924757 := by
  exact
    direct_score_update (by decide) low_34_score_1489 gains.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      (by decide)

/-- Score at cutoff 1539 after accounting for bases above 1518. -/
theorem low_34_score_1539 :
    directScore lowRow34 3 1539 = 161401639558144411100408096456551061008471013 := by
  exact
    direct_score_update (by decide) low_34_score_1518 gains.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      (by decide)

/-- Score at cutoff 1553 after accounting for bases above 1539. -/
theorem low_34_score_1553 :
    directScore lowRow34 3 1553 = 162412381433028832829688243265497840904051301 := by
  exact
    direct_score_update (by decide) low_34_score_1539 gains.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      (by decide)

end PseudoPrime.PrimeTestBounds.MillerRabin
