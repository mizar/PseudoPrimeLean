/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortPower229441
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortPower300763
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortPower371293
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortPower436921
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortPower537289
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortPower657721
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortPower769129
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortPower908209
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortPower1038361
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortPower1181569
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortPower1329409
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortPower1510441
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortPower1985281
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortPower2163841
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortPower2399401
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortPower2588881
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortPower2866249
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortPower3179089
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortPower3485689
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortPower3806401
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortPower3996001

/-! # Recovered mass above the direct prefix -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Combining adjacent intervals recovers the extra mass on row 0
from the direct cutoff through four million. -/
theorem mid_0_powers :
    PowerBlock midRow0 179871 4000000 (55254822842262240361/100000000000000000000) := by
  have h := power_0_229441
  have h := h.join power_0_300763 (34110878507587494003/100000000000000000000)
    (by decide +kernel)
  have h := h.join power_0_371293 (42536543521072591903/100000000000000000000)
    (by decide +kernel)
  have h := h.join power_0_436921 (24087981663656371983/50000000000000000000)
    (by decide +kernel)
  have h := h.join power_0_537289 (51307396290078922741/100000000000000000000)
    (by decide +kernel)
  have h := h.join power_0_657721 (53390683639611083471/100000000000000000000)
    (by decide +kernel)
  have h := h.join power_0_769129 (54422045437639096357/100000000000000000000)
    (by decide +kernel)
  have h := h.join power_0_908209 (6866319425040030413/12500000000000000000)
    (by decide +kernel)
  have h := h.join power_0_1038361 (55138025719142755907/100000000000000000000)
    (by decide +kernel)
  have h := h.join power_0_1181569 (27612067020137035469/50000000000000000000)
    (by decide +kernel)
  have h := h.join power_0_1329409 (13812360347344481999/25000000000000000000)
    (by decide +kernel)
  have h := h.join power_0_1510441 (27625086776774671359/50000000000000000000)
    (by decide +kernel)
  have h := h.join power_0_1985281 (27625089887806742253/50000000000000000000)
    (by decide +kernel)
  have h := h.join power_0_2163841 (27625446137726304991/50000000000000000000)
    (by decide +kernel)
  have h := h.join power_0_2399401 (55252326757656011543/100000000000000000000)
    (by decide +kernel)
  have h := h.join power_0_2588881 (27626778852224002373/50000000000000000000)
    (by decide +kernel)
  have h := h.join power_0_2866249 (55254392309722825117/100000000000000000000)
    (by decide +kernel)
  have h := h.join power_0_3179089 (55254749487476927003/100000000000000000000)
    (by decide +kernel)
  have h := h.join power_0_3485689 (1726713081917154277/3125000000000000000)
    (by decide +kernel)
  have h := h.join power_0_3806401 (55254822603746709637/100000000000000000000)
    (by decide +kernel)
  have h := h.join power_0_3996001 (55254822842262240361/100000000000000000000)
    (by decide +kernel)
  exact h.extend (by decide)

/-- Combining adjacent intervals recovers the extra mass on row 1
from the direct cutoff through four million. -/
theorem mid_1_powers :
    PowerBlock midRow1 179871 4000000 (1287458915221262393/2000000000000000000) := by
  have h := power_1_229441
  have h := h.join power_1_300763 (38279541902726233167/100000000000000000000)
    (by decide +kernel)
  have h := h.join power_1_371293 (48165662935346189583/100000000000000000000)
    (by decide +kernel)
  have h := h.join power_1_436921 (54951579218943637691/100000000000000000000)
    (by decide +kernel)
  have h := h.join power_1_537289 (58853815098060440279/100000000000000000000)
    (by decide +kernel)
  have h := h.join power_1_657721 (15392646147284792649/25000000000000000000)
    (by decide +kernel)
  have h := h.join power_1_769129 (63002208198866097943/100000000000000000000)
    (by decide +kernel)
  have h := h.join power_1_908209 (63766329201446057723/100000000000000000000)
    (by decide +kernel)
  have h := h.join power_1_1038361 (32058685994766647921/50000000000000000000)
    (by decide +kernel)
  have h := h.join power_1_1181569 (200898330495556351/312500000000000000)
    (by decide +kernel)
  have h := h.join power_1_1329409 (1287125723270813243/2000000000000000000)
    (by decide +kernel)
  have h := h.join power_1_1510441 (3218423580456521663/5000000000000000000)
    (by decide +kernel)
  have h := h.join power_1_1985281 (2574744542219678141/4000000000000000000)
    (by decide +kernel)
  have h := h.join power_1_2163841 (2574744542219678141/4000000000000000000)
    (by decide +kernel)
  have h := h.join power_1_2399401 (16092272946121192899/25000000000000000000)
    (by decide +kernel)
  have h := h.join power_1_2588881 (64370390714874302577/100000000000000000000)
    (by decide +kernel)
  have h := h.join power_1_2866249 (8046457957835475133/12500000000000000000)
    (by decide +kernel)
  have h := h.join power_1_3179089 (1609312764200895563/2500000000000000000)
    (by decide +kernel)
  have h := h.join power_1_3485689 (64372833252570402317/100000000000000000000)
    (by decide +kernel)
  have h := h.join power_1_3806401 (32186470789550498263/50000000000000000000)
    (by decide +kernel)
  have h := h.join power_1_3996001 (1287458915221262393/2000000000000000000)
    (by decide +kernel)
  exact h.extend (by decide)

/-- Combining adjacent intervals recovers the extra mass on row 2
from the direct cutoff through four million. -/
theorem mid_2_powers :
    PowerBlock midRow2 179871 4000000 (1857063054393065511/2500000000000000000) := by
  have h := power_2_229441
  have h := h.join power_2_300763 (340355790979529101/800000000000000000)
    (by decide +kernel)
  have h := h.join power_2_371293 (53989373352961006873/100000000000000000000)
    (by decide +kernel)
  have h := h.join power_2_436921 (31012370106090128489/50000000000000000000)
    (by decide +kernel)
  have h := h.join power_2_537289 (66789904765896532571/100000000000000000000)
    (by decide +kernel)
  have h := h.join power_2_657721 (70239403133500953647/100000000000000000000)
    (by decide +kernel)
  have h := h.join power_2_769129 (72153778385756238923/100000000000000000000)
    (by decide +kernel)
  have h := h.join power_2_908209 (36621343932959451447/50000000000000000000)
    (by decide +kernel)
  have h := h.join power_2_1038361 (73789899701698284787/100000000000000000000)
    (by decide +kernel)
  have h := h.join power_2_1181569 (1157577661841317759/1562500000000000000)
    (by decide +kernel)
  have h := h.join power_2_1329409 (74228045972585029127/100000000000000000000)
    (by decide +kernel)
  have h := h.join power_2_1510441 (18567761378151284593/25000000000000000000)
    (by decide +kernel)
  have h := h.join power_2_1985281 (18569540248256545877/25000000000000000000)
    (by decide +kernel)
  have h := h.join power_2_2163841 (18569540248256545877/25000000000000000000)
    (by decide +kernel)
  have h := h.join power_2_2399401 (18569540248256545877/25000000000000000000)
    (by decide +kernel)
  have h := h.join power_2_2588881 (18569670263425014659/25000000000000000000)
    (by decide +kernel)
  have h := h.join power_2_2866249 (37139958549479009423/50000000000000000000)
    (by decide +kernel)
  have h := h.join power_2_3179089 (37140629172378689111/50000000000000000000)
    (by decide +kernel)
  have h := h.join power_2_3485689 (74282019174665109889/100000000000000000000)
    (by decide +kernel)
  have h := h.join power_2_3806401 (37141220130446015613/50000000000000000000)
    (by decide +kernel)
  have h := h.join power_2_3996001 (1857063054393065511/2500000000000000000)
    (by decide +kernel)
  exact h.extend (by decide)

end PseudoPrime.PrimeTestBounds.MillerRabin
