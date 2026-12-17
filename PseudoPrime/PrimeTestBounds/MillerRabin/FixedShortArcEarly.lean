/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortArc1210
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortArc1211
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortArc1214
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortArc1218
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortArc1223
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortArc1227
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortArc1235
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortArc1245
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortArc1255
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortArc1265
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortArc1275
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortArc1285
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortArc1295
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortArc1305
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortArc1315
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortArc1326
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortArc1335
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortArc1345
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortArc1355
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortArc1365
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortArc1375
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortArc1381

/-! # Early moving interval of the corrected criterion -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The first continuous range follows by joining the certified
closed comparisons at their exact rational endpoints. -/
theorem fixedShort_arc_early (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove 841.8398 1951.3281 := by
  have h := arc_1210 hrh
  have h := h.join (arc_1211_through_1214 hrh)
  have h := h.join (arc_1214_through_1218 hrh)
  have h := h.join (arc_1218_through_1223 hrh)
  have h := h.join (arc_1223_through_1227 hrh)
  have h := h.join (arc_1227_through_1235 hrh)
  have h := h.join (arc_1235_through_1245 hrh)
  have h := h.join (arc_1245_through_1255 hrh)
  have h := h.join (arc_1255_through_1265 hrh)
  have h := h.join (arc_1265_through_1275 hrh)
  have h := h.join (arc_1275_through_1285 hrh)
  have h := h.join (arc_1285_through_1295 hrh)
  have h := h.join (arc_1295_through_1305 hrh)
  have h := h.join (arc_1305_through_1315 hrh)
  have h := h.join (arc_1315_through_1326 hrh)
  have h := h.join (arc_1326_through_1335 hrh)
  have h := h.join (arc_1335_through_1345 hrh)
  have h := h.join (arc_1345_through_1355 hrh)
  have h := h.join (arc_1355_through_1365 hrh)
  have h := h.join (arc_1365_through_1375 hrh)
  have h := h.join (arc_1375_through_1381 hrh)
  have h := h.join (arc_1381 hrh)
  exact h

end PseudoPrime.PrimeTestBounds.MillerRabin
