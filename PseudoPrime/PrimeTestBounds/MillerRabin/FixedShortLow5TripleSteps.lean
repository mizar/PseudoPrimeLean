/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLow5TripleInitial
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLowRow00
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMask

/-! # Updating the triple test for row 5 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem gains0 :
    directGain lowRow5 26297 26449 = 40305538763340205892162373077036311159881216 ∧
    directGain lowRow5 26449 26597 = 30032691025013652121431456352807278889670256 ∧
    directGain lowRow5 26597 26737 = 44732932111893446686739460867055212958163952 ∧
    directGain lowRow5 26737 26927 = 44421779638229912736296857396661035965690882 ∧
    directGain lowRow5 26927 27109 = 48966908365209791717652337961758143485785150 ∧
    directGain lowRow5 27109 27329 = 38823226679701824690422743796781911783057560 ∧
    directGain lowRow5 27329 27487 = 33694282766792496971087356367956402395009518 ∧
    directGain lowRow5 27487 27631 = 26310970311381669086708785671572763320826016 ∧
    directGain lowRow5 27631 27751 = 30903022589474284035274096909031879745808932 ∧
    directGain lowRow5 27751 27883 = 35502625515447563737914351889948142157748476 ∧
    directGain lowRow5 27883 28031 = 37618063849021604189644854123079342596206974 ∧
    directGain lowRow5 28031 28201 = 35032069077895713103963735481859194743619236 ∧
    directGain lowRow5 28201 28351 = 30141919650202859142976520637596647375543632 ∧
    directGain lowRow5 28351 28477 = 25351586616693962076067375438775275708873720 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 26297) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 26449) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 26597) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 26737) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 26927) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 27109) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 27329) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 27487) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 27631) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 27751) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 27883) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 28031) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 28201) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 28351) _]
  decide +kernel

/-- Update the triple score by adding bases above 26297 through 26449. -/
theorem low_5_triple_26449 :
    directScore lowRow5 3 26449 = 52832991975387315940629123725580613194106225439 := by
  exact direct_score_update (by decide)
    low_5_triple_26297 gains0.1 (by decide)

/-- Update the triple score by adding bases above 26449 through 26597. -/
theorem low_5_triple_26597 :
    directScore lowRow5 3 26597 = 52953122739487370549114849550991842309664906463 := by
  exact direct_score_update (by decide)
    low_5_triple_26449 gains0.2.1 (by decide)

/-- Update the triple score by adding bases above 26597 through 26737. -/
theorem low_5_triple_26737 :
    directScore lowRow5 3 26737 = 53132054467934944335861807394460063161497562271 := by
  exact direct_score_update (by decide)
    low_5_triple_26597 gains0.2.2.1 (by decide)

/-- Update the triple score by adding bases above 26737 through 26927. -/
theorem low_5_triple_26927 :
    directScore lowRow5 3 26927 = 53309741586487863986806994824046707305360325799 := by
  exact direct_score_update (by decide)
    low_5_triple_26737 gains0.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 26927 through 27109. -/
theorem low_5_triple_27109 :
    directScore lowRow5 3 27109 = 53505609219948703153677604175893739879303466399 := by
  exact direct_score_update (by decide)
    low_5_triple_26927 gains0.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 27109 through 27329. -/
theorem low_5_triple_27329 :
    directScore lowRow5 3 27329 = 53660902126667510452439295151080867526435696639 := by
  exact direct_score_update (by decide)
    low_5_triple_27109 gains0.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 27329 through 27487. -/
theorem low_5_triple_27487 :
    directScore lowRow5 3 27487 = 53795679257734680440323644576552693136015734711 := by
  exact direct_score_update (by decide)
    low_5_triple_27329 gains0.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 27487 through 27631. -/
theorem low_5_triple_27631 :
    directScore lowRow5 3 27631 = 53900923138980207116670479719238984189299038775 := by
  exact direct_score_update (by decide)
    low_5_triple_27487 gains0.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 27631 through 27751. -/
theorem low_5_triple_27751 :
    directScore lowRow5 3 27751 = 54024535229338104252811576106875111708282274503 := by
  exact direct_score_update (by decide)
    low_5_triple_27631 gains0.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 27751 through 27883. -/
theorem low_5_triple_27883 :
    directScore lowRow5 3 27883 = 54166545731399894507763233514434904276913268407 := by
  exact direct_score_update (by decide)
    low_5_triple_27751 gains0.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 27883 through 28031. -/
theorem low_5_triple_28031 :
    directScore lowRow5 3 28031 = 54317017986795980924521812930927221647298096303 := by
  exact direct_score_update (by decide)
    low_5_triple_27883 gains0.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 28031 through 28201. -/
theorem low_5_triple_28201 :
    directScore lowRow5 3 28201 = 54457146263107563776937667872854658426272573247 := by
  exact direct_score_update (by decide)
    low_5_triple_28031 gains0.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 28201 through 28351. -/
theorem low_5_triple_28351 :
    directScore lowRow5 3 28351 = 54577713941708375213509573955405045015774747775 := by
  exact direct_score_update (by decide)
    low_5_triple_28201 gains0.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 28351 through 28477. -/
theorem low_5_triple_28477 :
    directScore lowRow5 3 28477 = 54679120288175151061813843457160146118610242655 := by
  exact direct_score_update (by decide)
    low_5_triple_28351 gains0.2.2.2.2.2.2.2.2.2.2.2.2.2 (by decide)

end PseudoPrime.PrimeTestBounds.MillerRabin
