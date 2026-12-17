/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLow39TripleInitial
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLowRow36
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMask

/-! # Updating the triple test for row 39 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem gains0 :
    directGain lowRow39 1987 1997 = 15681674612944971306885727321184452364609620 ∧
    directGain lowRow39 1997 2011 = 23413464831779887008367136641699483957641616 ∧
    directGain lowRow39 2011 2039 = 30852631581054524176669396880285403436886351 ∧
    directGain lowRow39 2039 2069 = 22758022333598111628039359374502744639907446 ∧
    directGain lowRow39 2069 2089 = 29999081260827797655748382116789178740577917 ∧
    directGain lowRow39 2089 2113 = 22252608163140801429280666408305053246635595 ∧
    directGain lowRow39 2113 2143 = 36579668633541548663984311405193959831462569 ∧
    directGain lowRow39 2143 2179 = 21653908055494205721847762375198553066190722 ∧
    directGain lowRow39 2179 2213 = 21211955889355789570440346009195351322181652 ∧
    directGain lowRow39 2213 2239 = 20965672528020005593724931995840746523987000 ∧
    directGain lowRow39 2239 2251 = 13880621976068081950124381075877369457600214 ∧
    directGain lowRow39 2251 2273 = 20600416351770525531016380569121709064505586 ∧
    directGain lowRow39 2273 2297 = 27213945261711783702323459363073989368242774 ∧
    directGain lowRow39 2297 2311 = 13477758121265015044619739699603118533366950 ∧
    directGain lowRow39 2311 2347 = 26584192044643396281176982111880497648522854 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 1987) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 1997) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 2011) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 2039) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 2069) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 2089) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 2113) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 2143) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 2179) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 2213) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 2239) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 2251) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 2273) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 2297) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 2311) _]
  decide +kernel

/-- Update the triple score by adding bases above 1987 through 1997. -/
theorem low_39_triple_1997 :
    directScore lowRow39 3 1997 = 16535628742752870039533185083834438912330944698 := by
  exact direct_score_update (by decide)
    low_39_triple_1987 gains0.1 (by decide)

/-- Update the triple score by adding bases above 1997 through 2011. -/
theorem low_39_triple_2011 :
    directScore lowRow39 3 2011 = 16629282602079989587566653630401236848161511162 := by
  exact direct_score_update (by decide)
    low_39_triple_1997 gains0.2.1 (by decide)

/-- Update the triple score by adding bases above 2011 through 2039. -/
theorem low_39_triple_2039 :
    directScore lowRow39 3 2039 = 16752693128404207684273331217922378461909056566 := by
  exact direct_score_update (by decide)
    low_39_triple_2011 gains0.2.2.1 (by decide)

/-- Update the triple score by adding bases above 2039 through 2069. -/
theorem low_39_triple_2069 :
    directScore lowRow39 3 2069 = 16843725217738600130785488655420389440468686350 := by
  exact direct_score_update (by decide)
    low_39_triple_2039 gains0.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 2069 through 2089. -/
theorem low_39_triple_2089 :
    directScore lowRow39 3 2089 = 16963721542781911321408482183887546155430998018 := by
  exact direct_score_update (by decide)
    low_39_triple_2069 gains0.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 2089 through 2113. -/
theorem low_39_triple_2113 :
    directScore lowRow39 3 2113 = 17052731975434474527125604849520766368417540398 := by
  exact direct_score_update (by decide)
    low_39_triple_2089 gains0.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 2113 through 2143. -/
theorem low_39_triple_2143 :
    directScore lowRow39 3 2143 = 17199050649968640721781542095141542207743390674 := by
  exact direct_score_update (by decide)
    low_39_triple_2113 gains0.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 2143 through 2179. -/
theorem low_39_triple_2179 :
    directScore lowRow39 3 2179 = 17285666282190617544668933144642336420008153562 := by
  exact direct_score_update (by decide)
    low_39_triple_2143 gains0.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 2179 through 2213. -/
theorem low_39_triple_2213 :
    directScore lowRow39 3 2213 = 17370514105748040702950694528679117825296880170 := by
  exact direct_score_update (by decide)
    low_39_triple_2179 gains0.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 2213 through 2239. -/
theorem low_39_triple_2239 :
    directScore lowRow39 3 2239 = 17454376795860120725325594256662480811392828170 := by
  exact direct_score_update (by decide)
    low_39_triple_2213 gains0.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 2239 through 2251. -/
theorem low_39_triple_2251 :
    directScore lowRow39 3 2251 = 17509899283764393053126091780965990289223229026 := by
  exact direct_score_update (by decide)
    low_39_triple_2239 gains0.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 2251 through 2273. -/
theorem low_39_triple_2273 :
    directScore lowRow39 3 2273 = 17592300949171475155250157303242477125481251370 := by
  exact direct_score_update (by decide)
    low_39_triple_2251 gains0.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 2273 through 2297. -/
theorem low_39_triple_2297 :
    directScore lowRow39 3 2297 = 17701156730218322290059451140694773082954222466 := by
  exact direct_score_update (by decide)
    low_39_triple_2273 gains0.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 2297 through 2311. -/
theorem low_39_triple_2311 :
    directScore lowRow39 3 2311 = 17755067762703382350237930099493185557087690266 := by
  exact direct_score_update (by decide)
    low_39_triple_2297 gains0.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 2311 through 2347. -/
theorem low_39_triple_2347 :
    directScore lowRow39 3 2347 = 17861404530881955935362638027940707547681781682 := by
  exact direct_score_update (by decide)
    low_39_triple_2311 gains0.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (by decide)

end PseudoPrime.PrimeTestBounds.MillerRabin
