/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLow14TripleInitial
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLowRow00
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMask

/-! # Updating the triple test for row 14 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem gains0 :
    directGain lowRow14 38183 38303 = 24457779371383954395725020793781562129655984 ∧
    directGain lowRow14 38303 38453 = 24361803159252780372921882659445918340827920 ∧
    directGain lowRow14 38453 38593 = 16785354476375615810227929774715057338704208 ∧
    directGain lowRow14 38593 38699 = 22302119482736317308938240462769047635151936 ∧
    directGain lowRow14 38699 38821 = 24086181235434006708559293223386486859143360 ∧
    directGain lowRow14 38821 38971 = 27668435184370839691740163650779609074218864 ∧
    directGain lowRow14 38971 39139 = 29361794456689551494222118584939049733820064 ∧
    directGain lowRow14 39139 39313 = 31053030550641234651875114919297444131290656 ∧
    directGain lowRow14 39313 39499 = 30894997867056888561447911410606565751252480 ∧
    directGain lowRow14 39499 39679 = 30715395246948668150448342212767850938023520 ∧
    directGain lowRow14 39679 39869 = 35917183761497998803277139380442826201078816 ∧
    directGain lowRow14 39869 40087 = 32148307450592262714535496395785539162005728 ∧
    directGain lowRow14 40087 40277 = 33733569714567463974667098798024559398915249 ∧
    directGain lowRow14 40277 40487 = 26454593284928235329271562376466213850296192 ∧
    directGain lowRow14 40487 40639 = 28078906540637903071550543890928877610205593 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 38183) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 38303) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 38453) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 38593) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 38699) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 38821) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 38971) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 39139) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 39313) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 39499) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 39679) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 39869) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 40087) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 40277) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 40487) _]
  decide +kernel

/-- Update the triple score by adding bases above 38183 through 38303. -/
theorem low_14_triple_38303 :
    directScore lowRow14 3 38303 = 54136360034856985331172375788794853146487996914 := by
  exact direct_score_update (by decide)
    low_14_triple_38183 gains0.1 (by decide)

/-- Update the triple score by adding bases above 38303 through 38453. -/
theorem low_14_triple_38453 :
    directScore lowRow14 3 38453 = 54233807247493996452664063319432636819851308594 := by
  exact direct_score_update (by decide)
    low_14_triple_38303 gains0.2.1 (by decide)

/-- Update the triple score by adding bases above 38453 through 38593. -/
theorem low_14_triple_38593 :
    directScore lowRow14 3 38593 = 54300948665399498915904975038531497049206125426 := by
  exact direct_score_update (by decide)
    low_14_triple_38453 gains0.2.2.1 (by decide)

/-- Update the triple score by adding bases above 38593 through 38699. -/
theorem low_14_triple_38699 :
    directScore lowRow14 3 38699 = 54390157143330444185140728000382573239746733170 := by
  exact direct_score_update (by decide)
    low_14_triple_38593 gains0.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 38699 through 38821. -/
theorem low_14_triple_38821 :
    directScore lowRow14 3 38821 = 54486501868272180211974965173276119187183306610 := by
  exact direct_score_update (by decide)
    low_14_triple_38699 gains0.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 38821 through 38971. -/
theorem low_14_triple_38971 :
    directScore lowRow14 3 38971 = 54597175609009663570741925827879237623480182066 := by
  exact direct_score_update (by decide)
    low_14_triple_38821 gains0.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 38971 through 39139. -/
theorem low_14_triple_39139 :
    directScore lowRow14 3 39139 = 54714622786836421776718814302218993822415462322 := by
  exact direct_score_update (by decide)
    low_14_triple_38971 gains0.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 39139 through 39313. -/
theorem low_14_triple_39313 :
    directScore lowRow14 3 39313 = 54838834909038986715326314761896183598940624946 := by
  exact direct_score_update (by decide)
    low_14_triple_39139 gains0.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 39313 through 39499. -/
theorem low_14_triple_39499 :
    directScore lowRow14 3 39499 = 54962414900507214269572106407538609861945634866 := by
  exact direct_score_update (by decide)
    low_14_triple_39313 gains0.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 39499 through 39679. -/
theorem low_14_triple_39679 :
    directScore lowRow14 3 39679 = 55085276481495008942173899776389681265697728946 := by
  exact direct_score_update (by decide)
    low_14_triple_39499 gains0.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 39679 through 39869. -/
theorem low_14_triple_39869 :
    directScore lowRow14 3 39869 = 55228945216541000937387008333911452570502044210 := by
  exact direct_score_update (by decide)
    low_14_triple_39679 gains0.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 39869 through 40087. -/
theorem low_14_triple_40087 :
    directScore lowRow14 3 40087 = 55357538446343369988245150319494594727150067122 := by
  exact direct_score_update (by decide)
    low_14_triple_39869 gains0.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 40087 through 40277. -/
theorem low_14_triple_40277 :
    directScore lowRow14 3 40277 = 55492472725201639844143818714686692964745728118 := by
  exact direct_score_update (by decide)
    low_14_triple_40087 gains0.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 40277 through 40487. -/
theorem low_14_triple_40487 :
    directScore lowRow14 3 40487 = 55598291098341352785460904964192557820146912886 := by
  exact direct_score_update (by decide)
    low_14_triple_40277 gains0.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 40487 through 40639. -/
theorem low_14_triple_40639 :
    directScore lowRow14 3 40639 = 55710606724503904397747107139756273330587735258 := by
  exact direct_score_update (by decide)
    low_14_triple_40487 gains0.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (by decide)

private theorem gains15 :
    directGain lowRow14 40639 40819 = 22686338324750183533939590433233204434902849 ∧
    directGain lowRow14 40819 40949 = 26077812185826601497836903648023790637139747 ∧
    directGain lowRow14 40949 41113 = 22498680927326368362310248747906274284365239 ∧
    directGain lowRow14 41113 41243 = 31012649945163577820704528733133170675971842 ∧
    directGain lowRow14 41243 41443 = 27434710744661407554232576830106911519053765 ∧
    directGain lowRow14 41443 41611 = 28985569739036889996829929884351180075345973 ∧
    directGain lowRow14 41611 41777 = 28856465557661192588164485182933131296522091 ∧
    directGain lowRow14 41777 41969 = 33748776803262322845696317752712839141984478 ∧
    directGain lowRow14 41969 42179 = 31895081734040674668556653675893682868147441 ∧
    directGain lowRow14 42179 42373 = 35046975229406162412688116917570474109639122 ∧
    directGain lowRow14 42373 42589 = 41474739624471330288457219295206433306775270 ∧
    directGain lowRow14 42589 42853 = 44453717150282551962407145703223986843764728 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 40639) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 40819) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 40949) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 41113) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 41243) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 41443) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 41611) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 41777) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 41969) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 42179) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 42373) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 42589) _]
  decide +kernel

/-- Update the triple score by adding bases above 40639 through 40819. -/
theorem low_14_triple_40819 :
    directScore lowRow14 3 40819 = 55801352077802905131882865501489206148327346654 := by
  exact direct_score_update (by decide)
    low_14_triple_40639 gains15.1 (by decide)

/-- Update the triple score by adding bases above 40819 through 40949. -/
theorem low_14_triple_40949 :
    directScore lowRow14 3 40949 = 55905663326546211537874213116081301310875905642 := by
  exact direct_score_update (by decide)
    low_14_triple_40819 gains15.2.1 (by decide)

/-- Update the triple score by adding bases above 40949 through 41113. -/
theorem low_14_triple_41113 :
    directScore lowRow14 3 41113 = 55995658050255517011323454111072926408013366598 := by
  exact direct_score_update (by decide)
    low_14_triple_40949 gains15.2.2.1 (by decide)

/-- Update the triple score by adding bases above 41113 through 41243. -/
theorem low_14_triple_41243 :
    directScore lowRow14 3 41243 = 56119708650036171322606272226005459090717253966 := by
  exact direct_score_update (by decide)
    low_14_triple_41113 gains15.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 41243 through 41443. -/
theorem low_14_triple_41443 :
    directScore lowRow14 3 41443 = 56229447493014816952823202533325886736793469026 := by
  exact direct_score_update (by decide)
    low_14_triple_41243 gains15.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 41443 through 41611. -/
theorem low_14_triple_41611 :
    directScore lowRow14 3 41611 = 56345389771970964512810522252863291457094852918 := by
  exact direct_score_update (by decide)
    low_14_triple_41443 gains15.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 41611 through 41777. -/
theorem low_14_triple_41777 :
    directScore lowRow14 3 41777 = 56460815634201609283163180193595023982280941282 := by
  exact direct_score_update (by decide)
    low_14_triple_41611 gains15.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 41777 through 41969. -/
theorem low_14_triple_41969 :
    directScore lowRow14 3 41969 = 56595810741414658574545965464605875338848879194 := by
  exact direct_score_update (by decide)
    low_14_triple_41777 gains15.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 41969 through 42179. -/
theorem low_14_triple_42179 :
    directScore lowRow14 3 42179 = 56723391068350821273220192079309450070321468958 := by
  exact direct_score_update (by decide)
    low_14_triple_41969 gains15.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 42179 through 42373. -/
theorem low_14_triple_42373 :
    directScore lowRow14 3 42373 = 56863578969268445922870944546979731966760025446 := by
  exact direct_score_update (by decide)
    low_14_triple_42179 gains15.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 42373 through 42589. -/
theorem low_14_triple_42589 :
    directScore lowRow14 3 42589 = 57029477927766331244024773424160557699987126526 := by
  exact direct_score_update (by decide)
    low_14_triple_42373 gains15.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 42589 through 42853. -/
theorem low_14_triple_42853 :
    directScore lowRow14 3 42853 = 57207292796367461451874402006973453647362185438 := by
  exact direct_score_update (by decide)
    low_14_triple_42589 gains15.2.2.2.2.2.2.2.2.2.2.2 (by decide)

end PseudoPrime.PrimeTestBounds.MillerRabin
