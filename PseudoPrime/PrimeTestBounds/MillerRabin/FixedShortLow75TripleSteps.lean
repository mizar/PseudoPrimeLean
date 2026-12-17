/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLow75TripleInitial
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLowRow36
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMask

/-! # Updating the triple test for row 75 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem gains0 :
    directGain lowRow75 47123 47251 = 14823234424914202535645482993207848527155507 ∧
    directGain lowRow75 47251 47387 = 18797129837533258922736385118652357340257011 ∧
    directGain lowRow75 47387 47533 = 20065166842406320942303416825306411324296628 ∧
    directGain lowRow75 47533 47701 = 21319470866642878032155786956088113860851418 ∧
    directGain lowRow75 47701 47869 = 22560527520757224310357832932767572761005600 ∧
    directGain lowRow75 47869 48049 = 21139163539557923616966605389728597484542509 ∧
    directGain lowRow75 48049 48239 = 19724202780964259928826183932672852506596989 ∧
    directGain lowRow75 48239 48397 = 17021717397854211374577287922375246588222904 ∧
    directGain lowRow75 48397 48541 = 22170627916099417973519866772404688972937149 ∧
    directGain lowRow75 48541 48679 = 16891384471286474054237939147587972465482382 ∧
    directGain lowRow75 48679 48859 = 21997583605677255556443346783220769862453024 ∧
    directGain lowRow75 48859 49043 = 21902040425011472912573102335578380727653184 ∧
    directGain lowRow75 49043 49223 = 24368168285407231373913089738298576917890238 ∧
    directGain lowRow75 49223 49433 = 24245818298648043058156264670324362718245598 ∧
    directGain lowRow75 49433 49639 = 24129797580478615514592117645722846337322982 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 47123) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 47251) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 47387) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 47533) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 47701) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 47869) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 48049) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 48239) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 48397) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 48541) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 48679) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 48859) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 49043) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 49223) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 49433) _]
  decide +kernel

/-- Update the triple score by adding bases above 47123 through 47251. -/
theorem low_75_triple_47251 :
    directScore lowRow75 3 47251 = 48389982596243989712555681088022302578378387766 := by
  exact direct_score_update (by decide)
    low_75_triple_47123 gains0.1 (by decide)

/-- Update the triple score by adding bases above 47251 through 47387. -/
theorem low_75_triple_47387 :
    directScore lowRow75 3 47387 = 48465171115594122748246626628496912007739415810 := by
  exact direct_score_update (by decide)
    low_75_triple_47251 gains0.2.1 (by decide)

/-- Update the triple score by adding bases above 47387 through 47533. -/
theorem low_75_triple_47533 :
    directScore lowRow75 3 47533 = 48545431782963748032015840295798137653036602322 := by
  exact direct_score_update (by decide)
    low_75_triple_47387 gains0.2.2.1 (by decide)

/-- Update the triple score by adding bases above 47533 through 47701. -/
theorem low_75_triple_47701 :
    directScore lowRow75 3 47701 = 48630709666430319544144463443622490108480007994 := by
  exact direct_score_update (by decide)
    low_75_triple_47533 gains0.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 47701 through 47869. -/
theorem low_75_triple_47869 :
    directScore lowRow75 3 47869 = 48720951776513348441385894775353560399524030394 := by
  exact direct_score_update (by decide)
    low_75_triple_47701 gains0.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 47869 through 48049. -/
theorem low_75_triple_48049 :
    directScore lowRow75 3 48049 = 48805508430671580135853761196912474789462200430 := by
  exact direct_score_update (by decide)
    low_75_triple_47869 gains0.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 48049 through 48239. -/
theorem low_75_triple_48239 :
    directScore lowRow75 3 48239 = 48884405241795437175569065932643166199488588386 := by
  exact direct_score_update (by decide)
    low_75_triple_48049 gains0.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 48239 through 48397. -/
theorem low_75_triple_48397 :
    directScore lowRow75 3 48397 = 48952492111386854021067375084332667185841480002 := by
  exact direct_score_update (by decide)
    low_75_triple_48239 gains0.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 48397 through 48541. -/
theorem low_75_triple_48541 :
    directScore lowRow75 3 48541 = 49041174623051251692961454551422285941733228598 := by
  exact direct_score_update (by decide)
    low_75_triple_48397 gains0.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 48541 through 48679. -/
theorem low_75_triple_48679 :
    directScore lowRow75 3 48679 = 49108740160936397589178406308012637831595158126 := by
  exact direct_score_update (by decide)
    low_75_triple_48541 gains0.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 48679 through 48859. -/
theorem low_75_triple_48859 :
    directScore lowRow75 3 48859 = 49196730495359106611404179695145520911044970222 := by
  exact direct_score_update (by decide)
    low_75_triple_48679 gains0.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 48859 through 49043. -/
theorem low_75_triple_49043 :
    directScore lowRow75 3 49043 = 49284338657059152503054472104487834433955582958 := by
  exact direct_score_update (by decide)
    low_75_triple_48859 gains0.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 49043 through 49223. -/
theorem low_75_triple_49223 :
    directScore lowRow75 3 49223 = 49381811330200781428550124463441028741627143910 := by
  exact direct_score_update (by decide)
    low_75_triple_49043 gains0.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 49223 through 49433. -/
theorem low_75_triple_49433 :
    directScore lowRow75 3 49433 = 49478794603395373600782749522122326192500126302 := by
  exact direct_score_update (by decide)
    low_75_triple_49223 gains0.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 49433 through 49639. -/
theorem low_75_triple_49639 :
    directScore lowRow75 3 49639 = 49575313793717288062841117992705217577849418230 := by
  exact direct_score_update (by decide)
    low_75_triple_49433 gains0.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (by decide)

private theorem gains15 :
    directGain lowRow75 49639 49831 = 24006479501723096590582403595823063052392326 ∧
    directGain lowRow75 49831 50033 = 22634828928728960466805058001385320778195720 ∧
    directGain lowRow75 50033 50231 = 26284407095671099156841756989465419809097468 ∧
    directGain lowRow75 50231 50441 = 23653986772042564455267251213608622272375172 ∧
    directGain lowRow75 50441 50651 = 22292723016676052934576879251874504688437750 ∧
    directGain lowRow75 50651 50839 = 16019833298051329749718131065206349170408200 ∧
    directGain lowRow75 50839 50971 = 15960416247744162262259402484330213167725616 ∧
    directGain lowRow75 50971 51109 = 12238146111379685596476429594091923423576972 ∧
    directGain lowRow75 51109 51217 = 13418662993017007870541096594885438401831012 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 49639) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 49831) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 50033) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 50231) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 50441) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 50651) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 50839) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 50971) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 51109) _]
  decide +kernel

/-- Update the triple score by adding bases above 49639 through 49831. -/
theorem low_75_triple_49831 :
    directScore lowRow75 3 49831 = 49671339711724180449203447607088509830058987534 := by
  exact direct_score_update (by decide)
    low_75_triple_49639 gains15.1 (by decide)

/-- Update the triple score by adding bases above 49831 through 50033. -/
theorem low_75_triple_50033 :
    directScore lowRow75 3 50033 = 49761879027439096291070667839094051113171770414 := by
  exact direct_score_update (by decide)
    low_75_triple_49831 gains15.2.1 (by decide)

/-- Update the triple score by adding bases above 50033 through 50231. -/
theorem low_75_triple_50231 :
    directScore lowRow75 3 50231 = 49867016655821780687698034867051912792408160286 := by
  exact direct_score_update (by decide)
    low_75_triple_50033 gains15.2.2.1 (by decide)

/-- Update the triple score by adding bases above 50231 through 50441. -/
theorem low_75_triple_50441 :
    directScore lowRow75 3 50441 = 49961632602909950945519103871906347281497660974 := by
  exact direct_score_update (by decide)
    low_75_triple_50231 gains15.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 50441 through 50651. -/
theorem low_75_triple_50651 :
    directScore lowRow75 3 50651 = 50050803494976655157257411388913845300251411974 := by
  exact direct_score_update (by decide)
    low_75_triple_50441 gains15.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 50651 through 50839. -/
theorem low_75_triple_50839 :
    directScore lowRow75 3 50839 = 50114882828168860476256283913174670696933044774 := by
  exact direct_score_update (by decide)
    low_75_triple_50651 gains15.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 50839 through 50971. -/
theorem low_75_triple_50971 :
    directScore lowRow75 3 50971 = 50178724493159837125305321523111991549603947238 := by
  exact direct_score_update (by decide)
    low_75_triple_50839 gains15.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 50971 through 51109. -/
theorem low_75_triple_51109 :
    directScore lowRow75 3 51109 = 50227677077605355867691227241488359243298255126 := by
  exact direct_score_update (by decide)
    low_75_triple_50971 gains15.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 51109 through 51217. -/
theorem low_75_triple_51217 :
    directScore lowRow75 3 51217 = 50281351729577423899173391627867900996905579174 := by
  exact direct_score_update (by decide)
    low_75_triple_51109 gains15.2.2.2.2.2.2.2.2 (by decide)

end PseudoPrime.PrimeTestBounds.MillerRabin
