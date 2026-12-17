/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortEntryBudget
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortProjected
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidRow02
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidRow02
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLinearWeights
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMask

/-! # Removing uncovered bases on middle row 2 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem full :
    directScore midRow2 3 179871 = 59714539289016033887310058688965526102123107131 := by
  rw [covered_score, ShortRow.mesh_linear]
  decide +kernel

private theorem gain_179309 :
    directGain midRow2 179309 179871 = 23928852966552451528858561391134711336063020 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 179309) _]
  decide +kernel

/-- The direct score at 179309 follows by removing the gains through 179871. -/
theorem entry_2_179309 :
    directScore midRow2 3 179309 = 59618823877149824081194624443400987256778855051 := by
  exact entry_back full (by decide) gain_179309 (by decide +kernel)

private theorem gain_178697 :
    directGain midRow2 178697 179309 = 22690329799176350086232018560789553464164330 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 178697) _]
  decide +kernel

/-- The direct score at 178697 follows by removing the gains through 179309. -/
theorem entry_2_178697 :
    directScore midRow2 3 178697 = 59528062557953118680849696369157829042922197731 := by
  exact entry_back entry_2_179309 (by decide) gain_178697 (by decide +kernel)

private theorem gain_178158 :
    directGain midRow2 178158 178697 = 22332220167254086512358767756192551656725330 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 178158) _]
  decide +kernel

/-- The direct score at 178158 follows by removing the gains through 178697. -/
theorem entry_2_178158 :
    directScore midRow2 3 178158 = 59438733677284102334800261298133058836295296411 := by
  exact entry_back entry_2_178697 (by decide) gain_178158 (by decide +kernel)

private theorem gain_177580 :
    directGain midRow2 177580 178158 = 19728660873305693183726292266326970247911233 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 177580) _]
  decide +kernel

/-- The direct score at 177580 follows by removing the gains through 178158. -/
theorem entry_2_177580 :
    directScore midRow2 3 177580 = 59359819033790879562065356129067750955303651479 := by
  exact entry_back entry_2_178158 (by decide) gain_177580 (by decide +kernel)

private theorem gain_176927 :
    directGain midRow2 176927 177580 = 21168281114620563669941233731168913672943962 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 176927) _]
  decide +kernel

/-- The direct score at 176927 follows by removing the gains through 177580. -/
theorem entry_2_176927 :
    directScore midRow2 3 176927 = 59275145909332397307385591194143075300611875631 := by
  exact entry_back entry_2_177580 (by decide) gain_176927 (by decide +kernel)

private theorem gain_176372 :
    directGain midRow2 176372 176927 = 23972898092963414269144456611946446994390895 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 176372) _]
  decide +kernel

/-- The direct score at 176372 follows by removing the gains through 176927. -/
theorem entry_2_176372 :
    directScore midRow2 3 176372 = 59179254316960543650309013367695289512634312051 := by
  exact entry_back entry_2_176927 (by decide) gain_176372 (by decide +kernel)

private theorem gain_175926 :
    directGain midRow2 175926 176372 = 20424522590388826258275348374469223619736366 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 175926) _]
  decide +kernel

/-- The direct score at 175926 follows by removing the gains through 176372. -/
theorem entry_2_175926 :
    directScore midRow2 3 175926 = 59097556226598988345275911974197412618155366587 := by
  exact entry_back entry_2_176372 (by decide) gain_175926 (by decide +kernel)

private theorem gain_175468 :
    directGain midRow2 175468 175926 = 16389989878501131625425625321099116412438138 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 175468) _]
  decide +kernel

/-- The direct score at 175468 follows by removing the gains through 175926. -/
theorem entry_2_175468 :
    directScore midRow2 3 175468 = 59031996267084983818774209472913016152505614035 := by
  exact entry_back entry_2_175926 (by decide) gain_175468 (by decide +kernel)

private theorem gain_174921 :
    directGain midRow2 174921 175468 = 16906081188505766321949357601758927533572650 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 174921) _]
  decide +kernel

/-- The direct score at 174921 follows by removing the gains through 175468. -/
theorem entry_2_174921 :
    directScore midRow2 3 174921 = 58964371942330960753486412042505980442371323435 := by
  exact entry_back entry_2_175468 (by decide) gain_174921 (by decide +kernel)

private theorem gain_174386 :
    directGain midRow2 174386 174921 = 20182150764667686686584532908889150854927870 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 174386) _]
  decide +kernel

/-- The direct score at 174386 follows by removing the gains through 174921. -/
theorem entry_2_174386 :
    directScore midRow2 3 174386 = 58883643339272290006740073910870423838951611955 := by
  exact entry_back entry_2_174921 (by decide) gain_174386 (by decide +kernel)

private theorem gain_173887 :
    directGain midRow2 173887 174386 = 19797346057382294171457601289447140209295954 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 173887) _]
  decide +kernel

/-- The direct score at 173887 follows by removing the gains through 174386. -/
theorem entry_2_173887 :
    directScore midRow2 3 173887 = 58804453955042760830054243505712635278114428139 := by
  exact entry_back entry_2_174386 (by decide) gain_173887 (by decide +kernel)

private theorem gain_173387 :
    directGain midRow2 173387 173887 = 18476254616148647131544687360828215389091282 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 173387) _]
  decide +kernel

/-- The direct score at 173387 follows by removing the gains through 173887. -/
theorem entry_2_173387 :
    directScore midRow2 3 173387 = 58730548936578166241528064756269322416558063011 := by
  exact entry_back entry_2_173887 (by decide) gain_173387 (by decide +kernel)

private theorem gain_172860 :
    directGain midRow2 172860 173387 = 18546612388255218388399103703818989641315704 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 172860) _]
  decide +kernel

/-- The direct score at 172860 follows by removing the gains through 173387. -/
theorem entry_2_172860 :
    directScore midRow2 3 172860 = 58656362487025145367974468341454046457992800195 := by
  exact entry_back entry_2_173387 (by decide) gain_172860 (by decide +kernel)

private theorem gain_172409 :
    directGain midRow2 172409 172860 = 19542326932422107599859940411475053998407463 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 172409) _]
  decide +kernel

/-- The direct score at 172409 follows by removing the gains through 172860. -/
theorem entry_2_172409 :
    directScore midRow2 3 172409 = 58578193179295456937575028579808146241999170343 := by
  exact entry_back entry_2_172860 (by decide) gain_172409 (by decide +kernel)

private theorem gain_171956 :
    directGain midRow2 171956 172409 = 16801517295704057373882981088140801763484874 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 171956) _]
  decide +kernel

/-- The direct score at 171956 follows by removing the gains through 172409. -/
theorem entry_2_171956 :
    directScore midRow2 3 171956 = 58510987110112640708079496655455583034945230847 := by
  exact entry_back entry_2_172409 (by decide) gain_171956 (by decide +kernel)

private theorem gain_171560 :
    directGain midRow2 171560 171956 = 16852857842753561946856541301207091983586100 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 171560) _]
  decide +kernel

/-- The direct score at 171560 follows by removing the gains through 171956. -/
theorem entry_2_171560 :
    directScore midRow2 3 171560 = 58443575678741626460292070490250754667010886447 := by
  exact entry_back entry_2_171956 (by decide) gain_171560 (by decide +kernel)

end PseudoPrime.PrimeTestBounds.MillerRabin
