/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortEntryBudget
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortProjected
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidRow01
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidRow01
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLinearWeights
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMask

/-! # Removing uncovered bases on middle row 1 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem full :
    directScore midRow1 3 179871 = 58712590790623957609257226479951098463307940886 := by
  rw [covered_score, ShortRow.mesh_linear]
  decide +kernel

private theorem gain_171154 :
    directGain midRow1 171154 179871 = 306188594554904683037624525343469110268742128 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 171154) _]
  decide +kernel

/-- The direct score at 171154 follows by removing the gains through 179871. -/
theorem entry_1_171154 :
    directScore midRow1 3 171154 = 57487836412404338877106728378577222022232972374 := by
  exact entry_back full (by decide) gain_171154 (by decide +kernel)

private theorem gain_170747 :
    directGain midRow1 170747 171154 = 15175525781327190667784932480344676508706144 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 170747) _]
  decide +kernel

/-- The direct score at 170747 follows by removing the gains through 171154. -/
theorem entry_1_170747 :
    directScore midRow1 3 170747 = 57427134309279030114435588648655843316198147798 := by
  exact entry_back entry_1_171154 (by decide) gain_170747 (by decide +kernel)

private theorem gain_170327 :
    directGain midRow1 170327 170747 = 15221539661865845058842202789330068749827352 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 170327) _]
  decide +kernel

/-- The direct score at 170327 follows by removing the gains through 170747. -/
theorem entry_1_170327 :
    directScore midRow1 3 170327 = 57366248150631566734200219837498523041198838390 := by
  exact entry_back entry_1_170747 (by decide) gain_170327 (by decide +kernel)

private theorem gain_169930 :
    directGain midRow1 169930 170327 = 15702581461508856140643589754070707334393660 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 169930) _]
  decide +kernel

/-- The direct score at 169930 follows by removing the gains through 170327. -/
theorem entry_1_169930 :
    directScore midRow1 3 169930 = 57303437824785531309637645478482240211861263750 := by
  exact entry_back entry_1_170327 (by decide) gain_169930 (by decide +kernel)

private theorem gain_169544 :
    directGain midRow1 169544 169930 = 14874061451662514188708709660711944884494228 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 169544) _]
  decide +kernel

/-- The direct score at 169544 follows by removing the gains through 169930. -/
theorem entry_1_169544 :
    directScore midRow1 3 169544 = 57243941578978881252882810639839392432323286838 := by
  exact entry_back entry_1_169930 (by decide) gain_169544 (by decide +kernel)

private theorem gain_169134 :
    directGain midRow1 169134 169544 = 14480379445922367424860989806673405748552916 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 169134) _]
  decide +kernel

/-- The direct score at 169134 follows by removing the gains through 169544. -/
theorem entry_1_169134 :
    directScore midRow1 3 169134 = 57186020061195191783183366680612698809329075174 := by
  exact entry_back entry_1_169544 (by decide) gain_169134 (by decide +kernel)

private theorem gain_168687 :
    directGain midRow1 168687 169134 = 15406637580767746812108982253465867380168643 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 168687) _]
  decide +kernel

/-- The direct score at 168687 follows by removing the gains through 169134. -/
theorem entry_1_168687 :
    directScore midRow1 3 168687 = 57124393510872120795934930751598835339808400602 := by
  exact entry_back entry_1_169134 (by decide) gain_168687 (by decide +kernel)

private theorem gain_168192 :
    directGain midRow1 168192 168687 = 16789292440039992225272826531244120928042148 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 168192) _]
  decide +kernel

/-- The direct score at 168192 follows by removing the gains through 168687. -/
theorem entry_1_168192 :
    directScore midRow1 3 168192 = 57057236341111960827033839445473858856096232010 := by
  exact entry_back entry_1_168687 (by decide) gain_168192 (by decide +kernel)

private theorem gain_167613 :
    directGain midRow1 167613 168192 = 18634258800416394547542855214808190779561338 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 167613) _]
  decide +kernel

/-- The direct score at 167613 follows by removing the gains through 168192. -/
theorem entry_1_167613 :
    directScore midRow1 3 167613 = 56982699305910295248843668024614626092977986658 := by
  exact entry_back entry_1_168192 (by decide) gain_167613 (by decide +kernel)

private theorem gain_167033 :
    directGain midRow1 167033 167613 = 21836317145915331170987884029841018476198646 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 167033) _]
  decide +kernel

/-- The direct score at 167033 follows by removing the gains through 167613. -/
theorem entry_1_167033 :
    directScore midRow1 3 167033 = 56895354037326633924159716488495262019073192074 := by
  exact entry_back entry_1_167613 (by decide) gain_167033 (by decide +kernel)

private theorem gain_166475 :
    directGain midRow1 166475 167033 = 21922737020378149940731342912786979324338753 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 166475) _]
  decide +kernel

/-- The direct score at 166475 follows by removing the gains through 167033. -/
theorem entry_1_166475 :
    directScore midRow1 3 166475 = 56807663089245121324396791116844114101775837062 := by
  exact entry_back entry_1_167033 (by decide) gain_166475 (by decide +kernel)

private theorem gain_165855 :
    directGain midRow1 165855 166475 = 21124335275299553248861125155914837905100906 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 165855) _]
  decide +kernel

/-- The direct score at 165855 follows by removing the gains through 166475. -/
theorem entry_1_165855 :
    directScore midRow1 3 165855 = 56723165748143923111401346616220454750155433438 := by
  exact entry_back entry_1_166475 (by decide) gain_165855 (by decide +kernel)

private theorem gain_165234 :
    directGain midRow1 165234 165855 = 23484291909364877671687977299049673890549360 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 165234) _]
  decide +kernel

/-- The direct score at 165234 follows by removing the gains through 165855. -/
theorem entry_1_165234 :
    directScore midRow1 3 165234 = 56629228580506463600714594707024256054593235998 := by
  exact entry_back entry_1_165855 (by decide) gain_165234 (by decide +kernel)

private theorem gain_164490 :
    directGain midRow1 164490 165234 = 23606242865839387863470986092768325695944240 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 164490) _]
  decide +kernel

/-- The direct score at 164490 follows by removing the gains through 165234. -/
theorem entry_1_164490 :
    directScore midRow1 3 164490 = 56534803609043106049260710762653182751809459038 := by
  exact entry_back entry_1_165234 (by decide) gain_164490 (by decide +kernel)

private theorem gain_163793 :
    directGain midRow1 163793 164490 = 28300530210249292584304808326334969412932988 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 163793) _]
  decide +kernel

/-- The direct score at 163793 follows by removing the gains through 164490. -/
theorem entry_1_163793 :
    directScore midRow1 3 163793 = 56421601488202108878923491529347842874157727086 := by
  exact entry_back entry_1_164490 (by decide) gain_163793 (by decide +kernel)

private theorem gain_163105 :
    directGain midRow1 163105 163793 = 26619055399709359991422519439887055360812946 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 163105) _]
  decide +kernel

/-- The direct score at 163105 follows by removing the gains through 163793. -/
theorem entry_1_163105 :
    directScore midRow1 3 163105 = 56315125266603271438957801451588294652714475302 := by
  exact entry_back entry_1_163793 (by decide) gain_163105 (by decide +kernel)

private theorem gain_162463 :
    directGain midRow1 162463 163105 = 26296719145046198826128279514890432365558755 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 162463) _]
  decide +kernel

/-- The direct score at 162463 follows by removing the gains through 163105. -/
theorem entry_1_162463 :
    directScore midRow1 3 162463 = 56209938390023086643653288333528732923252240282 := by
  exact entry_back entry_1_163105 (by decide) gain_162463 (by decide +kernel)

private theorem gain_161746 :
    directGain midRow1 161746 162463 = 24579443582444402548096770142700791961986643 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 161746) _]
  decide +kernel

/-- The direct score at 161746 follows by removing the gains through 162463. -/
theorem entry_1_161746 :
    directScore midRow1 3 161746 = 56111620615693309033460901252957929755404293710 := by
  exact entry_back entry_1_162463 (by decide) gain_161746 (by decide +kernel)

private theorem gain_161028 :
    directGain midRow1 161028 161746 = 27508575482987548293269144628923781927032180 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 161028) _]
  decide +kernel

/-- The direct score at 161028 follows by removing the gains through 161746. -/
theorem entry_1_161028 :
    directScore midRow1 3 161028 = 56001586313761358840287824674442234627696164990 := by
  exact entry_back entry_1_161746 (by decide) gain_161028 (by decide +kernel)

private theorem gain_160343 :
    directGain midRow1 160343 161028 = 27658655435732729008179898823628667972922058 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 160343) _]
  decide +kernel

/-- The direct score at 160343 follows by removing the gains through 161028. -/
theorem entry_1_160343 :
    directScore midRow1 3 160343 = 55890951692018427924255105079147719955804476758 := by
  exact entry_back entry_1_161028 (by decide) gain_160343 (by decide +kernel)

private theorem gain_159681 :
    directGain midRow1 159681 160343 = 26394638677422067204661943282333649517307069 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 159681) _]
  decide +kernel

/-- The direct score at 159681 follows by removing the gains through 160343. -/
theorem entry_1_159681 :
    directScore midRow1 3 159681 = 55785373137308739655436457306018385357735248482 := by
  exact entry_back entry_1_160343 (by decide) gain_159681 (by decide +kernel)

private theorem gain_159054 :
    directGain midRow1 159054 159681 = 25571877973045404629634787088294789867471694 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 159054) _]
  decide +kernel

/-- The direct score at 159054 follows by removing the gains through 159681. -/
theorem entry_1_159054 :
    directScore midRow1 3 159054 = 55683085625416558036917918157665206198265361706 := by
  exact entry_back entry_1_159681 (by decide) gain_159054 (by decide +kernel)

private theorem gain_158363 :
    directGain midRow1 158363 159054 = 24278460585926439025727688672138309155727072 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 158363) _]
  decide +kernel

/-- The direct score at 158363 follows by removing the gains through 159054. -/
theorem entry_1_158363 :
    directScore midRow1 3 158363 = 55585971783072852280815007402976652961642453418 := by
  exact entry_back entry_1_159054 (by decide) gain_158363 (by decide +kernel)

private theorem gain_157658 :
    directGain midRow1 157658 158363 = 26799316801417953378349923125515561704708022 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 157658) _]
  decide +kernel

/-- The direct score at 157658 follows by removing the gains through 158363. -/
theorem entry_1_157658 :
    directScore midRow1 3 157658 = 55478774515867180467301607710474590714823621330 := by
  exact entry_back entry_1_158363 (by decide) gain_157658 (by decide +kernel)

private theorem gain_157038 :
    directGain midRow1 157038 157658 = 27425296898820196914499140031938600041204366 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 157038) _]
  decide +kernel

/-- The direct score at 157038 follows by removing the gains through 157658. -/
theorem entry_1_157038 :
    directScore midRow1 3 157038 = 55369073328271899679643611150346836314658803866 := by
  exact entry_back entry_1_157658 (by decide) gain_157038 (by decide +kernel)

private theorem gain_156378 :
    directGain midRow1 156378 157038 = 24170188009850590066253700738194919487073452 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 156378) _]
  decide +kernel

/-- The direct score at 156378 follows by removing the gains through 157038. -/
theorem entry_1_156378 :
    directScore midRow1 3 156378 = 55272392576232497319378596347394056636710510058 := by
  exact entry_back entry_1_157038 (by decide) gain_156378 (by decide +kernel)

private theorem gain_155704 :
    directGain midRow1 155704 156378 = 25761339563992531741744787913292838917349839 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 155704) _]
  decide +kernel

/-- The direct score at 155704 follows by removing the gains through 156378. -/
theorem entry_1_155704 :
    directScore midRow1 3 155704 = 55169347217976527192411617195740885281041110702 := by
  exact entry_back entry_1_156378 (by decide) gain_155704 (by decide +kernel)

private theorem gain_155085 :
    directGain midRow1 155085 155704 = 26372518432173985863174497585732064565749752 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 155085) _]
  decide +kernel

/-- The direct score at 155085 follows by removing the gains through 155704. -/
theorem entry_1_155085 :
    directScore midRow1 3 155085 = 55063857144247831248958919205397957022778111694 := by
  exact entry_back entry_1_155704 (by decide) gain_155085 (by decide +kernel)

end PseudoPrime.PrimeTestBounds.MillerRabin
