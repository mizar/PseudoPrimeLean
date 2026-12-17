/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLow6TripleInitial
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLowRow00
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMask

/-! # Updating the triple test for row 6 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem gains0 :
    directGain lowRow6 77359 77569 = 26724991945851797692459843394389711408342815 ∧
    directGain lowRow6 77569 77813 = 31480051690306049193337172854800398855752245 ∧
    directGain lowRow6 77813 78121 = 26522332584785755696789589661817831221521580 ∧
    directGain lowRow6 78121 78367 = 27614684685181790782517027955010622034083385 ∧
    directGain lowRow6 78367 78649 = 27490682365824116403838272394001313465176985 ∧
    directGain lowRow6 78649 78901 = 27379146949530438612046038352000088434400850 ∧
    directGain lowRow6 78901 79181 = 23709704958935402993789442815902960505455125 ∧
    directGain lowRow6 79181 79411 = 27165009913446542549734777131557825977308705 ∧
    directGain lowRow6 79411 79669 = 25883481692547048874258515351093608323239165 ∧
    directGain lowRow6 79669 79907 = 28128445411849683262153181188759330087810830 ∧
    directGain lowRow6 79907 80191 = 26849561803768250792467120112402242788034635 ∧
    directGain lowRow6 80191 80449 = 26749357526417046264443750036532241365208515 ∧
    directGain lowRow6 80449 80713 = 28946270847706431732190495398076009809341550 ∧
    directGain lowRow6 80713 81001 = 29988789220585182021159759784865664518439631 ∧
    directGain lowRow6 81001 81299 = 34454583058247742975446791884572483725212708 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 77359) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 77569) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 77813) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 78121) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 78367) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 78649) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 78901) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 79181) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 79411) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 79669) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 79907) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 80191) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 80449) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 80713) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 81001) _]
  decide +kernel

/-- Update the triple score by adding bases above 77359 through 77569. -/
theorem low_6_triple_77569 :
    directScore lowRow6 3 77569 = 69134021995609406409031054918377919640061376073 := by
  exact direct_score_update (by decide)
    low_6_triple_77359 gains0.1 (by decide)

/-- Update the triple score by adding bases above 77569 through 77813. -/
theorem low_6_triple_77813 :
    directScore lowRow6 3 77813 = 69259942202370630605804403609797121235484385053 := by
  exact direct_score_update (by decide)
    low_6_triple_77569 gains0.2.1 (by decide)

/-- Update the triple score by adding bases above 77813 through 78121. -/
theorem low_6_triple_78121 :
    directScore lowRow6 3 78121 = 69366031532709773628591561968444392560370471373 := by
  exact direct_score_update (by decide)
    low_6_triple_77813 gains0.2.2.1 (by decide)

/-- Update the triple score by adding bases above 78121 through 78367. -/
theorem low_6_triple_78367 :
    directScore lowRow6 3 78367 = 69476490271450500791721630080264435048506804913 := by
  exact direct_score_update (by decide)
    low_6_triple_78121 gains0.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 78367 through 78649. -/
theorem low_6_triple_78649 :
    directScore lowRow6 3 78649 = 69586453000913797257336983169840440302367512853 := by
  exact direct_score_update (by decide)
    low_6_triple_78367 gains0.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 78649 through 78901. -/
theorem low_6_triple_78901 :
    directScore lowRow6 3 78901 = 69695969588711919011785167323248440656105116253 := by
  exact direct_score_update (by decide)
    low_6_triple_78649 gains0.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 78901 through 79181. -/
theorem low_6_triple_79181 :
    directScore lowRow6 3 79181 = 69790808408547660623760325094512052498126936753 := by
  exact direct_score_update (by decide)
    low_6_triple_78901 gains0.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 79181 through 79411. -/
theorem low_6_triple_79411 :
    directScore lowRow6 3 79411 = 69899468448201446793959264203038283802036171573 := by
  exact direct_score_update (by decide)
    low_6_triple_79181 gains0.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 79411 through 79669. -/
theorem low_6_triple_79669 :
    directScore lowRow6 3 79669 = 70003002374971634989456298264442658235329128233 := by
  exact direct_score_update (by decide)
    low_6_triple_79411 gains0.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 79669 through 79907. -/
theorem low_6_triple_79907 :
    directScore lowRow6 3 79907 = 70115516156619033722504910989197695555680371553 := by
  exact direct_score_update (by decide)
    low_6_triple_79669 gains0.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 79907 through 80191. -/
theorem low_6_triple_80191 :
    directScore lowRow6 3 80191 = 70222914403834106725674779469647304526832510093 := by
  exact direct_score_update (by decide)
    low_6_triple_79907 gains0.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 80191 through 80449. -/
theorem low_6_triple_80449 :
    directScore lowRow6 3 80449 = 70329911833939774910732554469793433492293344153 := by
  exact direct_score_update (by decide)
    low_6_triple_80191 gains0.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 80449 through 80713. -/
theorem low_6_triple_80713 :
    directScore lowRow6 3 80713 = 70445696917330600637661316451385737531530710353 := by
  exact direct_score_update (by decide)
    low_6_triple_80449 gains0.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 80713 through 81001. -/
theorem low_6_triple_81001 :
    directScore lowRow6 3 81001 = 70565652074212941365745955490525200189604468877 := by
  exact direct_score_update (by decide)
    low_6_triple_80713 gains0.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 81001 through 81299. -/
theorem low_6_triple_81299 :
    directScore lowRow6 3 81299 = 70703470406445932337647742658063490124505319709 := by
  exact direct_score_update (by decide)
    low_6_triple_81001 gains0.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (by decide)

private theorem gains15 :
    directGain lowRow6 81299 81637 = 31991793406143108466536289787471640173726484 ∧
    directGain lowRow6 81637 81953 = 34108583297280695973726250183193341814485999 ∧
    directGain lowRow6 81953 82279 = 37333796954823210089359090807886835204004933 ∧
    directGain lowRow6 82279 82657 = 38250692886831768349520240917282481680152643 ∧
    directGain lowRow6 82657 83023 = 31331533830822756771935541836078402355301370 ∧
    directGain lowRow6 83023 83341 = 30055934798437542638336232156579886787001174 ∧
    directGain lowRow6 83341 83641 = 31025093951246085014973257474055730670878672 ∧
    directGain lowRow6 83641 83939 = 25366480086414523470838306961389461222993503 ∧
    directGain lowRow6 83939 84199 = 23061922518783464091020156097705240199143088 ∧
    directGain lowRow6 84199 84437 = 24075543230862447985260343797658928101443207 ∧
    directGain lowRow6 84437 84673 = 22905289586878782827985147203150014381254803 ∧
    directGain lowRow6 84673 84871 = 19564878693249619643018058825198980843048439 ∧
    directGain lowRow6 84871 85103 = 20577823191775532005999936721676532264098832 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 81299) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 81637) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 81953) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 82279) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 82657) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 83023) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 83341) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 83641) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 83939) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 84199) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 84437) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 84673) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 84871) _]
  decide +kernel

/-- Update the triple score by adding bases above 81299 through 81637. -/
theorem low_6_triple_81637 :
    directScore lowRow6 3 81637 = 70831437580070504771513887817213376685200225645 := by
  exact direct_score_update (by decide)
    low_6_triple_81299 gains15.1 (by decide)

/-- Update the triple score by adding bases above 81637 through 81953. -/
theorem low_6_triple_81953 :
    directScore lowRow6 3 81953 = 70967871913259627555408792817946150052458169641 := by
  exact direct_score_update (by decide)
    low_6_triple_81637 gains15.2.1 (by decide)

/-- Update the triple score by adding bases above 81953 through 82279. -/
theorem low_6_triple_82279 :
    directScore lowRow6 3 82279 = 71117207101078920395766229181177697393274189373 := by
  exact direct_score_update (by decide)
    low_6_triple_81953 gains15.2.2.1 (by decide)

/-- Update the triple score by adding bases above 82279 through 82657. -/
theorem low_6_triple_82657 :
    directScore lowRow6 3 82657 = 71270209872626247469164310144846827319994799945 := by
  exact direct_score_update (by decide)
    low_6_triple_82279 gains15.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 82657 through 83023. -/
theorem low_6_triple_83023 :
    directScore lowRow6 3 83023 = 71395536007949538496252052312191140929416005425 := by
  exact direct_score_update (by decide)
    low_6_triple_82657 gains15.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 83023 through 83341. -/
theorem low_6_triple_83341 :
    directScore lowRow6 3 83341 = 71515759747143288666805397240817460476564010121 := by
  exact direct_score_update (by decide)
    low_6_triple_83023 gains15.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 83341 through 83641. -/
theorem low_6_triple_83641 :
    directScore lowRow6 3 83641 = 71639860122948273006865290270713683399247524809 := by
  exact direct_score_update (by decide)
    low_6_triple_83341 gains15.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 83641 through 83939. -/
theorem low_6_triple_83939 :
    directScore lowRow6 3 83939 = 71741326043293931100748643498559241244139498821 := by
  exact direct_score_update (by decide)
    low_6_triple_83641 gains15.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 83939 through 84199. -/
theorem low_6_triple_84199 :
    directScore lowRow6 3 84199 = 71833573733369064957112724122950062204936071173 := by
  exact direct_score_update (by decide)
    low_6_triple_83939 gains15.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 84199 through 84437. -/
theorem low_6_triple_84437 :
    directScore lowRow6 3 84437 = 71929875906292514749053765498140697917341844001 := by
  exact direct_score_update (by decide)
    low_6_triple_84199 gains15.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 84437 through 84673. -/
theorem low_6_triple_84673 :
    directScore lowRow6 3 84673 = 72021497064640029880365706086953297974866863213 := by
  exact direct_score_update (by decide)
    low_6_triple_84437 gains15.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 84673 through 84871. -/
theorem low_6_triple_84871 :
    directScore lowRow6 3 84871 = 72099756579413028358937778322254093898239056969 := by
  exact direct_score_update (by decide)
    low_6_triple_84673 gains15.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 84871 through 85103. -/
theorem low_6_triple_85103 :
    directScore lowRow6 3 85103 = 72182067872180130486961778069140800027295452297 := by
  exact direct_score_update (by decide)
    low_6_triple_84871 gains15.2.2.2.2.2.2.2.2.2.2.2.2 (by decide)

end PseudoPrime.PrimeTestBounds.MillerRabin
