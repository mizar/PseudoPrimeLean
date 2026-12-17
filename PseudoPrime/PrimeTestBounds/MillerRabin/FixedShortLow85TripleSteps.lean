/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLow85TripleInitial
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLowRow78
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMask

/-! # Updating the triple test for row 85 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem gains0 :
    directGain lowRow85 72053 72313 = 31599595743765478158658845496202145499878030 ∧
    directGain lowRow85 72313 72617 = 27677745449956811922209755735593798168985530 ∧
    directGain lowRow85 72617 72869 = 27560940172059392179617238758663670403853870 ∧
    directGain lowRow85 72869 73121 = 33682218056968360982280407475378977802783180 ∧
    directGain lowRow85 73121 73421 = 27302400369330736669642897333798445247105530 ∧
    directGain lowRow85 73421 73673 = 28417441796947505153217911689193781371869550 ∧
    directGain lowRow85 73673 73907 = 25844991027629734561539084266124417809782584 ∧
    directGain lowRow85 73907 74167 = 26955297091568300375898839151357478953352685 ∧
    directGain lowRow85 74167 74419 = 30509234878861907636230886800734865380685280 ∧
    directGain lowRow85 74419 74699 = 26733683323242721305768255081444405501843777 ∧
    directGain lowRow85 74699 74941 = 33874646282717811337094941210210368344452810 ∧
    directGain lowRow85 74941 75253 = 28888063205559616115538724470624019205928969 ∧
    directGain lowRow85 75253 75521 = 26369685023706648189143012249828688978267112 ∧
    directGain lowRow85 75521 75767 = 31034816099458639391084736332209915575260915 ∧
    directGain lowRow85 75767 76039 = 28517671009112602256553492309774667763293007 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 72053) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 72313) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 72617) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 72869) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 73121) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 73421) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 73673) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 73907) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 74167) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 74419) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 74699) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 74941) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 75253) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 75521) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 75767) _]
  decide +kernel

/-- Update the triple score by adding bases above 72053 through 72313. -/
theorem low_85_triple_72313 :
    directScore lowRow85 3 72313 = 67915185307816356848084593015477731665570619361 := by
  exact direct_score_update (by decide)
    low_85_triple_72053 gains0.1 (by decide)

/-- Update the triple score by adding bases above 72313 through 72617. -/
theorem low_85_triple_72617 :
    directScore lowRow85 3 72617 = 68025896289616184095773432038420106858246561481 := by
  exact direct_score_update (by decide)
    low_85_triple_72313 gains0.2.1 (by decide)

/-- Update the triple score by adding bases above 72617 through 72869. -/
theorem low_85_triple_72869 :
    directScore lowRow85 3 72869 = 68136140050304421664491900993454761539861976961 := by
  exact direct_score_update (by decide)
    low_85_triple_72617 gains0.2.2.1 (by decide)

/-- Update the triple score by adding bases above 72869 through 73121. -/
theorem low_85_triple_73121 :
    directScore lowRow85 3 73121 = 68270868922532295108421022623356277451073109681 := by
  exact direct_score_update (by decide)
    low_85_triple_72869 gains0.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 73121 through 73421. -/
theorem low_85_triple_73421 :
    directScore lowRow85 3 73421 = 68380078524009618055099594212691471232061531801 := by
  exact direct_score_update (by decide)
    low_85_triple_73121 gains0.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 73421 through 73673. -/
theorem low_85_triple_73673 :
    directScore lowRow85 3 73673 = 68493748291197408075712465859448246357549010001 := by
  exact direct_score_update (by decide)
    low_85_triple_73421 gains0.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 73673 through 73907. -/
theorem low_85_triple_73907 :
    directScore lowRow85 3 73907 = 68597128255307927013958622196512744028788140337 := by
  exact direct_score_update (by decide)
    low_85_triple_73673 gains0.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 73907 through 74167. -/
theorem low_85_triple_74167 :
    directScore lowRow85 3 74167 = 68704949443674200215462217553118173944601551077 := by
  exact direct_score_update (by decide)
    low_85_triple_73907 gains0.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 74167 through 74419. -/
theorem low_85_triple_74419 :
    directScore lowRow85 3 74419 = 68826986383189647846007141100321113406124292197 := by
  exact direct_score_update (by decide)
    low_85_triple_74167 gains0.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 74419 through 74699. -/
theorem low_85_triple_74699 :
    directScore lowRow85 3 74699 = 68933921116482618731230214120646891028131667305 := by
  exact direct_score_update (by decide)
    low_85_triple_74419 gains0.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 74699 through 74941. -/
theorem low_85_triple_74941 :
    directScore lowRow85 3 74941 = 69069419701613489976578593885487732501509478545 := by
  exact direct_score_update (by decide)
    low_85_triple_74699 gains0.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 74941 through 75253. -/
theorem low_85_triple_75253 :
    directScore lowRow85 3 75253 = 69184971954435728441040748783370228578333194421 := by
  exact direct_score_update (by decide)
    low_85_triple_74941 gains0.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 75253 through 75521. -/
theorem low_85_triple_75521 :
    directScore lowRow85 3 75521 = 69290450694530555033797320832369543334246262869 := by
  exact direct_score_update (by decide)
    low_85_triple_75253 gains0.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 75521 through 75767. -/
theorem low_85_triple_75767 :
    directScore lowRow85 3 75767 = 69414589958928389591361659777698382996547306529 := by
  exact direct_score_update (by decide)
    low_85_triple_75521 gains0.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 75767 through 76039. -/
theorem low_85_triple_76039 :
    directScore lowRow85 3 76039 = 69528660642964840000387873746937481667600478557 := by
  exact direct_score_update (by decide)
    low_85_triple_75767 gains0.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (by decide)

private theorem gains15 :
    directGain lowRow85 76039 76303 = 26023186612640380003251869379930776643481247 ∧
    directGain lowRow85 76303 76561 = 25909689468594311631557779801085972324499623 ∧
    directGain lowRow85 76561 76801 = 22289771250581424183526315929954987781892862 ∧
    directGain lowRow85 76801 77003 = 19874502996191084791572078979078540464056377 ∧
    directGain lowRow85 77003 77191 = 17480464116896228639975743799923413703965805 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 76039) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 76303) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 76561) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 76801) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 77003) _]
  decide +kernel

/-- Update the triple score by adding bases above 76039 through 76303. -/
theorem low_85_triple_76303 :
    directScore lowRow85 3 76303 = 69632753389415401520400881224457204774174403545 := by
  exact direct_score_update (by decide)
    low_85_triple_76039 gains15.1 (by decide)

/-- Update the triple score by adding bases above 76303 through 76561. -/
theorem low_85_triple_76561 :
    directScore lowRow85 3 76561 = 69736392147289778766927112343661548663472402037 := by
  exact direct_score_update (by decide)
    low_85_triple_76303 gains15.2.1 (by decide)

/-- Update the triple score by adding bases above 76561 through 76801. -/
theorem low_85_triple_76801 :
    directScore lowRow85 3 76801 = 69825551232292104463661217607381368614599973485 := by
  exact direct_score_update (by decide)
    low_85_triple_76561 gains15.2.2.1 (by decide)

/-- Update the triple score by adding bases above 76801 through 77003. -/
theorem low_85_triple_77003 :
    directScore lowRow85 3 77003 = 69905049244276868802827505923297682776456198993 := by
  exact direct_score_update (by decide)
    low_85_triple_76801 gains15.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 77003 through 77191. -/
theorem low_85_triple_77191 :
    directScore lowRow85 3 77191 = 69974971100744453717387408898497376431272062213 := by
  exact direct_score_update (by decide)
    low_85_triple_77003 gains15.2.2.2.2 (by decide)

end PseudoPrime.PrimeTestBounds.MillerRabin
