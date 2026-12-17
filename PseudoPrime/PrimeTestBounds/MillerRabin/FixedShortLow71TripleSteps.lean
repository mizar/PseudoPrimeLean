/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLow71TripleInitial
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLowRow36
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMask

/-! # Updating the triple test for row 71 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem gains0 :
    directGain lowRow71 23251 23371 = 36557232538958238660676690622478545763273200 ∧
    directGain lowRow71 23371 23509 = 22351031492698576739684168050399066967484296 ∧
    directGain lowRow71 23509 23603 = 33347288670519627111609040620874025887330200 ∧
    directGain lowRow71 23603 23719 = 33198230032907300359296426242061581017951488 ∧
    directGain lowRow71 23719 23857 = 41234712944246067959433082335047878139324112 ∧
    directGain lowRow71 23857 24019 = 49134418370070814919747676407048354319706864 ∧
    directGain lowRow71 24019 24203 = 62267701643716071523375802741541669187621472 ∧
    directGain lowRow71 24203 24443 = 53547401050011781126090443094506529262293046 ∧
    directGain lowRow71 24443 24659 = 42418710357841545712857075800063223203474692 ∧
    directGain lowRow71 24659 24821 = 39403813811272361127653371926164340323879208 ∧
    directGain lowRow71 24821 24979 = 41691836661761990554788448496580740271343638 ∧
    directGain lowRow71 24979 25147 = 36204845564269882990038320046050178455776776 ∧
    directGain lowRow71 25147 25261 = 33406150267159118837288414262596247252859554 ∧
    directGain lowRow71 25261 25423 = 38284798178905320878844207920525163566378682 ∧
    directGain lowRow71 25423 25579 = 32951334067962228623746317175255023165663900 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 23251) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 23371) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 23509) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 23603) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 23719) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 23857) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 24019) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 24203) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 24443) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 24659) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 24821) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 24979) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 25147) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 25261) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 25423) _]
  decide +kernel

/-- Update the triple score by adding bases above 23251 through 23371. -/
theorem low_71_triple_23371 :
    directScore lowRow71 3 23371 = 51050834763087590687739941326141015028207478929 := by
  exact direct_score_update (by decide)
    low_71_triple_23251 gains0.1 (by decide)

/-- Update the triple score by adding bases above 23371 through 23509. -/
theorem low_71_triple_23509 :
    directScore lowRow71 3 23509 = 51140238889058384994698677998342611296077416113 := by
  exact direct_score_update (by decide)
    low_71_triple_23371 gains0.2.1 (by decide)

/-- Update the triple score by adding bases above 23509 through 23603. -/
theorem low_71_triple_23603 :
    directScore lowRow71 3 23603 = 51273628043740463503145114160826107399626736913 := by
  exact direct_score_update (by decide)
    low_71_triple_23509 gains0.2.2.1 (by decide)

/-- Update the triple score by adding bases above 23603 through 23719. -/
theorem low_71_triple_23719 :
    directScore lowRow71 3 23719 = 51406420963872092704582299865794353723698542865 := by
  exact direct_score_update (by decide)
    low_71_triple_23603 gains0.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 23719 through 23857. -/
theorem low_71_triple_23857 :
    directScore lowRow71 3 23857 = 51571359815649076976420032195134545236255839313 := by
  exact direct_score_update (by decide)
    low_71_triple_23719 gains0.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 23857 through 24019. -/
theorem low_71_triple_24019 :
    directScore lowRow71 3 24019 = 51767897489129360236099022900762738653534666769 := by
  exact direct_score_update (by decide)
    low_71_triple_23857 gains0.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 24019 through 24203. -/
theorem low_71_triple_24203 :
    directScore lowRow71 3 24203 = 52016968295704224522192526111728905330285152657 := by
  exact direct_score_update (by decide)
    low_71_triple_24019 gains0.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 24203 through 24443. -/
theorem low_71_triple_24443 :
    directScore lowRow71 3 24443 = 52231157899904271646696887884106931447334324841 := by
  exact direct_score_update (by decide)
    low_71_triple_24203 gains0.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 24443 through 24659. -/
theorem low_71_triple_24659 :
    directScore lowRow71 3 24659 = 52400832741335637829548316187307184340148223609 := by
  exact direct_score_update (by decide)
    low_71_triple_24443 gains0.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 24659 through 24821. -/
theorem low_71_triple_24821 :
    directScore lowRow71 3 24821 = 52558447996580727274058929675011841701443740441 := by
  exact direct_score_update (by decide)
    low_71_triple_24659 gains0.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 24821 through 24979. -/
theorem low_71_triple_24979 :
    directScore lowRow71 3 24979 = 52725215343227775236278083468998164662529114993 := by
  exact direct_score_update (by decide)
    low_71_triple_24821 gains0.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 24979 through 25147. -/
theorem low_71_triple_25147 :
    directScore lowRow71 3 25147 = 52870034725484854768238236749182365376352222097 := by
  exact direct_score_update (by decide)
    low_71_triple_24979 gains0.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 25147 through 25261. -/
theorem low_71_triple_25261 :
    directScore lowRow71 3 25261 = 53003659326553491243587390406232750365363660313 := by
  exact direct_score_update (by decide)
    low_71_triple_25147 gains0.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 25261 through 25423. -/
theorem low_71_triple_25423 :
    directScore lowRow71 3 25423 = 53156798519269112527102767237914851019629175041 := by
  exact direct_score_update (by decide)
    low_71_triple_25261 gains0.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 25423 through 25579. -/
theorem low_71_triple_25579 :
    directScore lowRow71 3 25579 = 53288603855540961441597752506615871112291830641 := by
  exact direct_score_update (by decide)
    low_71_triple_25423 gains0.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (by decide)

private theorem gains15 :
    directGain lowRow71 25579 25703 = 37775971447858491843795075825883836480099784 ∧
    directGain lowRow71 25703 25849 = 35020575663661672394098957550873036346321296 ∧
    directGain lowRow71 25849 26003 = 39738386049634186279351121351294608441464714 ∧
    directGain lowRow71 26003 26161 = 34528578766539307688235457657459060832031762 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 25579) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 25703) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 25849) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 26003) _]
  decide +kernel

/-- Update the triple score by adding bases above 25579 through 25703. -/
theorem low_71_triple_25703 :
    directScore lowRow71 3 25703 = 53439707741332395408972932809919406458212229777 := by
  exact direct_score_update (by decide)
    low_71_triple_25579 gains15.1 (by decide)

/-- Update the triple score by adding bases above 25703 through 25849. -/
theorem low_71_triple_25849 :
    directScore lowRow71 3 25849 = 53579790043987042098549328640122898603597514961 := by
  exact direct_score_update (by decide)
    low_71_triple_25703 gains15.2.1 (by decide)

/-- Update the triple score by adding bases above 25849 through 26003. -/
theorem low_71_triple_26003 :
    directScore lowRow71 3 26003 = 53738743588185578843666733125528077037363373817 := by
  exact direct_score_update (by decide)
    low_71_triple_25849 gains15.2.2.1 (by decide)

/-- Update the triple score by adding bases above 26003 through 26161. -/
theorem low_71_triple_26161 :
    directScore lowRow71 3 26161 = 53876857903251736074419674956157913280691500865 := by
  exact direct_score_update (by decide)
    low_71_triple_26003 gains15.2.2.2 (by decide)

end PseudoPrime.PrimeTestBounds.MillerRabin
