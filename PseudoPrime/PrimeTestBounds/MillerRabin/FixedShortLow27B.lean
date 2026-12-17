/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLow27A
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLowRow27
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortPowers
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMask

/-! # Direct score updates for row 27 at multiplier 3 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem gains :
    directGain lowRow27 1000 1009 = 9660112006035187803001482587250695020164512 ∧
    directGain lowRow27 1009 1016 = 9621143367985350168571853889503185219442940 ∧
    directGain lowRow27 1016 1023 = 19107065241822431291586026232589258365815304 ∧
    directGain lowRow27 1023 1036 = 18878584470678494701513447215218179728457700 ∧
    directGain lowRow27 1036 1050 = 18654568425471717021819270588682620021675036 ∧
    directGain lowRow27 1050 1063 = 27587801028639228508866563504739583567112638 ∧
    directGain lowRow27 1063 1083 = 9099790038961946124038499783428822139791226 ∧
    directGain lowRow27 1083 1089 = 8941229589803716862599836024475171494604664 ∧
    directGain lowRow27 1089 1096 = 17795844968506657348268739558210697587452296 ∧
    directGain lowRow27 1096 1109 = 26411913403166655516303361066062311840084888 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 1000) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 1009) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 1016) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 1023) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 1036) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 1050) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 1063) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 1083) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 1089) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 1096) _]
  decide +kernel

/-- Score at cutoff 1009 after accounting for bases above 1000. -/
theorem low_27_score_1009 :
    directScore lowRow27 3 1009 = 12656656343547792198942694283546524768863617019 := by
  exact direct_score_update (by decide)
    low_27_score_1000 gains.1 (by decide)

/-- Score at cutoff 1016 after accounting for bases above 1009. -/
theorem low_27_score_1016 :
    directScore lowRow27 3 1016 = 12695140917019733599616981699104537509741388779 := by
  exact direct_score_update (by decide)
    low_27_score_1009 gains.2.1 (by decide)

/-- Score at cutoff 1023 after accounting for bases above 1016. -/
theorem low_27_score_1023 :
    directScore lowRow27 3 1023 = 12771569177987023324783325804034894543204649995 := by
  exact direct_score_update (by decide)
    low_27_score_1016 gains.2.2.1 (by decide)

/-- Score at cutoff 1036 after accounting for bases above 1023. -/
theorem low_27_score_1036 :
    directScore lowRow27 3 1036 = 12847083515869737303589379592895767262118480795 := by
  exact direct_score_update (by decide)
    low_27_score_1023 gains.2.2.2.1 (by decide)

/-- Score at cutoff 1050 after accounting for bases above 1036. -/
theorem low_27_score_1050 :
    directScore lowRow27 3 1050 = 12921701789571624171676656675250497742205180939 := by
  exact direct_score_update (by decide)
    low_27_score_1036 gains.2.2.2.2.1 (by decide)

/-- Score at cutoff 1063 after accounting for bases above 1050. -/
theorem low_27_score_1063 :
    directScore lowRow27 3 1063 = 13032052993686181085712122929269456076473631491 := by
  exact direct_score_update (by decide)
    low_27_score_1050 gains.2.2.2.2.2.1 (by decide)

/-- Score at cutoff 1083 after accounting for bases above 1063. -/
theorem low_27_score_1083 :
    directScore lowRow27 3 1083 = 13068452153842028870208276928403171365032796395 := by
  exact direct_score_update (by decide)
    low_27_score_1063 gains.2.2.2.2.2.2.1 (by decide)

/-- Score at cutoff 1089 after accounting for bases above 1083. -/
theorem low_27_score_1089 :
    directScore lowRow27 3 1089 = 13104217072201243737658676272501072051011215051 := by
  exact direct_score_update (by decide)
    low_27_score_1083 gains.2.2.2.2.2.2.2.1 (by decide)

/-- Score at cutoff 1096 after accounting for bases above 1089. -/
theorem low_27_score_1096 :
    directScore lowRow27 3 1096 = 13175400452075270367051751230733914841361024235 := by
  exact direct_score_update (by decide)
    low_27_score_1089 gains.2.2.2.2.2.2.2.2.1 (by decide)

/-- Score at cutoff 1109 after accounting for bases above 1096. -/
theorem low_27_score_1109 :
    directScore lowRow27 3 1109 = 13281048105687936989116964674998164088721363787 := by
  exact direct_score_update (by decide)
    low_27_score_1096 gains.2.2.2.2.2.2.2.2.2 (by decide)

end PseudoPrime.PrimeTestBounds.MillerRabin
