/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLow27Prefix
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLowRow27
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortPowers
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMask

/-! # Direct score updates for row 27 at multiplier 3 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem gains :
    directGain lowRow27 893 912 = 21436290902201228151193035713293501450572460 ∧
    directGain lowRow27 912 926 = 10604313750370711135176838161527986277355160 ∧
    directGain lowRow27 926 933 = 10492433268870340172024888059710122043331100 ∧
    directGain lowRow27 933 940 = 10404271169809299459397324518025251017373180 ∧
    directGain lowRow27 940 947 = 20656333850375068357102930738898973674121500 ∧
    directGain lowRow27 947 961 = 10231419783524408181292490893008665584898880 ∧
    directGain lowRow27 961 968 = 10083848494161092266068656880417220909597340 ∧
    directGain lowRow27 968 975 = 10042296630237621711117524169642777634144280 ∧
    directGain lowRow27 975 982 = 9980467857068249799368437178679261232730300 ∧
    directGain lowRow27 982 989 = 9919229776149174254852685681685340006730260 ∧
    directGain lowRow27 989 996 = 9838482370521685979232795606643774089878880 ∧
    directGain lowRow27 996 1000 = 9778484280070841806486513584993318290922202 := by
  rw [direct_gain_small _ _ (by decide : 912 ≤ 1000)]
  rw [direct_gain_small _ _ (by decide : 926 ≤ 1000)]
  rw [direct_gain_small _ _ (by decide : 933 ≤ 1000)]
  rw [direct_gain_small _ _ (by decide : 940 ≤ 1000)]
  rw [direct_gain_small _ _ (by decide : 947 ≤ 1000)]
  rw [direct_gain_small _ _ (by decide : 961 ≤ 1000)]
  rw [direct_gain_small _ _ (by decide : 968 ≤ 1000)]
  rw [direct_gain_small _ _ (by decide : 975 ≤ 1000)]
  rw [direct_gain_small _ _ (by decide : 982 ≤ 1000)]
  rw [direct_gain_small _ _ (by decide : 989 ≤ 1000)]
  rw [direct_gain_small _ _ (by decide : 996 ≤ 1000)]
  rw [direct_gain_small _ _ (by decide : 1000 ≤ 1000)]
  decide +kernel

/-- Score at cutoff 912 after accounting for bases above 893. -/
theorem low_27_score_912 :
    directScore lowRow27 3 912 = 12129889570599017475242204011304591225738626643 := by
  exact direct_score_update (by decide)
    low_27_score_893 gains.1 (by decide)

/-- Score at cutoff 926 after accounting for bases above 912. -/
theorem low_27_score_926 :
    directScore lowRow27 3 926 = 12172306825600500319782911363950703170848047283 := by
  exact direct_score_update (by decide)
    low_27_score_912 gains.2.1 (by decide)

/-- Score at cutoff 933 after accounting for bases above 926. -/
theorem low_27_score_933 :
    directScore lowRow27 3 933 = 12214276558675981680471010916189543659021371683 := by
  exact direct_score_update (by decide)
    low_27_score_926 gains.2.2.1 (by decide)

/-- Score at cutoff 940 after accounting for bases above 933. -/
theorem low_27_score_940 :
    directScore lowRow27 3 940 = 12255893643355218878308600214261644663090864403 := by
  exact direct_score_update (by decide)
    low_27_score_933 gains.2.2.2.1 (by decide)

/-- Score at cutoff 947 after accounting for bases above 940. -/
theorem low_27_score_947 :
    directScore lowRow27 3 947 = 12338518978756719151737011937217240557787350403 := by
  exact direct_score_update (by decide)
    low_27_score_940 gains.2.2.2.2.1 (by decide)

/-- Score at cutoff 961 after accounting for bases above 947. -/
theorem low_27_score_961 :
    directScore lowRow27 3 961 = 12379444657890816784462181900789275220126945923 := by
  exact direct_score_update (by decide)
    low_27_score_947 gains.2.2.2.2.2.1 (by decide)

/-- Score at cutoff 968 after accounting for bases above 961. -/
theorem low_27_score_968 :
    directScore lowRow27 3 968 = 12419780051867461153526456528310944103765335283 := by
  exact direct_score_update (by decide)
    low_27_score_961 gains.2.2.2.2.2.2.1 (by decide)

/-- Score at cutoff 975 after accounting for bases above 968. -/
theorem low_27_score_975 :
    directScore lowRow27 3 975 = 12459949238388411640370926624989515214301912403 := by
  exact direct_score_update (by decide)
    low_27_score_968 gains.2.2.2.2.2.2.2.1 (by decide)

/-- Score at cutoff 982 after accounting for bases above 975. -/
theorem low_27_score_982 :
    directScore lowRow27 3 982 = 12499871109816684639568400373704232259232833603 := by
  exact direct_score_update (by decide)
    low_27_score_975 gains.2.2.2.2.2.2.2.2.1 (by decide)

/-- Score at cutoff 989 after accounting for bases above 982. -/
theorem low_27_score_989 :
    directScore lowRow27 3 989 = 12539548028921281336587811116430973619259754643 := by
  exact direct_score_update (by decide)
    low_27_score_982 gains.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Score at cutoff 996 after accounting for bases above 989. -/
theorem low_27_score_996 :
    directScore lowRow27 3 996 = 12578901958403368080504742298857548715619270163 := by
  exact direct_score_update (by decide)
    low_27_score_989 gains.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Score at cutoff 1000 after accounting for bases above 996. -/
theorem low_27_score_1000 :
    directScore lowRow27 3 1000 = 12618015895523651447730688353197521988782958971 := by
  exact direct_score_update (by decide)
    low_27_score_996 gains.2.2.2.2.2.2.2.2.2.2.2 (by decide)

end PseudoPrime.PrimeTestBounds.MillerRabin
