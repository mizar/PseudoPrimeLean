/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLowOneB
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLowRow00
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortPowers
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMask

/-! # Direct score updates for row 1 at multiplier 1 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem gains :
    directGain lowRow1 800 893 = 103174908450268777285745244161814441720711852 ∧
    directGain lowRow1 893 912 = 12571089732304190921475539108887627106836924 ∧
    directGain lowRow1 912 926 = 6197243738566612223976402026038232411050168 ∧
    directGain lowRow1 926 933 = 6110491759347900588330596634320068570774636 ∧
    directGain lowRow1 933 940 = 6042155574771857736427076134811846026868172 ∧
    directGain lowRow1 940 947 = 11966369518798121796712222925299181961262188 ∧
    directGain lowRow1 947 961 = 5908238749955982797189754693249033288186176 ∧
    directGain lowRow1 961 968 = 5793975399649666100874918008526130401578988 ∧
    directGain lowRow1 968 975 = 5761813489396842013909439537688965400377912 ∧
    directGain lowRow1 975 982 = 5713966220098271495112319734571023534808972 ∧
    directGain lowRow1 982 989 = 5666587147267618437365080354035277512837636 ∧
    directGain lowRow1 989 996 = 5604130948403091550149899048349339414722016 ∧
    directGain lowRow1 996 1000 = 5558848800017987915378291727576349975472466 := by
  rw [direct_gain_small _ _ (by decide : 893 ≤ 1000)]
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

/-- Score at cutoff 893 after accounting for bases above 800. -/
theorem low_1_score_893 :
    directScore lowRow1 1 893 = 3255899187464341703136734302061151952672031553 := by
  exact direct_score_update (by decide)
    low_1_score_800 gains.1 (by decide)

/-- Score at cutoff 912 after accounting for bases above 893. -/
theorem low_1_score_912 :
    directScore lowRow1 1 912 = 3281041366928950084979685380278927206885705401 := by
  exact direct_score_update (by decide)
    low_1_score_893 gains.2.1 (by decide)

/-- Score at cutoff 926 after accounting for bases above 912. -/
theorem low_1_score_926 :
    directScore lowRow1 1 926 = 3293435854406083309427638184331003671707805737 := by
  exact direct_score_update (by decide)
    low_1_score_912 gains.2.2.1 (by decide)

/-- Score at cutoff 933 after accounting for bases above 926. -/
theorem low_1_score_933 :
    directScore lowRow1 1 933 = 3305656837924779110604299377599643808849355009 := by
  exact direct_score_update (by decide)
    low_1_score_926 gains.2.2.2.1 (by decide)

/-- Score at cutoff 940 after accounting for bases above 933. -/
theorem low_1_score_940 :
    directScore lowRow1 1 940 = 3317741149074322826077153529869267500903091353 := by
  exact direct_score_update (by decide)
    low_1_score_933 gains.2.2.2.2.1 (by decide)

/-- Score at cutoff 947 after accounting for bases above 940. -/
theorem low_1_score_947 :
    directScore lowRow1 1 947 = 3341673888111919069670577975719865864825615729 := by
  exact direct_score_update (by decide)
    low_1_score_940 gains.2.2.2.2.2.1 (by decide)

/-- Score at cutoff 961 after accounting for bases above 947. -/
theorem low_1_score_961 :
    directScore lowRow1 1 961 = 3353490365611831035264957485106363931401988081 := by
  exact direct_score_update (by decide)
    low_1_score_947 gains.2.2.2.2.2.2.1 (by decide)

/-- Score at cutoff 968 after accounting for bases above 961. -/
theorem low_1_score_968 :
    directScore lowRow1 1 968 = 3365078316411130367466707321123416192205146057 := by
  exact direct_score_update (by decide)
    low_1_score_961 gains.2.2.2.2.2.2.2.1 (by decide)

/-- Score at cutoff 975 after accounting for bases above 968. -/
theorem low_1_score_975 :
    directScore lowRow1 1 975 = 3376601943389924051494526200198794123005901881 := by
  exact direct_score_update (by decide)
    low_1_score_968 gains.2.2.2.2.2.2.2.2.1 (by decide)

/-- Score at cutoff 982 after accounting for bases above 975. -/
theorem low_1_score_982 :
    directScore lowRow1 1 982 = 3388029875830120594484750839667936170075519825 := by
  exact direct_score_update (by decide)
    low_1_score_975 gains.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Score at cutoff 989 after accounting for bases above 982. -/
theorem low_1_score_989 :
    directScore lowRow1 1 989 = 3399363050124655831359481000376006725101195097 := by
  exact direct_score_update (by decide)
    low_1_score_982 gains.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Score at cutoff 996 after accounting for bases above 989. -/
theorem low_1_score_996 :
    directScore lowRow1 1 996 = 3410571312021462014459780798472705403930639129 := by
  exact direct_score_update (by decide)
    low_1_score_989 gains.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Score at cutoff 1000 after accounting for bases above 996. -/
theorem low_1_score_1000 :
    directScore lowRow1 1 1000 = 3421689009621497990290537381927858103881584061 := by
  exact direct_score_update (by decide)
    low_1_score_996 gains.2.2.2.2.2.2.2.2.2.2.2.2 (by decide)

end PseudoPrime.PrimeTestBounds.MillerRabin
