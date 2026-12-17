/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLow25B
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLowRow25
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortPowers
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMask

/-! # Direct score updates for row 25 at multiplier 3 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem gains :
    directGain lowRow25 800 809 = 110070083833134488097344402173780458749748 ∧
      directGain lowRow25 809 811 = 109805678253070218787008167685454230250670 ∧
      directGain lowRow25 811 821 = 108498192377459429321621183032714198145552 ∧
      directGain lowRow25 821 823 = 108239551096306937277941971440286900340998 ∧
      directGain lowRow25 823 829 = 215194632082616422452224660078769669101644 ∧
      directGain lowRow25 829 839 = 106204520139623814135221154851407966870612 ∧
      directGain lowRow25 839 853 = 104471855244600098521738148754074705611929 ∧
      directGain lowRow25 853 859 = 207727333167904774517959040099422112013639 ∧
      directGain lowRow25 859 863 = 103260720306419029880474598927585106783678 ∧
      directGain lowRow25 863 877 = 101600989393911747127337935880489962131471 ∧
      directGain lowRow25 877 881 = 101134301057888417474888803745382902074112 := by
  rw [direct_gain_small _ _ (by decide : 809 ≤ 1000)]
  rw [direct_gain_small _ _ (by decide : 811 ≤ 1000)]
  rw [direct_gain_small _ _ (by decide : 821 ≤ 1000)]
  rw [direct_gain_small _ _ (by decide : 823 ≤ 1000)]
  rw [direct_gain_small _ _ (by decide : 829 ≤ 1000)]
  rw [direct_gain_small _ _ (by decide : 839 ≤ 1000)]
  rw [direct_gain_small _ _ (by decide : 853 ≤ 1000)]
  rw [direct_gain_small _ _ (by decide : 859 ≤ 1000)]
  rw [direct_gain_small _ _ (by decide : 863 ≤ 1000)]
  rw [direct_gain_small _ _ (by decide : 877 ≤ 1000)]
  rw [direct_gain_small _ _ (by decide : 881 ≤ 1000)]
  decide +kernel

/-- Score at cutoff 809 after accounting for bases above 800. -/
theorem low_25_score_809 :
    directScore lowRow25 3 809 = 113946562860570082760377292268283834163139985 := by
  exact direct_score_update (by decide) low_25_score_800 gains.1 (by decide)

/-- Score at cutoff 811 after accounting for bases above 809. -/
theorem low_25_score_811 :
    directScore lowRow25 3 811 = 114385785573582363635525324939025651084142665 := by
  exact direct_score_update (by decide) low_25_score_809 gains.2.1 (by decide)

/-- Score at cutoff 821 after accounting for bases above 811. -/
theorem low_25_score_821 :
    directScore lowRow25 3 821 = 114819778343092201352811809671156507876724873 := by
  exact direct_score_update (by decide) low_25_score_811 gains.2.2.1 (by decide)

/-- Score at cutoff 823 after accounting for bases above 821. -/
theorem low_25_score_823 :
    directScore lowRow25 3 823 = 115252736547477429101923577556917655478088865 := by
  exact direct_score_update (by decide) low_25_score_821 gains.2.2.2.1 (by decide)

/-- Score at cutoff 829 after accounting for bases above 823. -/
theorem low_25_score_829 :
    directScore lowRow25 3 829 = 116113515075807894791732476197232734154495441 := by
  exact direct_score_update (by decide) low_25_score_823 gains.2.2.2.2.1 (by decide)

/-- Score at cutoff 839 after accounting for bases above 829. -/
theorem low_25_score_839 :
    directScore lowRow25 3 839 = 116538333156366390048273360816638366021977889 := by
  exact direct_score_update (by decide) low_25_score_829 gains.2.2.2.2.2.1 (by decide)

/-- Score at cutoff 853 after accounting for bases above 839. -/
theorem low_25_score_853 :
    directScore lowRow25 3 853 = 116956220577344790442360313411654664844425605 := by
  exact direct_score_update (by decide) low_25_score_839 gains.2.2.2.2.2.2.1 (by decide)

/-- Score at cutoff 859 after accounting for bases above 853. -/
theorem low_25_score_859 :
    directScore lowRow25 3 859 = 117787129910016409540432149572052353292480161 := by
  exact direct_score_update (by decide) low_25_score_853 gains.2.2.2.2.2.2.2.1 (by decide)

/-- Score at cutoff 863 after accounting for bases above 859. -/
theorem low_25_score_863 :
    directScore lowRow25 3 863 = 118200172791242085659954047967762693719614873 := by
  exact direct_score_update (by decide) low_25_score_859 gains.2.2.2.2.2.2.2.2.1 (by decide)

/-- Score at cutoff 877 after accounting for bases above 863. -/
theorem low_25_score_877 :
    directScore lowRow25 3 877 = 118606576748817732648463399711284653568140757 := by
  exact direct_score_update (by decide) low_25_score_863 gains.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Score at cutoff 881 after accounting for bases above 877. -/
theorem low_25_score_881 :
    directScore lowRow25 3 881 = 119011113953049286318362954926266185176437205 := by
  exact direct_score_update (by decide) low_25_score_877 gains.2.2.2.2.2.2.2.2.2.2 (by decide)

end PseudoPrime.PrimeTestBounds.MillerRabin
