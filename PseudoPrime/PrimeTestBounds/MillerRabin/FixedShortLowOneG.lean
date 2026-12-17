/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLowOneF
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLowRow00
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortPowers
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMask

/-! # Direct score updates for row 1 at multiplier 1 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem gains :
    directGain lowRow1 1553 1575 = 8423811565374520675103521615628179254703654 ∧
    directGain lowRow1 1575 1596 = 5523260647733231537688335547255590038767977 ∧
    directGain lowRow1 1596 1612 = 10780296398877352043084387844367300622324610 ∧
    directGain lowRow1 1612 1644 = 13187714879640387663224532559604705347420252 ∧
    directGain lowRow1 1644 1685 = 10110629849849177521202616530245192701360330 ∧
    directGain lowRow1 1685 1717 = 9747456513332781819531292723242929799139200 ∧
    directGain lowRow1 1717 1748 = 11770306834342618786949617533777574872975330 ∧
    directGain lowRow1 1748 1787 = 11306955394456447235478746868595171433544490 ∧
    directGain lowRow1 1787 1826 = 8731804191259377241263220105542453296148180 ∧
    directGain lowRow1 1826 1857 = 4224997463247152855553093079443817654534400 ∧
    directGain lowRow1 1857 1872 = 6169394867478308748856362472262830576629590 ∧
    directGain lowRow1 1872 1894 = 8119961650488514777482304350409090748457150 ∧
    directGain lowRow1 1894 1924 = 5926890546679293895301200232495344482778710 ∧
    directGain lowRow1 1924 1946 = 3854629174864829836954669240189251963611670 ∧
    directGain lowRow1 1946 1961 = 3786354694676053078399458348999305897473100 ∧
    directGain lowRow1 1961 1976 = 1850309268561713943281427998808348562241790 ∧
    directGain lowRow1 1976 1983 = 1839262512005809852985141664996987787919500 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 1553) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 1575) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 1596) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 1612) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 1644) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 1685) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 1717) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 1748) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 1787) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 1826) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 1857) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 1872) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 1894) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 1924) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 1946) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 1961) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 1976) _]
  decide +kernel

/-- Score at cutoff 1575 after accounting for bases above 1553. -/
theorem low_1_score_1575 :
    directScore lowRow1 1 1575 = 4056019793182077281376886669048171102681683987 := by
  exact direct_score_update (by decide)
    low_1_score_1553 gains.1 (by decide)

/-- Score at cutoff 1596 after accounting for bases above 1575. -/
theorem low_1_score_1596 :
    directScore lowRow1 1 1596 = 4067066314477543744452263340142682282759219941 := by
  exact direct_score_update (by decide)
    low_1_score_1575 gains.2.1 (by decide)

/-- Score at cutoff 1612 after accounting for bases above 1596. -/
theorem low_1_score_1612 :
    directScore lowRow1 1 1612 = 4088626907275298448538432115831416884003869161 := by
  exact direct_score_update (by decide)
    low_1_score_1596 gains.2.2.1 (by decide)

/-- Score at cutoff 1644 after accounting for bases above 1612. -/
theorem low_1_score_1644 :
    directScore lowRow1 1 1644 = 4115002337034579223864881180950626294698709665 := by
  exact direct_score_update (by decide)
    low_1_score_1612 gains.2.2.2.1 (by decide)

/-- Score at cutoff 1685 after accounting for bases above 1644. -/
theorem low_1_score_1685 :
    directScore lowRow1 1 1685 = 4135223596734277578907286414011116680101430325 := by
  exact direct_score_update (by decide)
    low_1_score_1644 gains.2.2.2.2.1 (by decide)

/-- Score at cutoff 1717 after accounting for bases above 1685. -/
theorem low_1_score_1717 :
    directScore lowRow1 1 1717 = 4154718509760943142546348999457602539699708725 := by
  exact direct_score_update (by decide)
    low_1_score_1685 gains.2.2.2.2.2.1 (by decide)

/-- Score at cutoff 1748 after accounting for bases above 1717. -/
theorem low_1_score_1748 :
    directScore lowRow1 1 1748 = 4178259123429628380120248234525157689445659385 := by
  exact direct_score_update (by decide)
    low_1_score_1717 gains.2.2.2.2.2.2.1 (by decide)

/-- Score at cutoff 1787 after accounting for bases above 1748. -/
theorem low_1_score_1787 :
    directScore lowRow1 1 1787 = 4200873034218541274591205728262348032312748365 := by
  exact direct_score_update (by decide)
    low_1_score_1748 gains.2.2.2.2.2.2.2.1 (by decide)

/-- Score at cutoff 1826 after accounting for bases above 1787. -/
theorem low_1_score_1826 :
    directScore lowRow1 1 1826 = 4218336642601060029073732168473432938905044725 := by
  exact direct_score_update (by decide)
    low_1_score_1787 gains.2.2.2.2.2.2.2.2.1 (by decide)

/-- Score at cutoff 1857 after accounting for bases above 1826. -/
theorem low_1_score_1857 :
    directScore lowRow1 1 1857 = 4226786637527554334784838354632320574214113525 := by
  exact direct_score_update (by decide)
    low_1_score_1826 gains.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Score at cutoff 1872 after accounting for bases above 1857. -/
theorem low_1_score_1872 :
    directScore lowRow1 1 1872 = 4239125427262510952282551079576846235367372705 := by
  exact direct_score_update (by decide)
    low_1_score_1857 gains.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Score at cutoff 1894 after accounting for bases above 1872. -/
theorem low_1_score_1894 :
    directScore lowRow1 1 1894 = 4255365350563487981837515688277664416864287005 := by
  exact direct_score_update (by decide)
    low_1_score_1872 gains.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Score at cutoff 1924 after accounting for bases above 1894. -/
theorem low_1_score_1924 :
    directScore lowRow1 1 1924 = 4267219131656846569628118088742655105829844425 := by
  exact direct_score_update (by decide)
    low_1_score_1894 gains.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Score at cutoff 1946 after accounting for bases above 1924. -/
theorem low_1_score_1946 :
    directScore lowRow1 1 1946 = 4274928390006576229302027427223033609757067765 := by
  exact direct_score_update (by decide)
    low_1_score_1924 gains.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Score at cutoff 1961 after accounting for bases above 1946. -/
theorem low_1_score_1961 :
    directScore lowRow1 1 1961 = 4282501099395928335458826343921032221552013965 := by
  exact direct_score_update (by decide)
    low_1_score_1946 gains.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Score at cutoff 1976 after accounting for bases above 1961. -/
theorem low_1_score_1976 :
    directScore lowRow1 1 1976 = 4286201717933051763345389199918648918676497545 := by
  exact direct_score_update (by decide)
    low_1_score_1961 gains.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Score at cutoff 1983 after accounting for bases above 1976. -/
theorem low_1_score_1983 :
    directScore lowRow1 1 1983 = 4289880242957063383051359483248642894252336545 := by
  exact direct_score_update (by decide)
    low_1_score_1976 gains.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (by decide)

end PseudoPrime.PrimeTestBounds.MillerRabin
