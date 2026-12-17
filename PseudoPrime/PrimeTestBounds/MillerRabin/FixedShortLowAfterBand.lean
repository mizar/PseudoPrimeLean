/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortRowBudget
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLowOneTail
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLowOneD
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLow27Tail
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLow27B

/-! # Ordinary comparisons between log heights 73.194 and 80.72237 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem single (hrh : RiemannHypothesis) :
    RowBudget lowRow1 1 400204434385363060401223322870443471859223680
      89964491235505066808768000000000000000000000 := by
  intro m D h
  apply low_one_bound_1 hrh
  norm_num only at h ⊢
  exact h

private theorem triple (hrh : RiemannHypothesis) :
    RowBudget lowRow27 3 1192509517651003232650245582040656800915041408
      89650218470058844248128000000000000000000000 := by
  intro m D h
  apply low_27_bound_3 hrh
  norm_num only at h ⊢
  exact h

/-- Twenty-three consecutive cells after the first exceptional band.
The single and triple scores use rows one and 27, respectively. -/
theorem fixedShort_after_band (hrh : RiemannHypothesis) : LowInterval 73.194 80.72237 := by
  have h :=
    LowInterval.of_scores (single hrh) (triple hrh) (low_1_score_893) (low_27_score_893)
      (36597 / 500) (7382387 / 100000) 4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h :=
    h.join
      (LowInterval.of_scores (single hrh) (triple hrh) (low_1_score_912) (low_27_score_912)
        (7382387 / 100000) (7430209 / 100000) 4 (by decide +kernel) (by decide +kernel)
        (by decide +kernel))
  have h :=
    h.join
      (LowInterval.of_scores (single hrh) (triple hrh) (low_1_score_926) (low_27_score_926)
        (7430209 / 100000) (3726933 / 50000) 4 (by decide +kernel) (by decide +kernel)
        (by decide +kernel))
  have h :=
    h.join
      (LowInterval.of_scores (single hrh) (triple hrh) (low_1_score_933) (low_27_score_933)
        (3726933 / 50000) (3738637 / 50000) 4 (by decide +kernel) (by decide +kernel)
        (by decide +kernel))
  have h :=
    h.join
      (LowInterval.of_scores (single hrh) (triple hrh) (low_1_score_940) (low_27_score_940)
        (3738637 / 50000) (1500097 / 20000) 4 (by decide +kernel) (by decide +kernel)
        (by decide +kernel))
  have h :=
    h.join
      (LowInterval.of_scores (single hrh) (triple hrh) (low_1_score_947) (low_27_score_947)
        (1500097 / 20000) (7546567 / 100000) 4 (by decide +kernel) (by decide +kernel)
        (by decide +kernel))
  have h :=
    h.join
      (LowInterval.of_scores (single hrh) (triple hrh) (low_1_score_961) (low_27_score_961)
        (7546567 / 100000) (473087 / 6250) 4 (by decide +kernel) (by decide +kernel)
        (by decide +kernel))
  have h :=
    h.join
      (LowInterval.of_scores (single hrh) (triple hrh) (low_1_score_968) (low_27_score_968)
        (473087 / 6250) (474493 / 6250) 4 (by decide +kernel) (by decide +kernel)
        (by decide +kernel))
  have h :=
    h.join
      (LowInterval.of_scores (single hrh) (triple hrh) (low_1_score_975) (low_27_score_975)
        (474493 / 6250) (7614291 / 100000) 4 (by decide +kernel) (by decide +kernel)
        (by decide +kernel))
  have h :=
    h.join
      (LowInterval.of_scores (single hrh) (triple hrh) (low_1_score_982) (low_27_score_982)
        (7614291 / 100000) (7636557 / 100000) 4 (by decide +kernel) (by decide +kernel)
        (by decide +kernel))
  have h :=
    h.join
      (LowInterval.of_scores (single hrh) (triple hrh) (low_1_score_989) (low_27_score_989)
        (7636557 / 100000) (1531737 / 20000) 4 (by decide +kernel) (by decide +kernel)
        (by decide +kernel))
  have h :=
    h.join
      (LowInterval.of_scores (single hrh) (triple hrh) (low_1_score_996) (low_27_score_996)
        (1531737 / 20000) (3840317 / 50000) 4 (by decide +kernel) (by decide +kernel)
        (by decide +kernel))
  have h :=
    h.join
      (LowInterval.of_scores (single hrh) (triple hrh) (low_1_score_1000) (low_27_score_1000)
        (3840317 / 50000) (7702449 / 100000) 4 (by decide +kernel) (by decide +kernel)
        (by decide +kernel))
  have h :=
    h.join
      (LowInterval.of_scores (single hrh) (triple hrh) (low_1_score_1009) (low_27_score_1009)
        (7702449 / 100000) (7723999 / 100000) 4 (by decide +kernel) (by decide +kernel)
        (by decide +kernel))
  have h :=
    h.join
      (LowInterval.of_scores (single hrh) (triple hrh) (low_1_score_1016) (low_27_score_1016)
        (7723999 / 100000) (7745463 / 100000) 4 (by decide +kernel) (by decide +kernel)
        (by decide +kernel))
  have h :=
    h.join
      (LowInterval.of_scores (single hrh) (triple hrh) (low_1_score_1023) (low_27_score_1023)
        (7745463 / 100000) (7788089 / 100000) 4 (by decide +kernel) (by decide +kernel)
        (by decide +kernel))
  have h :=
    h.join
      (LowInterval.of_scores (single hrh) (triple hrh) (low_1_score_1036) (low_27_score_1036)
        (7788089 / 100000) (1566041 / 20000) 4 (by decide +kernel) (by decide +kernel)
        (by decide +kernel))
  have h :=
    h.join
      (LowInterval.of_scores (single hrh) (triple hrh) (low_1_score_1050) (low_27_score_1050)
        (1566041 / 20000) (7871821 / 100000) 4 (by decide +kernel) (by decide +kernel)
        (by decide +kernel))
  have h :=
    h.join
      (LowInterval.of_scores (single hrh) (triple hrh) (low_1_score_1063) (low_27_score_1063)
        (7871821 / 100000) (7933367 / 100000) 4 (by decide +kernel) (by decide +kernel)
        (by decide +kernel))
  have h :=
    h.join
      (LowInterval.of_scores (single hrh) (triple hrh) (low_1_score_1083) (low_27_score_1083)
        (7933367 / 100000) (7953667 / 100000) 4 (by decide +kernel) (by decide +kernel)
        (by decide +kernel))
  have h :=
    h.join
      (LowInterval.of_scores (single hrh) (triple hrh) (low_1_score_1089) (low_27_score_1089)
        (7953667 / 100000) (3986807 / 50000) 4 (by decide +kernel) (by decide +kernel)
        (by decide +kernel))
  have h :=
    h.join
      (LowInterval.of_scores (single hrh) (triple hrh) (low_1_score_1096) (low_27_score_1096)
        (3986807 / 50000) (1602663 / 20000) 4 (by decide +kernel) (by decide +kernel)
        (by decide +kernel))
  have h :=
    h.join
      (LowInterval.of_scores (single hrh) (triple hrh) (low_1_score_1109) (low_27_score_1109)
        (1602663 / 20000) (8072237 / 100000) 4 (by decide +kernel) (by decide +kernel)
        (by decide +kernel))
  norm_num only at h ⊢
  exact h

end PseudoPrime.PrimeTestBounds.MillerRabin
