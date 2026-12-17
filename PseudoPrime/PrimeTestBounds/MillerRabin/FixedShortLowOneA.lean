/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLowOneUpdates
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLowRow00
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortPowers
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMask

/-! # Direct score updates for row 1 at multiplier 1 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem gains :
    directGain lowRow1 591 595 = 10413523038198358978410955528140692544850423 ∧
      directGain lowRow1 595 600 = 10301182991491517154863849996257527227476118 ∧
      directGain lowRow1 600 606 = 10264124360201510520023495408714369352424509 ∧
      directGain lowRow1 606 613 = 20202089575897875780601362598741227594662003 ∧
      directGain lowRow1 613 626 = 19917876298153544907489076213401425189796756 ∧
      directGain lowRow1 626 638 = 9734294240066673994676501902774237834167845 ∧
      directGain lowRow1 638 644 = 19099627817619029845417795342812076366718559 ∧
      directGain lowRow1 644 657 = 18837718914052945536214567664493105791444083 ∧
      directGain lowRow1 657 669 = 18516639829990350918093101049518515345652748 ∧
      directGain lowRow1 669 682 = 18053090354760529646381521003922113438851449 ∧
      directGain lowRow1 682 694 = 17695463800300851029933857347022937489338102 := by
  rw [direct_gain_small _ _ (by decide : 595 ≤ 1000)]
  rw [direct_gain_small _ _ (by decide : 600 ≤ 1000)]
  rw [direct_gain_small _ _ (by decide : 606 ≤ 1000)]
  rw [direct_gain_small _ _ (by decide : 613 ≤ 1000)]
  rw [direct_gain_small _ _ (by decide : 626 ≤ 1000)]
  rw [direct_gain_small _ _ (by decide : 638 ≤ 1000)]
  rw [direct_gain_small _ _ (by decide : 644 ≤ 1000)]
  rw [direct_gain_small _ _ (by decide : 657 ≤ 1000)]
  rw [direct_gain_small _ _ (by decide : 669 ≤ 1000)]
  rw [direct_gain_small _ _ (by decide : 682 ≤ 1000)]
  rw [direct_gain_small _ _ (by decide : 694 ≤ 1000)]
  decide +kernel

/-- Score at cutoff 595 after accounting for bases above 591. -/
theorem low_1_score_595 :
    directScore lowRow1 1 595 = 2499532860690866979985157782960893755699745677 := by
  exact direct_score_update (by decide) low_one_scores_591.2 gains.1 (by decide)

/-- Score at cutoff 600 after accounting for bases above 595. -/
theorem low_1_score_600 :
    directScore lowRow1 1 600 = 2520135226673850014294885482953408810154697913 := by
  exact direct_score_update (by decide) low_1_score_595 gains.2.1 (by decide)

/-- Score at cutoff 606 after accounting for bases above 600. -/
theorem low_1_score_606 :
    directScore lowRow1 1 606 = 2540663475394253035334932473770837548859546931 := by
  exact direct_score_update (by decide) low_1_score_600 gains.2.2.1 (by decide)

/-- Score at cutoff 613 after accounting for bases above 606. -/
theorem low_1_score_613 :
    directScore lowRow1 1 613 = 2581067654546048786896135198968320004048870937 := by
  exact direct_score_update (by decide) low_1_score_606 gains.2.2.2.1 (by decide)

/-- Score at cutoff 626 after accounting for bases above 613. -/
theorem low_1_score_626 :
    directScore lowRow1 1 626 = 2620903407142355876711113351395122854428464449 := by
  exact direct_score_update (by decide) low_1_score_613 gains.2.2.2.2.1 (by decide)

/-- Score at cutoff 638 after accounting for bases above 626. -/
theorem low_1_score_638 :
    directScore lowRow1 1 638 = 2640371995622489224700466355200671330096800139 := by
  exact direct_score_update (by decide) low_1_score_626 gains.2.2.2.2.2.1 (by decide)

/-- Score at cutoff 644 after accounting for bases above 638. -/
theorem low_1_score_644 :
    directScore lowRow1 1 644 = 2678571251257727284391301945886295482830237257 := by
  exact direct_score_update (by decide) low_1_score_638 gains.2.2.2.2.2.2.1 (by decide)

/-- Score at cutoff 657 after accounting for bases above 644. -/
theorem low_1_score_657 :
    directScore lowRow1 1 657 = 2716246689085833175463731081215281694413125423 := by
  exact direct_score_update (by decide) low_1_score_644 gains.2.2.2.2.2.2.2.1 (by decide)

/-- Score at cutoff 669 after accounting for bases above 657. -/
theorem low_1_score_669 :
    directScore lowRow1 1 669 = 2753279968745813877299917283314318725104430919 := by
  exact direct_score_update (by decide) low_1_score_657 gains.2.2.2.2.2.2.2.2.1 (by decide)

/-- Score at cutoff 682 after accounting for bases above 669. -/
theorem low_1_score_682 :
    directScore lowRow1 1 682 = 2789386149455334936592680325322162951982133817 := by
  exact direct_score_update (by decide) low_1_score_669 gains.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Score at cutoff 694 after accounting for bases above 682. -/
theorem low_1_score_694 :
    directScore lowRow1 1 694 = 2824777077055936638652548040016208826960810021 := by
  exact direct_score_update (by decide) low_1_score_682 gains.2.2.2.2.2.2.2.2.2.2 (by decide)

end PseudoPrime.PrimeTestBounds.MillerRabin
