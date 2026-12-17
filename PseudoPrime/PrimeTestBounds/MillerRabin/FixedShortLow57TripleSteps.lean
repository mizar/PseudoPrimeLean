/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLow57TripleInitial
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLowRow36
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMask

/-! # Updating the triple test for row 57 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem gains0 :
    directGain lowRow57 6737 6803 = 38159957914306856622454850129791976056569974 ∧
    directGain lowRow57 6803 6871 = 48563898111881487369045488566442268057748264 ∧
    directGain lowRow57 6871 6949 = 37354807442267176791497253284217633663316494 ∧
    directGain lowRow57 6949 7019 = 58064761348627446417112530950839633627875456 ∧
    directGain lowRow57 7019 7121 = 46869751653165545239141228635585414337575344 ∧
    directGain lowRow57 7121 7193 = 35956107719439317475092294275532151404373544 ∧
    directGain lowRow57 7193 7253 = 45743586745723040749191614386199574388084869 ∧
    directGain lowRow57 7253 7351 = 45106492035920317354929125185154987145102388 ∧
    directGain lowRow57 7351 7417 = 19810734955229959202484312128242807370268655 ∧
    directGain lowRow57 7417 7459 = 19652272805498617988710753721372866235663815 ∧
    directGain lowRow57 7459 7499 = 24428646008547759747863236195964355959745825 ∧
    directGain lowRow57 7499 7547 = 33981875665551992373007959779671219455699015 ∧
    directGain lowRow57 7547 7607 = 48175558100017219896127132777940267673397470 ∧
    directGain lowRow57 7607 7691 = 42823200921791409963166535761543070901821585 ∧
    directGain lowRow57 7691 7759 = 42378020356516939074896228283685410453561130 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 6737) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 6803) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 6871) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 6949) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 7019) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 7121) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 7193) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 7253) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 7351) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 7417) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 7459) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 7499) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 7547) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 7607) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 7691) _]
  decide +kernel

/-- Update the triple score by adding bases above 6737 through 6803. -/
theorem low_57_triple_6803 :
    directScore lowRow57 3 6803 = 33596198319348145215460337171036074346477550177 := by
  exact direct_score_update (by decide)
    low_57_triple_6737 gains0.1 (by decide)

/-- Update the triple score by adding bases above 6803 through 6871. -/
theorem low_57_triple_6871 :
    directScore lowRow57 3 6871 = 33790453911795671164936519125301843418708543233 := by
  exact direct_score_update (by decide)
    low_57_triple_6803 gains0.2.1 (by decide)

/-- Update the triple score by adding bases above 6871 through 6949. -/
theorem low_57_triple_6949 :
    directScore lowRow57 3 6949 = 33939873141564739872102508138438713953361809209 := by
  exact direct_score_update (by decide)
    low_57_triple_6871 gains0.2.2.1 (by decide)

/-- Update the triple score by adding bases above 6949 through 7019. -/
theorem low_57_triple_7019 :
    directScore lowRow57 3 7019 = 34172132186959249657770958262242072487873311033 := by
  exact direct_score_update (by decide)
    low_57_triple_6949 gains0.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 7019 through 7121. -/
theorem low_57_triple_7121 :
    directScore lowRow57 3 7121 = 34359611193571911838727523176784414145223612409 := by
  exact direct_score_update (by decide)
    low_57_triple_7019 gains0.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 7121 through 7193. -/
theorem low_57_triple_7193 :
    directScore lowRow57 3 7193 = 34503435624449669108627892353886542750841106585 := by
  exact direct_score_update (by decide)
    low_57_triple_7121 gains0.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 7193 through 7253. -/
theorem low_57_triple_7253 :
    directScore lowRow57 3 7253 = 34686409971432561271624658811431341048393446061 := by
  exact direct_score_update (by decide)
    low_57_triple_7193 gains0.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 7253 through 7351. -/
theorem low_57_triple_7351 :
    directScore lowRow57 3 7351 = 34866835939576242541044375312171960996973855613 := by
  exact direct_score_update (by decide)
    low_57_triple_7253 gains0.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 7351 through 7417. -/
theorem low_57_triple_7417 :
    directScore lowRow57 3 7417 = 34946078879397162377854312560684932226454930233 := by
  exact direct_score_update (by decide)
    low_57_triple_7351 gains0.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 7417 through 7459. -/
theorem low_57_triple_7459 :
    directScore lowRow57 3 7459 = 35024687970619156849809155575570423691397585493 := by
  exact direct_score_update (by decide)
    low_57_triple_7417 gains0.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 7459 through 7499. -/
theorem low_57_triple_7499 :
    directScore lowRow57 3 7499 = 35122402554653347888800608520354281115236568793 := by
  exact direct_score_update (by decide)
    low_57_triple_7459 gains0.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 7499 through 7547. -/
theorem low_57_triple_7547 :
    directScore lowRow57 3 7547 = 35258330057315555858292640359472965993059364853 := by
  exact direct_score_update (by decide)
    low_57_triple_7499 gains0.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 7547 through 7607. -/
theorem low_57_triple_7607 :
    directScore lowRow57 3 7607 = 35451032289715624737877148890584727063752954733 := by
  exact direct_score_update (by decide)
    low_57_triple_7547 gains0.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 7607 through 7691. -/
theorem low_57_triple_7691 :
    directScore lowRow57 3 7691 = 35622325093402790377729815033630899347360241073 := by
  exact direct_score_update (by decide)
    low_57_triple_7607 gains0.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 7691 through 7759. -/
theorem low_57_triple_7759 :
    directScore lowRow57 3 7759 = 35791837174828858134029399946765640989174485593 := by
  exact direct_score_update (by decide)
    low_57_triple_7691 gains0.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (by decide)

end PseudoPrime.PrimeTestBounds.MillerRabin
