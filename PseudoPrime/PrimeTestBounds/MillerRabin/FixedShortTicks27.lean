/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBoundary
import all PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.WeightedTheta

/-! # Corrected psi boundaries 417 through 432 -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Starting with a lower tick at 3060919, the weighted sieve and higher powers
give a lower tick at 3184825 and the corrected bounds at cutoffs 417 through 432.
Each signed root comparison covers the entire interval up to the next integer. -/
theorem fixedShort_ticks_27 (h : PsiTick 3060919 3060344452773379773) :
    PsiTick 3184825 3184763043616905872 ∧
      CorrectedBoundary 3068914 442 ∧
      CorrectedBoundary 3076499 171 ∧
      CorrectedBoundary 3084322 227 ∧
      CorrectedBoundary 3091801 10 ∧
      CorrectedBoundary 3099395 117 ∧
      CorrectedBoundary 3106533 147 ∧
      CorrectedBoundary 3113347 179 ∧
      CorrectedBoundary 3119915 28 ∧
      CorrectedBoundary 3127059 136 ∧
      CorrectedBoundary 3134314 35 ∧
      CorrectedBoundary 3142057 183 ∧
      CorrectedBoundary 3149833 189 ∧
      CorrectedBoundary 3157888 (-32) ∧
      CorrectedBoundary 3166634 5 ∧
      CorrectedBoundary 3175600 13 ∧ CorrectedBoundary 3184825 35 := by
  have h :=
    h.step 3065016 3064212577754186281 3868124980806508 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 3068914 3068140798789054451 3928221034868170 0 (.zero (by decide)) (by decide +kernel)
  have h417 : CorrectedBoundary 3068914 442 :=
    h.boundary 1751831612912610 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 3068914)
  have d := d.addTrial 1753 2 (by decide +kernel)
  have h :=
    h.step 3073010 3072450262977085917 4301995105145138 7469082886328 (d.extend (by decide))
      (by decide +kernel)
  have h :=
    h.step 3076499 3076199885472347588 3749622495261671 0 (.zero (by decide)) (by decide +kernel)
  have h418 : CorrectedBoundary 3076499 171 :=
    h.boundary 1753995153927170 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 3080596 3080278494641198866 4078609168851278 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 3084322 3083924148937196474 3645654295997608 0 (.zero (by decide)) (by decide +kernel)
  have h419 : CorrectedBoundary 3084322 227 :=
    h.boundary 1756223789840007 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 3088418 3088227590130644291 4303441193447817 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 3091801 3091784192169848624 3556602039204333 0 (.zero (by decide)) (by decide +kernel)
  have h420 : CorrectedBoundary 3091801 10 :=
    h.boundary 1758351785053264 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 3091801)
  have d := d.addTrial 1759 2 (by decide +kernel)
  have h :=
    h.step 3095898 3095796901751226859 4005237082532544 7472498845691 (d.extend (by decide))
      (by decide +kernel)
  have h :=
    h.step 3099395 3099189673175734526 3392771424507667 0 (.zero (by decide)) (by decide +kernel)
  have h421 : CorrectedBoundary 3099395 117 :=
    h.boundary 1760509869327633 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 3103492 3103210529549864805 4020856374130279 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 3106533 3106274978484615740 3064448934750935 0 (.zero (by decide)) (by decide +kernel)
  have h422 : CorrectedBoundary 3106533 147 :=
    h.boundary 1762535957080025 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 3110630 3110430988839716267 4156010355100527 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 3113347 3113032420396623351 2601431556907084 0 (.zero (by decide)) (by decide +kernel)
  have h423 : CorrectedBoundary 3113347 179 :=
    h.boundary 1764467908464191 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 3117444 3117203987663734320 4171567267110969 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 3119915 3119865602843712388 2661615179978068 0 (.zero (by decide)) (by decide +kernel)
  have h424 : CorrectedBoundary 3119915 28 :=
    h.boundary 1766328112214715 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 3124012 3123992900229048825 4127297385336437 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 3127059 3126819416686718556 2826516457669731 0 (.zero (by decide)) (by decide +kernel)
  have h425 : CorrectedBoundary 3127059 136 :=
    h.boundary 1768349230214439 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 3131156 3131111860773983000 4292444087264444 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 3134314 3134252918034989429 3141057261006429 0 (.zero (by decide)) (by decide +kernel)
  have h426 : CorrectedBoundary 3134314 35 :=
    h.boundary 1770399389968263 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 3138410 3138127184503438658 3874266468449229 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 3142057 3141732491721420501 3605307217981843 0 (.zero (by decide)) (by decide +kernel)
  have h427 : CorrectedBoundary 3142057 183 :=
    h.boundary 1772584835769504 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 3146154 3145846775044009532 4114283322589031 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 3149833 3149497570236607868 3650795192598336 0 (.zero (by decide)) (by decide +kernel)
  have h428 : CorrectedBoundary 3149833 189 :=
    h.boundary 1774776887386130 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 3153930 3153851953498539566 4354383261931698 0 (.zero (by decide)) (by decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 3153930)
  have d := d.addTrial 1777 2 (by decide +kernel)
  have h :=
    h.step 3157888 3157944823934923178 4085387754853700 7482681529912 (d.extend (by decide))
      (by decide +kernel)
  have h429 : CorrectedBoundary 3157888 (-32) :=
    h.boundary 1777045019125853 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 3161984 3161671373892532214 3726549957609036 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 3166080 3165937076382537133 4265702490004919 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 3166634 3166625608261517128 688531878979995 0 (.zero (by decide)) (by decide +kernel)
  have h430 : CorrectedBoundary 3166634 5 :=
    h.boundary 1779503863440593 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 3170730 3170547440124883017 3921831863365889 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 3174826 3174858826667908605 4311386543025588 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 3175600 3175577428533397409 718601865488804 0 (.zero (by decide)) (by decide +kernel)
  have h431 : CorrectedBoundary 3175600 13 :=
    h.boundary 1782021324227069 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 3175600)
  have d := d.addTrial 1783 2 (by decide +kernel)
  have h :=
    h.step 3179696 3179507484173929625 3922569588651064 7486051881152 (d.extend (by decide))
      (by decide +kernel)
  have h :=
    h.step 3183792 3183774778079643096 4267293905713471 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 3184825 3184763043616905872 988265537262776 0 (.zero (by decide)) (by decide +kernel)
  have h432 : CorrectedBoundary 3184825 35 :=
    h.boundary 1784607800050195 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  exact
    ⟨h, h417, h418, h419, h420, h421, h422, h423, h424, h425, h426, h427, h428, h429, h430, h431,
      h432⟩

end PseudoPrime.PrimeTestBounds.MillerRabin
