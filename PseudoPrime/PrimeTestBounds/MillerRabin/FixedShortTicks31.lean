/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBoundary
import all PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.WeightedTheta

/-! # Corrected psi boundaries 481 through 496 -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Starting with a lower tick at 3691932, the weighted sieve and higher powers
give a lower tick at 3853436 and the corrected bounds at cutoffs 481 through 496.
Each signed root comparison covers the entire interval up to the next integer. -/
theorem fixedShort_ticks_31 (h : PsiTick 3691932 3691723078652116544) :
    PsiTick 3853436 3853543253070571792 ∧
      CorrectedBoundary 3703358 3 ∧
      CorrectedBoundary 3714799 53 ∧
      CorrectedBoundary 3725929 (-13) ∧
      CorrectedBoundary 3736942 (-233) ∧
      CorrectedBoundary 3748101 (-4) ∧
      CorrectedBoundary 3758529 (-177) ∧
      CorrectedBoundary 3768974 56 ∧
      CorrectedBoundary 3778647 101 ∧
      CorrectedBoundary 3787904 79 ∧
      CorrectedBoundary 3796864 222 ∧
      CorrectedBoundary 3805209 85 ∧
      CorrectedBoundary 3813862 135 ∧
      CorrectedBoundary 3822798 (-131) ∧
      CorrectedBoundary 3832656 (-98) ∧
      CorrectedBoundary 3842845 (-105) ∧ CorrectedBoundary 3853436 (-54) := by
  have h :=
    h.step 3696028 3695866570121072462 4143491468955918 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 3700124 3700116222610638421 4249652489565959 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 3703358 3703352826120808237 3236603510169816 0 (.zero (by decide)) (by decide +kernel)
  have h481 : CorrectedBoundary 3703358 3 :=
    h.boundary 1924411078745910 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 3707454 3707270274544281235 3917448423472998 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 3711550 3711278766994622183 4008492450340948 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 3714799 3714697556209453334 3418789214831151 0 (.zero (by decide)) (by decide +kernel)
  have h482 : CorrectedBoundary 3714799 53 :=
    h.boundary 1927381384158309 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 3718896 3718812479915854737 4114923706401403 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 3722992 3722942826343990111 4130346428135374 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 3725929 3725953781541691229 3010955197701118 0 (.zero (by decide)) (by decide +kernel)
  have h483 : CorrectedBoundary 3725929 (-13) :=
    h.boundary 1930266820934350 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 3725929)
  have d := d.addTrial 1931 2 (by decide +kernel)
  have h :=
    h.step 3730026 3730440233145406872 4478885810495640 7565793220003 (d.extend (by decide))
      (by decide +kernel)
  have h :=
    h.step 3734122 3734510863545493698 4070630400086826 0 (.zero (by decide)) (by decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 3734122)
  have d := d.addTrial 1933 2 (by decide +kernel)
  have h :=
    h.step 3736942 3737393777448044922 2875347074174971 7566828376253 (d.extend (by decide))
      (by decide +kernel)
  have h484 : CorrectedBoundary 3736942 (-233) :=
    h.boundary 1933117430473380 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 3741038 3741268159177462590 3874381729417668 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 3745134 3745233633986044170 3965474808581580 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 3748101 3748109540170211212 2875906184167042 0 (.zero (by decide)) (by decide +kernel)
  have h485 : CorrectedBoundary 3748101 (-4) :=
    h.boundary 1936001549586157 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 3752198 3752514491669147567 4404951498936355 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 3756294 3756692688064989142 4178196395841575 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 3758529 3758872737469892586 2180049404903444 0 (.zero (by decide)) (by decide +kernel)
  have h486 : CorrectedBoundary 3758529 (-177) :=
    h.boundary 1938692858603446 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 3762626 3762551772470603618 3679035000711032 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 3766722 3766579325186191296 4027552715587678 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 3768974 3768865768530720351 2286443344529055 0 (.zero (by decide)) (by decide +kernel)
  have h487 : CorrectedBoundary 3768974 56 :=
    h.boundary 1941384557474381 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 3773070 3772651479055434411 3785710524714060 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 3777166 3776861489136648401 4210010081213990 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 3778647 3778451678891542363 1590189754893962 0 (.zero (by decide)) (by decide +kernel)
  have h488 : CorrectedBoundary 3778647 101 :=
    h.boundary 1943874224326255 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 3782744 3782616670638916442 4164991747374079 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 3786840 3786781965229392362 4165294590475920 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 3787904 3787751384983200828 969419753808466 0 (.zero (by decide)) (by decide +kernel)
  have h489 : CorrectedBoundary 3787904 79 :=
    h.boundary 1946253837504244 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 3792000 3791689829918376387 3938444935175559 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 3796096 3795598253626806801 3908423708430414 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 3796864 3796431480656413797 833227029606996 0 (.zero (by decide)) (by decide +kernel)
  have h490 : CorrectedBoundary 3796864 222 :=
    h.boundary 1948554335911626 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 3796864)
  have d := d.addTrial 1949 2 (by decide +kernel)
  have h :=
    h.step 3800960 3800620512502799902 4181456775822352 7575070563753 (d.extend (by decide))
      (by decide +kernel)
  have h :=
    h.step 3805056 3804893181548272966 4272669045473064 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 3805209 3805044700089708875 151518541435909 0 (.zero (by decide)) (by decide +kernel)
  have h491 : CorrectedBoundary 3805209 85 :=
    h.boundary 1950694491713143 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 3805209)
  have d := d.addTrial 1951 2 (by decide +kernel)
  have h :=
    h.step 3809306 3808840376299280172 3788100113616919 7576095954378 (d.extend (by decide))
      (by decide +kernel)
  have h :=
    h.step 3813402 3813159113340893047 4318737041612875 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 3813862 3813598581659885151 439468318992104 0 (.zero (by decide)) (by decide +kernel)
  have h492 : CorrectedBoundary 3813862 135 :=
    h.boundary 1952911160293780 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 3817958 3817963128566130167 4364546906245016 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 3822054 3822267366211445549 4304237645315382 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 3822798 3823055498802311596 788132590866047 0 (.zero (by decide)) (by decide +kernel)
  have h493 : CorrectedBoundary 3822798 (-131) :=
    h.boundary 1955197943943273 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 3826894 3826966007694731485 3910508892419889 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 3830990 3831301227671959348 4335219977227863 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 3832656 3832847431037773094 1546203365813746 0 (.zero (by decide)) (by decide +kernel)
  have h494 : CorrectedBoundary 3832656 (-98) :=
    h.boundary 1957717293175907 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 3836752 3836728289304375053 3880858266601959 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 3840848 3840897471180901837 4169181876526784 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 3842845 3843050397818756472 2152926637854635 0 (.zero (by decide)) (by decide +kernel)
  have h495 : CorrectedBoundary 3842845 (-105) :=
    h.boundary 1960317831373270 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 3846942 3847189694912926027 4139297094169555 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 3851038 3851192808630254842 4003113717328815 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 3853436 3853543253070571792 2350444440316950 0 (.zero (by decide)) (by decide +kernel)
  have h496 : CorrectedBoundary 3853436 (-54) :=
    h.boundary 1963017320351505 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  exact
    ⟨h, h481, h482, h483, h484, h485, h486, h487, h488, h489, h490, h491, h492, h493, h494, h495,
      h496⟩

end PseudoPrime.PrimeTestBounds.MillerRabin
