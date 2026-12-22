/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideNodes
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.TriangleCenters
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.TriangleCenters

/-! # Additional rational centers for the 6.598 bound -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Proposed centers of the 180 new boxes in billionths.
The signs at the two endpoints must be checked separately. -/
private def extraTable : Array ℕ :=
  #[544323890101, 545636833249, 547010912058, 547931613364, 549497567563, 550970010039,
    552049572201, 553764972119, 555792020562, 556899476407, 557564659172, 559316237029,
    560240807497, 562559207616, 564160879111, 564506055938, 566698787683, 567731757901,
    568923955180, 570051114782, 572419984132, 573614610527, 575093886014, 575807247141,
    577039003472, 579098834672, 580136959362, 581946576266, 583236088219, 584561705903,
    585984563205, 586742771891, 588139663266, 590660397517, 591725858065, 592571358300,
    593974714682, 595728153697, 596362768328, 598493077346, 599545640364, 601602136736,
    602579167886, 603625618904, 604616218494, 606383460422, 608413217311, 609389575155,
    610839162938, 611774209621, 613599778676, 614646237872, 615538563369, 618112831366,
    619184482598, 620272893672, 621709294528, 622375002740, 624269900018, 626019283428,
    627268396851, 628325862359, 630473887438, 630805780927, 632225141167, 633546858252,
    635523800311, 637397193160, 637925513981, 638927938267, 640694794669, 641945499666,
    643278883781, 644990578230, 646348191595, 647761753004, 648786400889, 650197519345,
    650668683891, 653649571605, 654301920586, 655709463022, 656964084599, 658175614419,
    659663845973, 660716732595, 662296586431, 664244604652, 665342763096, 666515147704,
    667148494895, 668975848820, 670323585206, 672458183584, 673043578286, 674355897810,
    676139674364, 677230180669, 677800444746, 679742197883, 681894991533, 682602735020,
    684013549814, 684972629862, 686163223588, 687961543185, 689368941362, 690474735032,
    692451684415, 693176970061, 694533908700, 695726335921, 696626069900, 699132095476,
    700296739132, 701301742955, 702227343146, 704033839296, 705125813955, 706184654800,
    708269070885, 709229588570, 711130274180, 711900289914, 712749383470, 714082771821,
    716112396454, 717482569703, 718742786545, 719697100988, 721351162219, 722277504976,
    723845821045, 724562613890, 727056403230, 728405481589, 728758749796, 730416482123,
    731417354919, 732818052714, 734789643252, 735765459209, 737052928912, 738580421171,
    739909523674, 740573807447, 741757335573, 743895013143, 745344989551, 746499305899,
    747674563624, 748242754465, 750655950362, 750966381067, 752887621567, 754322370472,
    755839308976, 756768248440, 758101729246, 758900238225, 760282366984, 762700033250,
    763593066173, 764307522724, 766087540100, 767218472156, 768281461807, 769693407253,
    771070839314, 772961617566, 774117744628, 775047847097, 775999711963, 777299748530,
    779157076949, 780348925004, 782137664391, 782597943946, 784288822612, 785739089701]

/-- Append the new boxes to the existing 300, retaining the exact
rational centers so that the original root proofs apply unchanged. -/
def wideCenter (i : Fin 480) : ℚ :=
  if h : i.val < 300 then triangleCenter ⟨i.val, h⟩
  else (extraTable[i.val - 300]?.getD 0 : ℕ) / (1000000000 : ℚ)

/-- Every chosen center exceeds 14, so the lower endpoints are positive. -/
private theorem wide_centers_pos : ∀ i : Fin 480, 14 < wideCenter i := by decide +kernel

/-- The upper endpoints supply the curvature bound for interpolation. -/
private theorem wide_centers_sum : (∑ i : Fin 480, 2 * (wideCenter i + 1 / 1000000)) ≤ 426000 := by
  decide +kernel

/-- Upper endpoints give a lower bound for the selected reciprocal mass. -/
private theorem wide_centers_recip :
    (3677 / 1000 : ℚ) ≤ (∑ i : Fin 480, 2 / (wideCenter i + 1 / 1000000)) := by decide +kernel

/-- Lower endpoints control the total phase perturbation. -/
private theorem wide_centers_upper :
    (∑ i : Fin 480, 2 / (wideCenter i - 1 / 1000000)) ≤ 368 / 100 := by decide +kernel

/-- The inverse squares bound the cost of replacing complex denominators. -/
private theorem wide_centers_sq :
    (∑ i : Fin 480, 1 / (wideCenter i - 1 / 1000000) ^ 2) ≤ 24 / 1000 := by decide +kernel

/-- Adjacent boxes are disjoint by exact comparison of their endpoints. -/
private theorem wide_centers_gap :
    ∀ i : Fin 479, wideCenter i.castSucc + 1 / 1000000 < wideCenter i.succ - 1 / 1000000 := by
  decide +kernel

/-- Consecutive gaps imply separation of every pair of boxes.
The argument uses strict monotonicity of the rational centers. -/
private theorem wide_centers_sep (i j : Fin 480) (hij : i < j) :
    wideCenter i + 1 / 1000000 < wideCenter j - 1 / 1000000 := by
  have hm : StrictMono wideCenter := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro k
    linarith only [wide_centers_gap k]
  have hi : i.val < 479 :=
    Nat.lt_of_succ_lt_succ (lt_of_le_of_lt (show i.val + 1 ≤ j.val from hij) j.isLt)
  let k : Fin 479 := ⟨i.val, hi⟩
  have hk : k.succ ≤ j := hij
  exact (wide_centers_gap k).trans_le (by linarith only [hm.monotone hk])

/-- The analytic part still needed at each proposed box is a critical
zero within one millionth of its center. -/
@[expose]
def WideRoots : Prop :=
  ∀ i : Fin 480,
    ∃ y ∈ Set.Icc ((wideCenter i : ℝ) - 1 / 1000000) ((wideCenter i : ℝ) + 1 / 1000000),
      riemannZeta (((1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I) = 0

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
