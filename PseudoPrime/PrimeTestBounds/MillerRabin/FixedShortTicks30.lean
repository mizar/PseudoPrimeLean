/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBoundary
import all PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.WeightedTheta

/-! # Corrected psi boundaries 465 through 480 -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Starting with a lower tick at 3514225, the weighted sieve and higher powers
give a lower tick at 3691932 and the corrected bounds at cutoffs 465 through 480.
Each signed root comparison covers the entire interval up to the next integer. -/
theorem fixedShort_ticks_30 (h : PsiTick 3514225 3514073304123554501) :
    PsiTick 3691932 3691723078652116544 ∧
      CorrectedBoundary 3524549 237 ∧
      CorrectedBoundary 3534849 330 ∧
      CorrectedBoundary 3545220 464 ∧
      CorrectedBoundary 3555560 500 ∧
      CorrectedBoundary 3566030 419 ∧
      CorrectedBoundary 3576831 445 ∧
      CorrectedBoundary 3587736 417 ∧
      CorrectedBoundary 3598820 459 ∧
      CorrectedBoundary 3609923 223 ∧
      CorrectedBoundary 3621546 137 ∧
      CorrectedBoundary 3633372 (-85) ∧
      CorrectedBoundary 3645628 119 ∧
      CorrectedBoundary 3657468 281 ∧
      CorrectedBoundary 3668938 370 ∧
      CorrectedBoundary 3680148 4 ∧ CorrectedBoundary 3691932 109 := by
  have h :=
    h.step 3518322 3517977183919742027 3903879796187526 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 3522418 3522077329916525991 4100145996783964 0 (.zero (by decide)) (by decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 3522418)
  have d := d.addTrial 1877 2 (by decide +kernel)
  have h :=
    h.step 3524549 3524104913014373365 2020045668289577 7537429557797 (d.extend (by decide))
      (by decide +kernel)
  have h465 : CorrectedBoundary 3524549 237 :=
    h.boundary 1877378225078793 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 3528646 3528024636733428704 3919723719055339 0 (.zero (by decide)) (by decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 3528646)
  have d := d.addTrial 1879 2 (by decide +kernel)
  have h :=
    h.step 3532742 3532163281719140867 4131106491341271 7538494370892 (d.extend (by decide))
      (by decide +kernel)
  have h :=
    h.step 3534849 3534228952355311891 2065670636171024 0 (.zero (by decide)) (by decide +kernel)
  have h466 : CorrectedBoundary 3534849 330 :=
    h.boundary 1880119411101326 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 3538946 3538179578055414690 3950625700102799 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 3543042 3542190836392216955 4011258336802265 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 3545220 3544347392982021846 2156556589804891 0 (.zero (by decide)) (by decide +kernel)
  have h467 : CorrectedBoundary 3545220 464 :=
    h.boundary 1882875460565568 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 3549316 3548464688971975333 4117295989953487 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 3553412 3552461643438680862 3996954466705529 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 3555560 3554618616832244567 2156973393563705 0 (.zero (by decide)) (by decide +kernel)
  have h468 : CorrectedBoundary 3555560 500 :=
    h.boundary 1885619261675060 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 3559656 3558842305231247018 4223688399002451 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 3563752 3562824943894808599 3982638663561581 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 3566030 3565238806393540535 2413862498731936 0 (.zero (by decide)) (by decide +kernel)
  have h469 : CorrectedBoundary 3566030 419 :=
    h.boundary 1888393497129239 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 3566030)
  have d := d.addTrial 1889 2 (by decide +kernel)
  have h :=
    h.step 3570126 3569425599232739086 4179249036331110 7543802867441 (d.extend (by decide))
      (by decide +kernel)
  have h :=
    h.step 3574222 3573378830902380878 3953231669641792 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 3576831 3575989336551769714 2610505649388836 0 (.zero (by decide)) (by decide +kernel)
  have h470 : CorrectedBoundary 3576831 445 :=
    h.boundary 1891251173165531 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 3580928 3579927973605590392 3938637053820678 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 3585024 3584048007572069363 4120033966478971 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 3587736 3586945799634165065 2897792062095702 0 (.zero (by decide)) (by decide +kernel)
  have h471 : CorrectedBoundary 3587736 417 :=
    h.boundary 1894131991176961 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 3591832 3590885228128364599 3939428494199534 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 3595928 3594915528918495497 4030300790130898 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 3598820 3597949765247365641 3034236328870144 0 (.zero (by decide)) (by decide +kernel)
  have h472 : CorrectedBoundary 3598820 459 :=
    h.boundary 1897055613312377 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 3602916 3602131544086871627 4181778839505986 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 3607012 3606328741217217385 4197197130345758 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 3609923 3609499488315486535 3170747098269150 0 (.zero (by decide)) (by decide +kernel)
  have h473 : CorrectedBoundary 3609923 223 :=
    h.boundary 1899979736734052 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 3609923)
  have d := d.addTrial 1901 2 (by decide +kernel)
  have h :=
    h.step 3614020 3613750074647685849 4243036196965096 7550135234218 (d.extend (by decide))
      (by decide +kernel)
  have h :=
    h.step 3618116 3617933024441066280 4182949793380431 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 3621546 3621285656359199134 3352631918132854 0 (.zero (by decide)) (by decide +kernel)
  have h474 : CorrectedBoundary 3621546 137 :=
    h.boundary 1903035995455682 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 3625642 3625589997462744747 4304341103545613 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 3629738 3629788937693305796 4198940230561049 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 3633372 3633535023123981950 3746085430676154 0 (.zero (by decide)) (by decide +kernel)
  have h475 : CorrectedBoundary 3633372 (-85) :=
    h.boundary 1906140865728449 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 3633372)
  have d := d.addTrial 1907 2 (by decide +kernel)
  have h :=
    h.step 3637468 3637334239769588594 3791663359338241 7553286268403 (d.extend (by decide))
      (by decide +kernel)
  have h :=
    h.step 3641564 3641488765099243148 4154525329654554 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 3645628 3645401860193686827 3913095094443679 0 (.zero (by decide)) (by decide +kernel)
  have h476 : CorrectedBoundary 3645628 119 :=
    h.boundary 1909352769919691 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 3649724 3649315242030549443 3913381836862616 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 3653820 3653077811647716454 3762569617167011 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 3657468 3656931320451520388 3853508803803934 0 (.zero (by decide)) (by decide +kernel)
  have h477 : CorrectedBoundary 3657468 281 :=
    h.boundary 1912450783680458 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 3657468)
  have d := d.addTrial 1913 2 (by decide +kernel)
  have h :=
    h.step 3661564 3660837985851783259 3899108973059751 7556427203120 (d.extend (by decide))
      (by decide +kernel)
  have h :=
    h.step 3665660 3665100123409224907 4262137557441648 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 3668938 3668228920413160095 3128797003935188 0 (.zero (by decide)) (by decide +kernel)
  have h478 : CorrectedBoundary 3668938 370 :=
    h.boundary 1915447206268029 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 3673034 3672582319213104866 4353398799944771 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 3677130 3676815108768724214 4232789555619348 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 3680148 3680141079320026839 3325970551302625 0 (.zero (by decide)) (by decide +kernel)
  have h479 : CorrectedBoundary 3680148 4 :=
    h.boundary 1918371184103848 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 3684244 3683951075544671184 3809996224644345 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 3688340 3688003269928209759 4052194383538575 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 3691932 3691723078652116544 3719808723906785 0 (.zero (by decide)) (by decide +kernel)
  have h480 : CorrectedBoundary 3691932 109 :=
    h.boundary 1921440084936295 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  exact
    ⟨h, h465, h466, h467, h468, h469, h470, h471, h472, h473, h474, h475, h476, h477, h478, h479,
      h480⟩

end PseudoPrime.PrimeTestBounds.MillerRabin
