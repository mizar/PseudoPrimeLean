/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLow19TripleInitial
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLowRow00
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMask

/-! # Updating the triple test for row 19 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem gains0 :
    directGain lowRow19 4241 4289 = 47269735762407671241976015614858032507552728 ∧
    directGain lowRow19 4289 4363 = 40640837055038658948136222785583018717964248 ∧
    directGain lowRow19 4363 4423 = 34299767056986847515491112869751883502896960 ∧
    directGain lowRow19 4423 4481 = 33853678240302840482147173502432313244490412 ∧
    directGain lowRow19 4481 4523 = 39012045447604419131465479223581652992712374 ∧
    directGain lowRow19 4523 4591 = 32974290449489443870087712406125079337586787 ∧
    directGain lowRow19 4591 4643 = 32530546699103644037733189170481656273281814 ∧
    directGain lowRow19 4643 4691 = 37569979734940951468629138574115259744396690 ∧
    directGain lowRow19 4691 4751 = 31747961762850374896557830416057125147477938 ∧
    directGain lowRow19 4751 4801 = 36518623653072739191625941718599816589134350 ∧
    directGain lowRow19 4801 4861 = 20659558292126660457704562971417056677709919 ∧
    directGain lowRow19 4861 4889 = 15321772002989074776190327425644394115934588 ∧
    directGain lowRow19 4889 4919 = 15211641147926967627582155713422097308604782 ∧
    directGain lowRow19 4919 4943 = 20162783672926010892319850540519627026625075 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 4241) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 4289) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 4363) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 4423) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 4481) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 4523) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 4591) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 4643) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 4691) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 4751) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 4801) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 4861) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 4889) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 4919) _]
  decide +kernel

/-- Update the triple score by adding bases above 4241 through 4289. -/
theorem low_19_triple_4289 :
    directScore lowRow19 3 4289 = 24359189876536493218629319825174951500323911918 := by
  exact direct_score_update (by decide)
    low_19_triple_4241 gains0.1 (by decide)

/-- Update the triple score by adding bases above 4289 through 4363. -/
theorem low_19_triple_4363 :
    directScore lowRow19 3 4363 = 24521753224756647854421864716317283575195768910 := by
  exact direct_score_update (by decide)
    low_19_triple_4289 gains0.2.1 (by decide)

/-- Update the triple score by adding bases above 4363 through 4423. -/
theorem low_19_triple_4423 :
    directScore lowRow19 3 4423 = 24658952292984595244483829167796291109207356750 := by
  exact direct_score_update (by decide)
    low_19_triple_4363 gains0.2.2.1 (by decide)

/-- Update the triple score by adding bases above 4423 through 4481. -/
theorem low_19_triple_4481 :
    directScore lowRow19 3 4481 = 24794367005945806606412417861806020362185318398 := by
  exact direct_score_update (by decide)
    low_19_triple_4423 gains0.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 4481 through 4523. -/
theorem low_19_triple_4523 :
    directScore lowRow19 3 4523 = 24950415187736224282938279778700346974156167894 := by
  exact direct_score_update (by decide)
    low_19_triple_4481 gains0.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 4523 through 4591. -/
theorem low_19_triple_4591 :
    directScore lowRow19 3 4591 = 25082312349534182058418630628324847291506515042 := by
  exact direct_score_update (by decide)
    low_19_triple_4523 gains0.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 4591 through 4643. -/
theorem low_19_triple_4643 :
    directScore lowRow19 3 4643 = 25212434536330596634569563385006773916599642298 := by
  exact direct_score_update (by decide)
    low_19_triple_4591 gains0.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 4643 through 4691. -/
theorem low_19_triple_4691 :
    directScore lowRow19 3 4691 = 25362714455270360440444079939303234955577229058 := by
  exact direct_score_update (by decide)
    low_19_triple_4643 gains0.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 4691 through 4751. -/
theorem low_19_triple_4751 :
    directScore lowRow19 3 4751 = 25489706302321761940030311260967463456167140810 := by
  exact direct_score_update (by decide)
    low_19_triple_4691 gains0.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 4751 through 4801. -/
theorem low_19_triple_4801 :
    directScore lowRow19 3 4801 = 25635780796934052896796815027841862722523678210 := by
  exact direct_score_update (by decide)
    low_19_triple_4751 gains0.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 4801 through 4861. -/
theorem low_19_triple_4861 :
    directScore lowRow19 3 4861 = 25718419030102559538627633279727530949234517886 := by
  exact direct_score_update (by decide)
    low_19_triple_4801 gains0.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 4861 through 4889. -/
theorem low_19_triple_4889 :
    directScore lowRow19 3 4889 = 25779706118114515837732394589430108525698256238 := by
  exact direct_score_update (by decide)
    low_19_triple_4861 gains0.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 4889 through 4919. -/
theorem low_19_triple_4919 :
    directScore lowRow19 3 4919 = 25840552682706223708242723212283796914932675366 := by
  exact direct_score_update (by decide)
    low_19_triple_4889 gains0.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 4919 through 4943. -/
theorem low_19_triple_4943 :
    directScore lowRow19 3 4943 = 25921203817397927751812002614445875423039175666 := by
  exact direct_score_update (by decide)
    low_19_triple_4919 gains0.2.2.2.2.2.2.2.2.2.2.2.2.2 (by decide)

end PseudoPrime.PrimeTestBounds.MillerRabin
