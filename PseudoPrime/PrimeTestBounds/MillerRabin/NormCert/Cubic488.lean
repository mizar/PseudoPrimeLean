/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineCubicEnergy
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineSamples
public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineSamples
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs

/-! # Kernel certificates for consecutive cubic interpolation pieces. -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin.NormCert

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check488 :
    refinedCubicEnergyDiff 488 62593 128 (refinedSplineSample 62721) =
      52198722014859428099049276446347 := by
  decide_cbv

private theorem row488 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (62593 + j) ^ 2 +
          refinedSplineSample (62593 + j) * refinedSplineSample (62593 + j + 1))) =
      52198722014859428099049276446347 :=
  ((refined_cubic_energy_diff_eq 488 62593 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check488

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check489 :
    refinedCubicEnergyDiff 489 62721 128 (refinedSplineSample 62849) =
      51550297522243785910480127670107 := by
  decide_cbv

private theorem row489 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (62721 + j) ^ 2 +
          refinedSplineSample (62721 + j) * refinedSplineSample (62721 + j + 1))) =
      51550297522243785910480127670107 :=
  ((refined_cubic_energy_diff_eq 489 62721 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check489

private theorem through489 :
    (∑ j ∈ Finset.range 256,
        (2 * refinedSplineSample (62593 + j) ^ 2 +
          refinedSplineSample (62593 + j) * refinedSplineSample (62593 + j + 1))) =
      103749019537103214009529404116454 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, Finset.sum_range_add, row488]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row489]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check490 :
    refinedCubicEnergyDiff 490 62849 128 (refinedSplineSample 62977) =
      50909929548241427199671630033550 := by
  decide_cbv

private theorem row490 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (62849 + j) ^ 2 +
          refinedSplineSample (62849 + j) * refinedSplineSample (62849 + j + 1))) =
      50909929548241427199671630033550 :=
  ((refined_cubic_energy_diff_eq 490 62849 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check490

private theorem through490 :
    (∑ j ∈ Finset.range 384,
        (2 * refinedSplineSample (62593 + j) ^ 2 +
          refinedSplineSample (62593 + j) * refinedSplineSample (62593 + j + 1))) =
      154658949085344641209201034150004 := by
  rw [show (384 : ℕ) = 256 + 128 from rfl, Finset.sum_range_add, through489]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row490]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check491 :
    refinedCubicEnergyDiff 491 62977 128 (refinedSplineSample 63105) =
      50277517684872741101687963349946 := by
  decide_cbv

private theorem row491 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (62977 + j) ^ 2 +
          refinedSplineSample (62977 + j) * refinedSplineSample (62977 + j + 1))) =
      50277517684872741101687963349946 :=
  ((refined_cubic_energy_diff_eq 491 62977 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check491

private theorem through491 :
    (∑ j ∈ Finset.range 512,
        (2 * refinedSplineSample (62593 + j) ^ 2 +
          refinedSplineSample (62593 + j) * refinedSplineSample (62593 + j + 1))) =
      204936466770217382310888997499950 := by
  rw [show (512 : ℕ) = 384 + 128 from rfl, Finset.sum_range_add, through490]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row491]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check492 :
    refinedCubicEnergyDiff 492 63105 128 (refinedSplineSample 63233) =
      49652962182946529533000707592340 := by
  decide_cbv

private theorem row492 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (63105 + j) ^ 2 +
          refinedSplineSample (63105 + j) * refinedSplineSample (63105 + j + 1))) =
      49652962182946529533000707592340 :=
  ((refined_cubic_energy_diff_eq 492 63105 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check492

private theorem through492 :
    (∑ j ∈ Finset.range 640,
        (2 * refinedSplineSample (62593 + j) ^ 2 +
          refinedSplineSample (62593 + j) * refinedSplineSample (62593 + j + 1))) =
      254589428953163911843889705092290 := by
  rw [show (640 : ℕ) = 512 + 128 from rfl, Finset.sum_range_add, through491]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row492]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check493 :
    refinedCubicEnergyDiff 493 63233 128 (refinedSplineSample 63361) =
      49036165034682584758374334681586 := by
  decide_cbv

private theorem row493 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (63233 + j) ^ 2 +
          refinedSplineSample (63233 + j) * refinedSplineSample (63233 + j + 1))) =
      49036165034682584758374334681586 :=
  ((refined_cubic_energy_diff_eq 493 63233 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check493

private theorem through493 :
    (∑ j ∈ Finset.range 768,
        (2 * refinedSplineSample (62593 + j) ^ 2 +
          refinedSplineSample (62593 + j) * refinedSplineSample (62593 + j + 1))) =
      303625593987846496602264039773876 := by
  rw [show (768 : ℕ) = 640 + 128 from rfl, Finset.sum_range_add, through492]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row493]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check494 :
    refinedCubicEnergyDiff 494 63361 128 (refinedSplineSample 63489) =
      48427029765604192691659153762600 := by
  decide_cbv

private theorem row494 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (63361 + j) ^ 2 +
          refinedSplineSample (63361 + j) * refinedSplineSample (63361 + j + 1))) =
      48427029765604192691659153762600 :=
  ((refined_cubic_energy_diff_eq 494 63361 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check494

private theorem through494 :
    (∑ j ∈ Finset.range 896,
        (2 * refinedSplineSample (62593 + j) ^ 2 +
          refinedSplineSample (62593 + j) * refinedSplineSample (62593 + j + 1))) =
      352052623753450689293923193536476 := by
  rw [show (896 : ℕ) = 768 + 128 from rfl, Finset.sum_range_add, through493]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row494]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check495 :
    refinedCubicEnergyDiff 495 63489 128 (refinedSplineSample 63617) =
      47825461001583693846952079147723 := by
  decide_cbv

private theorem row495 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (63489 + j) ^ 2 +
          refinedSplineSample (63489 + j) * refinedSplineSample (63489 + j + 1))) =
      47825461001583693846952079147723 :=
  ((refined_cubic_energy_diff_eq 495 63489 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check495

private theorem through495 :
    (∑ j ∈ Finset.range 1024,
        (2 * refinedSplineSample (62593 + j) ^ 2 +
          refinedSplineSample (62593 + j) * refinedSplineSample (62593 + j + 1))) =
      399878084755034383140875272684199 := by
  rw [show (1024 : ℕ) = 896 + 128 from rfl, Finset.sum_range_add, through494]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row495]
  rfl

public section

/-- Exact energy of the cubic cells in the specified consecutive block. -/
theorem refined_cubic_certificate_488 :
    (∑ j ∈ Finset.range 1024,
        (2 * refinedSplineSample (62593 + j) ^ 2 +
          refinedSplineSample (62593 + j) * refinedSplineSample (62593 + j + 1))) =
      399878084755034383140875272684199 :=
  through495

end

end PseudoPrime.PrimeTestBounds.MillerRabin.NormCert
