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
private theorem check448 :
    refinedCubicEnergyDiff 448 57473 128 (refinedSplineSample 57601) =
      86060777858388872765026720501100 := by
  decide_cbv

private theorem row448 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (57473 + j) ^ 2 +
          refinedSplineSample (57473 + j) * refinedSplineSample (57473 + j + 1))) =
      86060777858388872765026720501100 :=
  ((refined_cubic_energy_diff_eq 448 57473 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check448

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check449 :
    refinedCubicEnergyDiff 449 57601 128 (refinedSplineSample 57729) =
      84991693327203463956710370237428 := by
  decide_cbv

private theorem row449 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (57601 + j) ^ 2 +
          refinedSplineSample (57601 + j) * refinedSplineSample (57601 + j + 1))) =
      84991693327203463956710370237428 :=
  ((refined_cubic_energy_diff_eq 449 57601 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check449

private theorem through449 :
    (∑ j ∈ Finset.range 256,
        (2 * refinedSplineSample (57473 + j) ^ 2 +
          refinedSplineSample (57473 + j) * refinedSplineSample (57473 + j + 1))) =
      171052471185592336721737090738528 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, Finset.sum_range_add, row448]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row449]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check450 :
    refinedCubicEnergyDiff 450 57729 128 (refinedSplineSample 57857) =
      83935915494441047030482725278054 := by
  decide_cbv

private theorem row450 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (57729 + j) ^ 2 +
          refinedSplineSample (57729 + j) * refinedSplineSample (57729 + j + 1))) =
      83935915494441047030482725278054 :=
  ((refined_cubic_energy_diff_eq 450 57729 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check450

private theorem through450 :
    (∑ j ∈ Finset.range 384,
        (2 * refinedSplineSample (57473 + j) ^ 2 +
          refinedSplineSample (57473 + j) * refinedSplineSample (57473 + j + 1))) =
      254988386680033383752219816016582 := by
  rw [show (384 : ℕ) = 256 + 128 from rfl, Finset.sum_range_add, through449]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row450]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check451 :
    refinedCubicEnergyDiff 451 57857 128 (refinedSplineSample 57985) =
      82893259993313845758359844035581 := by
  decide_cbv

private theorem row451 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (57857 + j) ^ 2 +
          refinedSplineSample (57857 + j) * refinedSplineSample (57857 + j + 1))) =
      82893259993313845758359844035581 :=
  ((refined_cubic_energy_diff_eq 451 57857 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check451

private theorem through451 :
    (∑ j ∈ Finset.range 512,
        (2 * refinedSplineSample (57473 + j) ^ 2 +
          refinedSplineSample (57473 + j) * refinedSplineSample (57473 + j + 1))) =
      337881646673347229510579660052163 := by
  rw [show (512 : ℕ) = 384 + 128 from rfl, Finset.sum_range_add, through450]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row451]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check452 :
    refinedCubicEnergyDiff 452 57985 128 (refinedSplineSample 58113) =
      81863538216537382504096568546378 := by
  decide_cbv

private theorem row452 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (57985 + j) ^ 2 +
          refinedSplineSample (57985 + j) * refinedSplineSample (57985 + j + 1))) =
      81863538216537382504096568546378 :=
  ((refined_cubic_energy_diff_eq 452 57985 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check452

private theorem through452 :
    (∑ j ∈ Finset.range 640,
        (2 * refinedSplineSample (57473 + j) ^ 2 +
          refinedSplineSample (57473 + j) * refinedSplineSample (57473 + j + 1))) =
      419745184889884612014676228598541 := by
  rw [show (640 : ℕ) = 512 + 128 from rfl, Finset.sum_range_add, through451]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row452]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check453 :
    refinedCubicEnergyDiff 453 58113 128 (refinedSplineSample 58241) =
      80846615633019867314777145085122 := by
  decide_cbv

private theorem row453 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (58113 + j) ^ 2 +
          refinedSplineSample (58113 + j) * refinedSplineSample (58113 + j + 1))) =
      80846615633019867314777145085122 :=
  ((refined_cubic_energy_diff_eq 453 58113 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check453

private theorem through453 :
    (∑ j ∈ Finset.range 768,
        (2 * refinedSplineSample (57473 + j) ^ 2 +
          refinedSplineSample (57473 + j) * refinedSplineSample (57473 + j + 1))) =
      500591800522904479329453373683663 := by
  rw [show (768 : ℕ) = 640 + 128 from rfl, Finset.sum_range_add, through452]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row453]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check454 :
    refinedCubicEnergyDiff 454 58241 128 (refinedSplineSample 58369) =
      79842362933110727733591696282777 := by
  decide_cbv

private theorem row454 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (58241 + j) ^ 2 +
          refinedSplineSample (58241 + j) * refinedSplineSample (58241 + j + 1))) =
      79842362933110727733591696282777 :=
  ((refined_cubic_energy_diff_eq 454 58241 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check454

private theorem through454 :
    (∑ j ∈ Finset.range 896,
        (2 * refinedSplineSample (57473 + j) ^ 2 +
          refinedSplineSample (57473 + j) * refinedSplineSample (57473 + j + 1))) =
      580434163456015207063045069966440 := by
  rw [show (896 : ℕ) = 768 + 128 from rfl, Finset.sum_range_add, through453]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row454]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check455 :
    refinedCubicEnergyDiff 455 58369 128 (refinedSplineSample 58497) =
      78850608196799374192629563603058 := by
  decide_cbv

private theorem row455 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (58369 + j) ^ 2 +
          refinedSplineSample (58369 + j) * refinedSplineSample (58369 + j + 1))) =
      78850608196799374192629563603058 :=
  ((refined_cubic_energy_diff_eq 455 58369 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check455

private theorem through455 :
    (∑ j ∈ Finset.range 1024,
        (2 * refinedSplineSample (57473 + j) ^ 2 +
          refinedSplineSample (57473 + j) * refinedSplineSample (57473 + j + 1))) =
      659284771652814581255674633569498 := by
  rw [show (1024 : ℕ) = 896 + 128 from rfl, Finset.sum_range_add, through454]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row455]
  rfl

public section

/-- Exact energy of the cubic cells in the specified consecutive block. -/
theorem refined_cubic_certificate_448 :
    (∑ j ∈ Finset.range 1024,
        (2 * refinedSplineSample (57473 + j) ^ 2 +
          refinedSplineSample (57473 + j) * refinedSplineSample (57473 + j + 1))) =
      659284771652814581255674633569498 :=
  through455

end

end PseudoPrime.PrimeTestBounds.MillerRabin.NormCert
