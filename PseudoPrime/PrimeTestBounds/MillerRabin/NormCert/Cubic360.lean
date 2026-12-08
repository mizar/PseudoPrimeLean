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
private theorem check360 :
    refinedCubicEnergyDiff 360 46209 128 (refinedSplineSample 46337) =
      259825286648853149219069401713540 := by
  decide_cbv

private theorem row360 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (46209 + j) ^ 2 +
          refinedSplineSample (46209 + j) * refinedSplineSample (46209 + j + 1))) =
      259825286648853149219069401713540 :=
  ((refined_cubic_energy_diff_eq 360 46209 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check360

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check361 :
    refinedCubicEnergyDiff 361 46337 128 (refinedSplineSample 46465) =
      256536008602055046642784139704584 := by
  decide_cbv

private theorem row361 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (46337 + j) ^ 2 +
          refinedSplineSample (46337 + j) * refinedSplineSample (46337 + j + 1))) =
      256536008602055046642784139704584 :=
  ((refined_cubic_energy_diff_eq 361 46337 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check361

private theorem through361 :
    (∑ j ∈ Finset.range 256,
        (2 * refinedSplineSample (46209 + j) ^ 2 +
          refinedSplineSample (46209 + j) * refinedSplineSample (46209 + j + 1))) =
      516361295250908195861853541418124 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, Finset.sum_range_add, row360]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row361]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check362 :
    refinedCubicEnergyDiff 362 46465 128 (refinedSplineSample 46593) =
      253275073929541035825235801196596 := by
  decide_cbv

private theorem row362 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (46465 + j) ^ 2 +
          refinedSplineSample (46465 + j) * refinedSplineSample (46465 + j + 1))) =
      253275073929541035825235801196596 :=
  ((refined_cubic_energy_diff_eq 362 46465 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check362

private theorem through362 :
    (∑ j ∈ Finset.range 384,
        (2 * refinedSplineSample (46209 + j) ^ 2 +
          refinedSplineSample (46209 + j) * refinedSplineSample (46209 + j + 1))) =
      769636369180449231687089342614720 := by
  rw [show (384 : ℕ) = 256 + 128 from rfl, Finset.sum_range_add, through361]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row362]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check363 :
    refinedCubicEnergyDiff 363 46593 128 (refinedSplineSample 46721) =
      250044872006437830847625571907786 := by
  decide_cbv

private theorem row363 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (46593 + j) ^ 2 +
          refinedSplineSample (46593 + j) * refinedSplineSample (46593 + j + 1))) =
      250044872006437830847625571907786 :=
  ((refined_cubic_energy_diff_eq 363 46593 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check363

private theorem through363 :
    (∑ j ∈ Finset.range 512,
        (2 * refinedSplineSample (46209 + j) ^ 2 +
          refinedSplineSample (46209 + j) * refinedSplineSample (46209 + j + 1))) =
      1019681241186887062534714914522506 := by
  rw [show (512 : ℕ) = 384 + 128 from rfl, Finset.sum_range_add, through362]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row363]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check364 :
    refinedCubicEnergyDiff 364 46721 128 (refinedSplineSample 46849) =
      246847579820747222182549707825390 := by
  decide_cbv

private theorem row364 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (46721 + j) ^ 2 +
          refinedSplineSample (46721 + j) * refinedSplineSample (46721 + j + 1))) =
      246847579820747222182549707825390 :=
  ((refined_cubic_energy_diff_eq 364 46721 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check364

private theorem through364 :
    (∑ j ∈ Finset.range 640,
        (2 * refinedSplineSample (46209 + j) ^ 2 +
          refinedSplineSample (46209 + j) * refinedSplineSample (46209 + j + 1))) =
      1266528821007634284717264622347896 := by
  rw [show (640 : ℕ) = 512 + 128 from rfl, Finset.sum_range_add, through363]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row364]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check365 :
    refinedCubicEnergyDiff 365 46849 128 (refinedSplineSample 46977) =
      243685157963217230613797767805226 := by
  decide_cbv

private theorem row365 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (46849 + j) ^ 2 +
          refinedSplineSample (46849 + j) * refinedSplineSample (46849 + j + 1))) =
      243685157963217230613797767805226 :=
  ((refined_cubic_energy_diff_eq 365 46849 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check365

private theorem through365 :
    (∑ j ∈ Finset.range 768,
        (2 * refinedSplineSample (46209 + j) ^ 2 +
          refinedSplineSample (46209 + j) * refinedSplineSample (46209 + j + 1))) =
      1510213978970851515331062390153122 := by
  rw [show (768 : ℕ) = 640 + 128 from rfl, Finset.sum_range_add, through364]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row365]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check366 :
    refinedCubicEnergyDiff 366 46977 128 (refinedSplineSample 47105) =
      240559344981228034986474605829222 := by
  decide_cbv

private theorem row366 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (46977 + j) ^ 2 +
          refinedSplineSample (46977 + j) * refinedSplineSample (46977 + j + 1))) =
      240559344981228034986474605829222 :=
  ((refined_cubic_energy_diff_eq 366 46977 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check366

private theorem through366 :
    (∑ j ∈ Finset.range 896,
        (2 * refinedSplineSample (46209 + j) ^ 2 +
          refinedSplineSample (46209 + j) * refinedSplineSample (46209 + j + 1))) =
      1750773323952079550317536995982344 := by
  rw [show (896 : ℕ) = 768 + 128 from rfl, Finset.sum_range_add, through365]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row366]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check367 :
    refinedCubicEnergyDiff 367 47105 128 (refinedSplineSample 47233) =
      237471654259830285325442503830614 := by
  decide_cbv

private theorem row367 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (47105 + j) ^ 2 +
          refinedSplineSample (47105 + j) * refinedSplineSample (47105 + j + 1))) =
      237471654259830285325442503830614 :=
  ((refined_cubic_energy_diff_eq 367 47105 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check367

private theorem through367 :
    (∑ j ∈ Finset.range 1024,
        (2 * refinedSplineSample (46209 + j) ^ 2 +
          refinedSplineSample (46209 + j) * refinedSplineSample (46209 + j + 1))) =
      1988244978211909835642979499812958 := by
  rw [show (1024 : ℕ) = 896 + 128 from rfl, Finset.sum_range_add, through366]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row367]
  rfl

public section

/-- Exact energy of the cubic cells in the specified consecutive block. -/
theorem refined_cubic_certificate_360 :
    (∑ j ∈ Finset.range 1024,
        (2 * refinedSplineSample (46209 + j) ^ 2 +
          refinedSplineSample (46209 + j) * refinedSplineSample (46209 + j + 1))) =
      1988244978211909835642979499812958 :=
  through367

end

end PseudoPrime.PrimeTestBounds.MillerRabin.NormCert
