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
private theorem check144 :
    refinedCubicEnergyDiff 144 18561 128 (refinedSplineSample 18689) =
      33707790638329546789888610781 := by
  decide_cbv

private theorem row144 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (18561 + j) ^ 2 +
          refinedSplineSample (18561 + j) * refinedSplineSample (18561 + j + 1))) =
      33707790638329546789888610781 :=
  ((refined_cubic_energy_diff_eq 144 18561 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check144

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check145 :
    refinedCubicEnergyDiff 145 18689 128 (refinedSplineSample 18817) =
      40303041127585308191282254594 := by
  decide_cbv

private theorem row145 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (18689 + j) ^ 2 +
          refinedSplineSample (18689 + j) * refinedSplineSample (18689 + j + 1))) =
      40303041127585308191282254594 :=
  ((refined_cubic_energy_diff_eq 145 18689 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check145

private theorem through145 :
    (∑ j ∈ Finset.range 256,
        (2 * refinedSplineSample (18561 + j) ^ 2 +
          refinedSplineSample (18561 + j) * refinedSplineSample (18561 + j + 1))) =
      74010831765914854981170865375 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, Finset.sum_range_add, row144]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row145]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check146 :
    refinedCubicEnergyDiff 146 18817 128 (refinedSplineSample 18945) =
      46674738650696122165054819940 := by
  decide_cbv

private theorem row146 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (18817 + j) ^ 2 +
          refinedSplineSample (18817 + j) * refinedSplineSample (18817 + j + 1))) =
      46674738650696122165054819940 :=
  ((refined_cubic_energy_diff_eq 146 18817 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check146

private theorem through146 :
    (∑ j ∈ Finset.range 384,
        (2 * refinedSplineSample (18561 + j) ^ 2 +
          refinedSplineSample (18561 + j) * refinedSplineSample (18561 + j + 1))) =
      120685570416610977146225685315 := by
  rw [show (384 : ℕ) = 256 + 128 from rfl, Finset.sum_range_add, through145]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row146]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check147 :
    refinedCubicEnergyDiff 147 18945 128 (refinedSplineSample 19073) =
      52435128885886924853031598203 := by
  decide_cbv

private theorem row147 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (18945 + j) ^ 2 +
          refinedSplineSample (18945 + j) * refinedSplineSample (18945 + j + 1))) =
      52435128885886924853031598203 :=
  ((refined_cubic_energy_diff_eq 147 18945 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check147

private theorem through147 :
    (∑ j ∈ Finset.range 512,
        (2 * refinedSplineSample (18561 + j) ^ 2 +
          refinedSplineSample (18561 + j) * refinedSplineSample (18561 + j + 1))) =
      173120699302497901999257283518 := by
  rw [show (512 : ℕ) = 384 + 128 from rfl, Finset.sum_range_add, through146]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row147]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check148 :
    refinedCubicEnergyDiff 148 19073 128 (refinedSplineSample 19201) =
      57176277913258167244426094552 := by
  decide_cbv

private theorem row148 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (19073 + j) ^ 2 +
          refinedSplineSample (19073 + j) * refinedSplineSample (19073 + j + 1))) =
      57176277913258167244426094552 :=
  ((refined_cubic_energy_diff_eq 148 19073 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check148

private theorem through148 :
    (∑ j ∈ Finset.range 640,
        (2 * refinedSplineSample (18561 + j) ^ 2 +
          refinedSplineSample (18561 + j) * refinedSplineSample (18561 + j + 1))) =
      230296977215756069243683378070 := by
  rw [show (640 : ℕ) = 512 + 128 from rfl, Finset.sum_range_add, through147]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row148]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check149 :
    refinedCubicEnergyDiff 149 19201 128 (refinedSplineSample 19329) =
      60496813254815080325935659395 := by
  decide_cbv

private theorem row149 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (19201 + j) ^ 2 +
          refinedSplineSample (19201 + j) * refinedSplineSample (19201 + j + 1))) =
      60496813254815080325935659395 :=
  ((refined_cubic_energy_diff_eq 149 19201 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check149

private theorem through149 :
    (∑ j ∈ Finset.range 768,
        (2 * refinedSplineSample (18561 + j) ^ 2 +
          refinedSplineSample (18561 + j) * refinedSplineSample (18561 + j + 1))) =
      290793790470571149569619037465 := by
  rw [show (768 : ℕ) = 640 + 128 from rfl, Finset.sum_range_add, through148]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row149]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check150 :
    refinedCubicEnergyDiff 150 19329 128 (refinedSplineSample 19457) =
      62033746116034316878051872561 := by
  decide_cbv

private theorem row150 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (19329 + j) ^ 2 +
          refinedSplineSample (19329 + j) * refinedSplineSample (19329 + j + 1))) =
      62033746116034316878051872561 :=
  ((refined_cubic_energy_diff_eq 150 19329 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check150

private theorem through150 :
    (∑ j ∈ Finset.range 896,
        (2 * refinedSplineSample (18561 + j) ^ 2 +
          refinedSplineSample (18561 + j) * refinedSplineSample (18561 + j + 1))) =
      352827536586605466447670910026 := by
  rw [show (896 : ℕ) = 768 + 128 from rfl, Finset.sum_range_add, through149]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row150]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check151 :
    refinedCubicEnergyDiff 151 19457 128 (refinedSplineSample 19585) =
      61496646809869640632172969408 := by
  decide_cbv

private theorem row151 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (19457 + j) ^ 2 +
          refinedSplineSample (19457 + j) * refinedSplineSample (19457 + j + 1))) =
      61496646809869640632172969408 :=
  ((refined_cubic_energy_diff_eq 151 19457 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check151

private theorem through151 :
    (∑ j ∈ Finset.range 1024,
        (2 * refinedSplineSample (18561 + j) ^ 2 +
          refinedSplineSample (18561 + j) * refinedSplineSample (18561 + j + 1))) =
      414324183396475107079843879434 := by
  rw [show (1024 : ℕ) = 896 + 128 from rfl, Finset.sum_range_add, through150]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row151]
  rfl

public section

/-- Exact energy of the cubic cells in the specified consecutive block. -/
theorem refined_cubic_certificate_144 :
    (∑ j ∈ Finset.range 1024,
        (2 * refinedSplineSample (18561 + j) ^ 2 +
          refinedSplineSample (18561 + j) * refinedSplineSample (18561 + j + 1))) =
      414324183396475107079843879434 :=
  through151

end

end PseudoPrime.PrimeTestBounds.MillerRabin.NormCert
