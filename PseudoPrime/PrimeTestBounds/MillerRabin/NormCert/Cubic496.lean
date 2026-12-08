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
private theorem check496 :
    refinedCubicEnergyDiff 496 63617 128 (refinedSplineSample 63745) =
      47231364648811555124635854149117 := by
  decide_cbv

private theorem row496 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (63617 + j) ^ 2 +
          refinedSplineSample (63617 + j) * refinedSplineSample (63617 + j + 1))) =
      47231364648811555124635854149117 :=
  ((refined_cubic_energy_diff_eq 496 63617 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check496

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check497 :
    refinedCubicEnergyDiff 497 63745 128 (refinedSplineSample 63873) =
      46644647636066370002043748644667 := by
  decide_cbv

private theorem row497 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (63745 + j) ^ 2 +
          refinedSplineSample (63745 + j) * refinedSplineSample (63745 + j + 1))) =
      46644647636066370002043748644667 :=
  ((refined_cubic_energy_diff_eq 497 63745 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check497

private theorem through497 :
    (∑ j ∈ Finset.range 256,
        (2 * refinedSplineSample (63617 + j) ^ 2 +
          refinedSplineSample (63617 + j) * refinedSplineSample (63617 + j + 1))) =
      93876012284877925126679602793784 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, Finset.sum_range_add, row496]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row497]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check498 :
    refinedCubicEnergyDiff 498 63873 128 (refinedSplineSample 64001) =
      46065218111701575037111195206072 := by
  decide_cbv

private theorem row498 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (63873 + j) ^ 2 +
          refinedSplineSample (63873 + j) * refinedSplineSample (63873 + j + 1))) =
      46065218111701575037111195206072 :=
  ((refined_cubic_energy_diff_eq 498 63873 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check498

private theorem through498 :
    (∑ j ∈ Finset.range 384,
        (2 * refinedSplineSample (63617 + j) ^ 2 +
          refinedSplineSample (63617 + j) * refinedSplineSample (63617 + j + 1))) =
      139941230396579500163790797999856 := by
  rw [show (384 : ℕ) = 256 + 128 from rfl, Finset.sum_range_add, through497]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row498]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check499 :
    refinedCubicEnergyDiff 499 64001 128 (refinedSplineSample 64129) =
      45492985735171431249694637283248 := by
  decide_cbv

private theorem row499 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (64001 + j) ^ 2 +
          refinedSplineSample (64001 + j) * refinedSplineSample (64001 + j + 1))) =
      45492985735171431249694637283248 :=
  ((refined_cubic_energy_diff_eq 499 64001 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check499

private theorem through499 :
    (∑ j ∈ Finset.range 512,
        (2 * refinedSplineSample (63617 + j) ^ 2 +
          refinedSplineSample (63617 + j) * refinedSplineSample (63617 + j + 1))) =
      185434216131750931413485435283104 := by
  rw [show (512 : ℕ) = 384 + 128 from rfl, Finset.sum_range_add, through498]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row499]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check500 :
    refinedCubicEnergyDiff 500 64129 128 (refinedSplineSample 64257) =
      44927861547471655699976291112177 := by
  decide_cbv

private theorem row500 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (64129 + j) ^ 2 +
          refinedSplineSample (64129 + j) * refinedSplineSample (64129 + j + 1))) =
      44927861547471655699976291112177 :=
  ((refined_cubic_energy_diff_eq 500 64129 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check500

private theorem through500 :
    (∑ j ∈ Finset.range 640,
        (2 * refinedSplineSample (63617 + j) ^ 2 +
          refinedSplineSample (63617 + j) * refinedSplineSample (63617 + j + 1))) =
      230362077679222587113461726395281 := by
  rw [show (640 : ℕ) = 512 + 128 from rfl, Finset.sum_range_add, through499]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row500]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check501 :
    refinedCubicEnergyDiff 501 64257 128 (refinedSplineSample 64385) =
      44369757604488634740619460095732 := by
  decide_cbv

private theorem row501 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (64257 + j) ^ 2 +
          refinedSplineSample (64257 + j) * refinedSplineSample (64257 + j + 1))) =
      44369757604488634740619460095732 :=
  ((refined_cubic_energy_diff_eq 501 64257 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check501

private theorem through501 :
    (∑ j ∈ Finset.range 768,
        (2 * refinedSplineSample (63617 + j) ^ 2 +
          refinedSplineSample (63617 + j) * refinedSplineSample (63617 + j + 1))) =
      274731835283711221854081186491013 := by
  rw [show (768 : ℕ) = 640 + 128 from rfl, Finset.sum_range_add, through500]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row501]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check502 :
    refinedCubicEnergyDiff 502 64385 128 (refinedSplineSample 64513) =
      43818586702286163153649784934684 := by
  decide_cbv

private theorem row502 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (64385 + j) ^ 2 +
          refinedSplineSample (64385 + j) * refinedSplineSample (64385 + j + 1))) =
      43818586702286163153649784934684 :=
  ((refined_cubic_energy_diff_eq 502 64385 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check502

private theorem through502 :
    (∑ j ∈ Finset.range 896,
        (2 * refinedSplineSample (63617 + j) ^ 2 +
          refinedSplineSample (63617 + j) * refinedSplineSample (63617 + j + 1))) =
      318550421985997385007730971425697 := by
  rw [show (896 : ℕ) = 768 + 128 from rfl, Finset.sum_range_add, through501]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row502]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check503 :
    refinedCubicEnergyDiff 503 64513 128 (refinedSplineSample 64641) =
      43274262774835146202707582146564 := by
  decide_cbv

private theorem row503 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (64513 + j) ^ 2 +
          refinedSplineSample (64513 + j) * refinedSplineSample (64513 + j + 1))) =
      43274262774835146202707582146564 :=
  ((refined_cubic_energy_diff_eq 503 64513 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check503

private theorem through503 :
    (∑ j ∈ Finset.range 1024,
        (2 * refinedSplineSample (63617 + j) ^ 2 +
          refinedSplineSample (63617 + j) * refinedSplineSample (63617 + j + 1))) =
      361824684760832531210438553572261 := by
  rw [show (1024 : ℕ) = 896 + 128 from rfl, Finset.sum_range_add, through502]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row503]
  rfl

public section

/-- Exact energy of the cubic cells in the specified consecutive block. -/
theorem refined_cubic_certificate_496 :
    (∑ j ∈ Finset.range 1024,
        (2 * refinedSplineSample (63617 + j) ^ 2 +
          refinedSplineSample (63617 + j) * refinedSplineSample (63617 + j + 1))) =
      361824684760832531210438553572261 :=
  through503

end

end PseudoPrime.PrimeTestBounds.MillerRabin.NormCert
