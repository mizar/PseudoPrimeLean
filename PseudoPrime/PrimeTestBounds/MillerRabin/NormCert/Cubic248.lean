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
private theorem check248 :
    refinedCubicEnergyDiff 248 31873 128 (refinedSplineSample 32001) =
      241834088225689540440100639348563 := by
  decide_cbv

private theorem row248 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (31873 + j) ^ 2 +
          refinedSplineSample (31873 + j) * refinedSplineSample (31873 + j + 1))) =
      241834088225689540440100639348563 :=
  ((refined_cubic_energy_diff_eq 248 31873 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check248

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check249 :
    refinedCubicEnergyDiff 249 32001 128 (refinedSplineSample 32129) =
      246038342263595540017081067574096 := by
  decide_cbv

private theorem row249 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (32001 + j) ^ 2 +
          refinedSplineSample (32001 + j) * refinedSplineSample (32001 + j + 1))) =
      246038342263595540017081067574096 :=
  ((refined_cubic_energy_diff_eq 249 32001 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check249

private theorem through249 :
    (∑ j ∈ Finset.range 256,
        (2 * refinedSplineSample (31873 + j) ^ 2 +
          refinedSplineSample (31873 + j) * refinedSplineSample (31873 + j + 1))) =
      487872430489285080457181706922659 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, Finset.sum_range_add, row248]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row249]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check250 :
    refinedCubicEnergyDiff 250 32129 128 (refinedSplineSample 32257) =
      250214522656689286783307134353720 := by
  decide_cbv

private theorem row250 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (32129 + j) ^ 2 +
          refinedSplineSample (32129 + j) * refinedSplineSample (32129 + j + 1))) =
      250214522656689286783307134353720 :=
  ((refined_cubic_energy_diff_eq 250 32129 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check250

private theorem through250 :
    (∑ j ∈ Finset.range 384,
        (2 * refinedSplineSample (31873 + j) ^ 2 +
          refinedSplineSample (31873 + j) * refinedSplineSample (31873 + j + 1))) =
      738086953145974367240488841276379 := by
  rw [show (384 : ℕ) = 256 + 128 from rfl, Finset.sum_range_add, through249]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row250]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check251 :
    refinedCubicEnergyDiff 251 32257 128 (refinedSplineSample 32385) =
      254360783921437618380261028080728 := by
  decide_cbv

private theorem row251 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (32257 + j) ^ 2 +
          refinedSplineSample (32257 + j) * refinedSplineSample (32257 + j + 1))) =
      254360783921437618380261028080728 :=
  ((refined_cubic_energy_diff_eq 251 32257 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check251

private theorem through251 :
    (∑ j ∈ Finset.range 512,
        (2 * refinedSplineSample (31873 + j) ^ 2 +
          refinedSplineSample (31873 + j) * refinedSplineSample (31873 + j + 1))) =
      992447737067411985620749869357107 := by
  rw [show (512 : ℕ) = 384 + 128 from rfl, Finset.sum_range_add, through250]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row251]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check252 :
    refinedCubicEnergyDiff 252 32385 128 (refinedSplineSample 32513) =
      258475072894814617107287974398538 := by
  decide_cbv

private theorem row252 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (32385 + j) ^ 2 +
          refinedSplineSample (32385 + j) * refinedSplineSample (32385 + j + 1))) =
      258475072894814617107287974398538 :=
  ((refined_cubic_energy_diff_eq 252 32385 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check252

private theorem through252 :
    (∑ j ∈ Finset.range 640,
        (2 * refinedSplineSample (31873 + j) ^ 2 +
          refinedSplineSample (31873 + j) * refinedSplineSample (31873 + j + 1))) =
      1250922809962226602728037843755645 := by
  rw [show (640 : ℕ) = 512 + 128 from rfl, Finset.sum_range_add, through251]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row252]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check253 :
    refinedCubicEnergyDiff 253 32513 128 (refinedSplineSample 32641) =
      262555174829532835520826957680119 := by
  decide_cbv

private theorem row253 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (32513 + j) ^ 2 +
          refinedSplineSample (32513 + j) * refinedSplineSample (32513 + j + 1))) =
      262555174829532835520826957680119 :=
  ((refined_cubic_energy_diff_eq 253 32513 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check253

private theorem through253 :
    (∑ j ∈ Finset.range 768,
        (2 * refinedSplineSample (31873 + j) ^ 2 +
          refinedSplineSample (31873 + j) * refinedSplineSample (31873 + j + 1))) =
      1513477984791759438248864801435764 := by
  rw [show (768 : ℕ) = 640 + 128 from rfl, Finset.sum_range_add, through252]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row253]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check254 :
    refinedCubicEnergyDiff 254 32641 128 (refinedSplineSample 32769) =
      266599151617433028364428127739013 := by
  decide_cbv

private theorem row254 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (32641 + j) ^ 2 +
          refinedSplineSample (32641 + j) * refinedSplineSample (32641 + j + 1))) =
      266599151617433028364428127739013 :=
  ((refined_cubic_energy_diff_eq 254 32641 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check254

private theorem through254 :
    (∑ j ∈ Finset.range 896,
        (2 * refinedSplineSample (31873 + j) ^ 2 +
          refinedSplineSample (31873 + j) * refinedSplineSample (31873 + j + 1))) =
      1780077136409192466613292929174777 := by
  rw [show (896 : ℕ) = 768 + 128 from rfl, Finset.sum_range_add, through253]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row254]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check255 :
    refinedCubicEnergyDiff 255 32769 128 (refinedSplineSample 32897) =
      270605169900990155050740462305933 := by
  decide_cbv

private theorem row255 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (32769 + j) ^ 2 +
          refinedSplineSample (32769 + j) * refinedSplineSample (32769 + j + 1))) =
      270605169900990155050740462305933 :=
  ((refined_cubic_energy_diff_eq 255 32769 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check255

private theorem through255 :
    (∑ j ∈ Finset.range 1024,
        (2 * refinedSplineSample (31873 + j) ^ 2 +
          refinedSplineSample (31873 + j) * refinedSplineSample (31873 + j + 1))) =
      2050682306310182621664033391480710 := by
  rw [show (1024 : ℕ) = 896 + 128 from rfl, Finset.sum_range_add, through254]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row255]
  rfl

public section

/-- Exact energy of the cubic cells in the specified consecutive block. -/
theorem refined_cubic_certificate_248 :
    (∑ j ∈ Finset.range 1024,
        (2 * refinedSplineSample (31873 + j) ^ 2 +
          refinedSplineSample (31873 + j) * refinedSplineSample (31873 + j + 1))) =
      2050682306310182621664033391480710 :=
  through255

end

end PseudoPrime.PrimeTestBounds.MillerRabin.NormCert
