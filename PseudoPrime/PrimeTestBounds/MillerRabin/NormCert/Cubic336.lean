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
private theorem check336 :
    refinedCubicEnergyDiff 336 43137 128 (refinedSplineSample 43265) =
      338317153728291695648235410018488 := by
  decide_cbv

private theorem row336 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (43137 + j) ^ 2 +
          refinedSplineSample (43137 + j) * refinedSplineSample (43137 + j + 1))) =
      338317153728291695648235410018488 :=
  ((refined_cubic_energy_diff_eq 336 43137 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check336

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check337 :
    refinedCubicEnergyDiff 337 43265 128 (refinedSplineSample 43393) =
      335430887535989965786080226362711 := by
  decide_cbv

private theorem row337 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (43265 + j) ^ 2 +
          refinedSplineSample (43265 + j) * refinedSplineSample (43265 + j + 1))) =
      335430887535989965786080226362711 :=
  ((refined_cubic_energy_diff_eq 337 43265 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check337

private theorem through337 :
    (∑ j ∈ Finset.range 256,
        (2 * refinedSplineSample (43137 + j) ^ 2 +
          refinedSplineSample (43137 + j) * refinedSplineSample (43137 + j + 1))) =
      673748041264281661434315636381199 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, Finset.sum_range_add, row336]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row337]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check338 :
    refinedCubicEnergyDiff 338 43393 128 (refinedSplineSample 43521) =
      332481310970148162457139092336216 := by
  decide_cbv

private theorem row338 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (43393 + j) ^ 2 +
          refinedSplineSample (43393 + j) * refinedSplineSample (43393 + j + 1))) =
      332481310970148162457139092336216 :=
  ((refined_cubic_energy_diff_eq 338 43393 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check338

private theorem through338 :
    (∑ j ∈ Finset.range 384,
        (2 * refinedSplineSample (43137 + j) ^ 2 +
          refinedSplineSample (43137 + j) * refinedSplineSample (43137 + j + 1))) =
      1006229352234429823891454728717415 := by
  rw [show (384 : ℕ) = 256 + 128 from rfl, Finset.sum_range_add, through337]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row338]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check339 :
    refinedCubicEnergyDiff 339 43521 128 (refinedSplineSample 43649) =
      329472197902216687903483239180846 := by
  decide_cbv

private theorem row339 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (43521 + j) ^ 2 +
          refinedSplineSample (43521 + j) * refinedSplineSample (43521 + j + 1))) =
      329472197902216687903483239180846 :=
  ((refined_cubic_energy_diff_eq 339 43521 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check339

private theorem through339 :
    (∑ j ∈ Finset.range 512,
        (2 * refinedSplineSample (43137 + j) ^ 2 +
          refinedSplineSample (43137 + j) * refinedSplineSample (43137 + j + 1))) =
      1335701550136646511794937967898261 := by
  rw [show (512 : ℕ) = 384 + 128 from rfl, Finset.sum_range_add, through338]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row339]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check340 :
    refinedCubicEnergyDiff 340 43649 128 (refinedSplineSample 43777) =
      326407451521095203252734438715138 := by
  decide_cbv

private theorem row340 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (43649 + j) ^ 2 +
          refinedSplineSample (43649 + j) * refinedSplineSample (43649 + j + 1))) =
      326407451521095203252734438715138 :=
  ((refined_cubic_energy_diff_eq 340 43649 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check340

private theorem through340 :
    (∑ j ∈ Finset.range 640,
        (2 * refinedSplineSample (43137 + j) ^ 2 +
          refinedSplineSample (43137 + j) * refinedSplineSample (43137 + j + 1))) =
      1662109001657741715047672406613399 := by
  rw [show (640 : ℕ) = 512 + 128 from rfl, Finset.sum_range_add, through339]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row340]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check341 :
    refinedCubicEnergyDiff 341 43777 128 (refinedSplineSample 43905) =
      323291086646943496979472017620362 := by
  decide_cbv

private theorem row341 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (43777 + j) ^ 2 +
          refinedSplineSample (43777 + j) * refinedSplineSample (43777 + j + 1))) =
      323291086646943496979472017620362 :=
  ((refined_cubic_energy_diff_eq 341 43777 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check341

private theorem through341 :
    (∑ j ∈ Finset.range 768,
        (2 * refinedSplineSample (43137 + j) ^ 2 +
          refinedSplineSample (43137 + j) * refinedSplineSample (43137 + j + 1))) =
      1985400088304685212027144424233761 := by
  rw [show (768 : ℕ) = 640 + 128 from rfl, Finset.sum_range_add, through340]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row341]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check342 :
    refinedCubicEnergyDiff 342 43905 128 (refinedSplineSample 44033) =
      320127211318941769027380839991382 := by
  decide_cbv

private theorem row342 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (43905 + j) ^ 2 +
          refinedSplineSample (43905 + j) * refinedSplineSample (43905 + j + 1))) =
      320127211318941769027380839991382 :=
  ((refined_cubic_energy_diff_eq 342 43905 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check342

private theorem through342 :
    (∑ j ∈ Finset.range 896,
        (2 * refinedSplineSample (43137 + j) ^ 2 +
          refinedSplineSample (43137 + j) * refinedSplineSample (43137 + j + 1))) =
      2305527299623626981054525264225143 := by
  rw [show (896 : ℕ) = 768 + 128 from rfl, Finset.sum_range_add, through341]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row342]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check343 :
    refinedCubicEnergyDiff 343 44033 128 (refinedSplineSample 44161) =
      316920010899638916581276578184205 := by
  decide_cbv

private theorem row343 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (44033 + j) ^ 2 +
          refinedSplineSample (44033 + j) * refinedSplineSample (44033 + j + 1))) =
      316920010899638916581276578184205 :=
  ((refined_cubic_energy_diff_eq 343 44033 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check343

private theorem through343 :
    (∑ j ∈ Finset.range 1024,
        (2 * refinedSplineSample (43137 + j) ^ 2 +
          refinedSplineSample (43137 + j) * refinedSplineSample (43137 + j + 1))) =
      2622447310523265897635801842409348 := by
  rw [show (1024 : ℕ) = 896 + 128 from rfl, Finset.sum_range_add, through342]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row343]
  rfl

public section

/-- Exact energy of the cubic cells in the specified consecutive block. -/
theorem refined_cubic_certificate_336 :
    (∑ j ∈ Finset.range 1024,
        (2 * refinedSplineSample (43137 + j) ^ 2 +
          refinedSplineSample (43137 + j) * refinedSplineSample (43137 + j + 1))) =
      2622447310523265897635801842409348 :=
  through343

end

end PseudoPrime.PrimeTestBounds.MillerRabin.NormCert
