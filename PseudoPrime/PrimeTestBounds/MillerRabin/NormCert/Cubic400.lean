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
private theorem check400 :
    refinedCubicEnergyDiff 400 51329 128 (refinedSplineSample 51457) =
      156789915045592288444674483817404 := by
  decide_cbv

private theorem row400 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (51329 + j) ^ 2 +
          refinedSplineSample (51329 + j) * refinedSplineSample (51329 + j + 1))) =
      156789915045592288444674483817404 :=
  ((refined_cubic_energy_diff_eq 400 51329 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check400

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check401 :
    refinedCubicEnergyDiff 401 51457 128 (refinedSplineSample 51585) =
      154846691378750135535996681519809 := by
  decide_cbv

private theorem row401 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (51457 + j) ^ 2 +
          refinedSplineSample (51457 + j) * refinedSplineSample (51457 + j + 1))) =
      154846691378750135535996681519809 :=
  ((refined_cubic_energy_diff_eq 401 51457 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check401

private theorem through401 :
    (∑ j ∈ Finset.range 256,
        (2 * refinedSplineSample (51329 + j) ^ 2 +
          refinedSplineSample (51329 + j) * refinedSplineSample (51329 + j + 1))) =
      311636606424342423980671165337213 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, Finset.sum_range_add, row400]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row401]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check402 :
    refinedCubicEnergyDiff 402 51585 128 (refinedSplineSample 51713) =
      152926244997342038001381136126276 := by
  decide_cbv

private theorem row402 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (51585 + j) ^ 2 +
          refinedSplineSample (51585 + j) * refinedSplineSample (51585 + j + 1))) =
      152926244997342038001381136126276 :=
  ((refined_cubic_energy_diff_eq 402 51585 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check402

private theorem through402 :
    (∑ j ∈ Finset.range 384,
        (2 * refinedSplineSample (51329 + j) ^ 2 +
          refinedSplineSample (51329 + j) * refinedSplineSample (51329 + j + 1))) =
      464562851421684461982052301463489 := by
  rw [show (384 : ℕ) = 256 + 128 from rfl, Finset.sum_range_add, through401]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row402]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check403 :
    refinedCubicEnergyDiff 403 51713 128 (refinedSplineSample 51841) =
      151028483159674432995962564982160 := by
  decide_cbv

private theorem row403 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (51713 + j) ^ 2 +
          refinedSplineSample (51713 + j) * refinedSplineSample (51713 + j + 1))) =
      151028483159674432995962564982160 :=
  ((refined_cubic_energy_diff_eq 403 51713 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check403

private theorem through403 :
    (∑ j ∈ Finset.range 512,
        (2 * refinedSplineSample (51329 + j) ^ 2 +
          refinedSplineSample (51329 + j) * refinedSplineSample (51329 + j + 1))) =
      615591334581358894978014866445649 := by
  rw [show (512 : ℕ) = 384 + 128 from rfl, Finset.sum_range_add, through402]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row403]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check404 :
    refinedCubicEnergyDiff 404 51841 128 (refinedSplineSample 51969) =
      149153329940913186625921565224173 := by
  decide_cbv

private theorem row404 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (51841 + j) ^ 2 +
          refinedSplineSample (51841 + j) * refinedSplineSample (51841 + j + 1))) =
      149153329940913186625921565224173 :=
  ((refined_cubic_energy_diff_eq 404 51841 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check404

private theorem through404 :
    (∑ j ∈ Finset.range 640,
        (2 * refinedSplineSample (51329 + j) ^ 2 +
          refinedSplineSample (51329 + j) * refinedSplineSample (51329 + j + 1))) =
      764744664522272081603936431669822 := by
  rw [show (640 : ℕ) = 512 + 128 from rfl, Finset.sum_range_add, through403]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row404]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check405 :
    refinedCubicEnergyDiff 405 51969 128 (refinedSplineSample 52097) =
      147300716094916830824732333556620 := by
  decide_cbv

private theorem row405 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (51969 + j) ^ 2 +
          refinedSplineSample (51969 + j) * refinedSplineSample (51969 + j + 1))) =
      147300716094916830824732333556620 :=
  ((refined_cubic_energy_diff_eq 405 51969 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check405

private theorem through405 :
    (∑ j ∈ Finset.range 768,
        (2 * refinedSplineSample (51329 + j) ^ 2 +
          refinedSplineSample (51329 + j) * refinedSplineSample (51329 + j + 1))) =
      912045380617188912428668765226442 := by
  rw [show (768 : ℕ) = 640 + 128 from rfl, Finset.sum_range_add, through404]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row405]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check406 :
    refinedCubicEnergyDiff 406 52097 128 (refinedSplineSample 52225) =
      145470570282966898795090381788717 := by
  decide_cbv

private theorem row406 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (52097 + j) ^ 2 +
          refinedSplineSample (52097 + j) * refinedSplineSample (52097 + j + 1))) =
      145470570282966898795090381788717 :=
  ((refined_cubic_energy_diff_eq 406 52097 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check406

private theorem through406 :
    (∑ j ∈ Finset.range 896,
        (2 * refinedSplineSample (51329 + j) ^ 2 +
          refinedSplineSample (51329 + j) * refinedSplineSample (51329 + j + 1))) =
      1057515950900155811223759147015159 := by
  rw [show (896 : ℕ) = 768 + 128 from rfl, Finset.sum_range_add, through405]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row406]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check407 :
    refinedCubicEnergyDiff 407 52225 128 (refinedSplineSample 52353) =
      143662812077783565150613143932188 := by
  decide_cbv

private theorem row407 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (52225 + j) ^ 2 +
          refinedSplineSample (52225 + j) * refinedSplineSample (52225 + j + 1))) =
      143662812077783565150613143932188 :=
  ((refined_cubic_energy_diff_eq 407 52225 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check407

private theorem through407 :
    (∑ j ∈ Finset.range 1024,
        (2 * refinedSplineSample (51329 + j) ^ 2 +
          refinedSplineSample (51329 + j) * refinedSplineSample (51329 + j + 1))) =
      1201178762977939376374372290947347 := by
  rw [show (1024 : ℕ) = 896 + 128 from rfl, Finset.sum_range_add, through406]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row407]
  rfl

public section

/-- Exact energy of the cubic cells in the specified consecutive block. -/
theorem refined_cubic_certificate_400 :
    (∑ j ∈ Finset.range 1024,
        (2 * refinedSplineSample (51329 + j) ^ 2 +
          refinedSplineSample (51329 + j) * refinedSplineSample (51329 + j + 1))) =
      1201178762977939376374372290947347 :=
  through407

end

end PseudoPrime.PrimeTestBounds.MillerRabin.NormCert
