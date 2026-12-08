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
private theorem check280 :
    refinedCubicEnergyDiff 280 35969 128 (refinedSplineSample 36097) =
      352587153832008907263523380764066 := by
  decide_cbv

private theorem row280 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (35969 + j) ^ 2 +
          refinedSplineSample (35969 + j) * refinedSplineSample (35969 + j + 1))) =
      352587153832008907263523380764066 :=
  ((refined_cubic_energy_diff_eq 280 35969 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check280

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check281 :
    refinedCubicEnergyDiff 281 36097 128 (refinedSplineSample 36225) =
      354938324290422051538700594950277 := by
  decide_cbv

private theorem row281 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (36097 + j) ^ 2 +
          refinedSplineSample (36097 + j) * refinedSplineSample (36097 + j + 1))) =
      354938324290422051538700594950277 :=
  ((refined_cubic_energy_diff_eq 281 36097 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check281

private theorem through281 :
    (∑ j ∈ Finset.range 256,
        (2 * refinedSplineSample (35969 + j) ^ 2 +
          refinedSplineSample (35969 + j) * refinedSplineSample (35969 + j + 1))) =
      707525478122430958802223975714343 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, Finset.sum_range_add, row280]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row281]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check282 :
    refinedCubicEnergyDiff 282 36225 128 (refinedSplineSample 36353) =
      357204851121953658680513284786833 := by
  decide_cbv

private theorem row282 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (36225 + j) ^ 2 +
          refinedSplineSample (36225 + j) * refinedSplineSample (36225 + j + 1))) =
      357204851121953658680513284786833 :=
  ((refined_cubic_energy_diff_eq 282 36225 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check282

private theorem through282 :
    (∑ j ∈ Finset.range 384,
        (2 * refinedSplineSample (35969 + j) ^ 2 +
          refinedSplineSample (35969 + j) * refinedSplineSample (35969 + j + 1))) =
      1064730329244384617482737260501176 := by
  rw [show (384 : ℕ) = 256 + 128 from rfl, Finset.sum_range_add, through281]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row282]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check283 :
    refinedCubicEnergyDiff 283 36353 128 (refinedSplineSample 36481) =
      359385358233942119929564712179680 := by
  decide_cbv

private theorem row283 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (36353 + j) ^ 2 +
          refinedSplineSample (36353 + j) * refinedSplineSample (36353 + j + 1))) =
      359385358233942119929564712179680 :=
  ((refined_cubic_energy_diff_eq 283 36353 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check283

private theorem through283 :
    (∑ j ∈ Finset.range 512,
        (2 * refinedSplineSample (35969 + j) ^ 2 +
          refinedSplineSample (35969 + j) * refinedSplineSample (35969 + j + 1))) =
      1424115687478326737412301972680856 := by
  rw [show (512 : ℕ) = 384 + 128 from rfl, Finset.sum_range_add, through282]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row283]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check284 :
    refinedCubicEnergyDiff 284 36481 128 (refinedSplineSample 36609) =
      361478789939088270160736021843726 := by
  decide_cbv

private theorem row284 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (36481 + j) ^ 2 +
          refinedSplineSample (36481 + j) * refinedSplineSample (36481 + j + 1))) =
      361478789939088270160736021843726 :=
  ((refined_cubic_energy_diff_eq 284 36481 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check284

private theorem through284 :
    (∑ j ∈ Finset.range 640,
        (2 * refinedSplineSample (35969 + j) ^ 2 +
          refinedSplineSample (35969 + j) * refinedSplineSample (35969 + j + 1))) =
      1785594477417415007573037994524582 := by
  rw [show (640 : ℕ) = 512 + 128 from rfl, Finset.sum_range_add, through283]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row284]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check285 :
    refinedCubicEnergyDiff 285 36609 128 (refinedSplineSample 36737) =
      363484262938100744421424589395677 := by
  decide_cbv

private theorem row285 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (36609 + j) ^ 2 +
          refinedSplineSample (36609 + j) * refinedSplineSample (36609 + j + 1))) =
      363484262938100744421424589395677 :=
  ((refined_cubic_energy_diff_eq 285 36609 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check285

private theorem through285 :
    (∑ j ∈ Finset.range 768,
        (2 * refinedSplineSample (35969 + j) ^ 2 +
          refinedSplineSample (35969 + j) * refinedSplineSample (35969 + j + 1))) =
      2149078740355515751994462583920259 := by
  rw [show (768 : ℕ) = 640 + 128 from rfl, Finset.sum_range_add, through284]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row285]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check286 :
    refinedCubicEnergyDiff 286 36737 128 (refinedSplineSample 36865) =
      365400859324188255911316490628180 := by
  decide_cbv

private theorem row286 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (36737 + j) ^ 2 +
          refinedSplineSample (36737 + j) * refinedSplineSample (36737 + j + 1))) =
      365400859324188255911316490628180 :=
  ((refined_cubic_energy_diff_eq 286 36737 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check286

private theorem through286 :
    (∑ j ∈ Finset.range 896,
        (2 * refinedSplineSample (35969 + j) ^ 2 +
          refinedSplineSample (35969 + j) * refinedSplineSample (35969 + j + 1))) =
      2514479599679704007905779074548439 := by
  rw [show (896 : ℕ) = 768 + 128 from rfl, Finset.sum_range_add, through285]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row286]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check287 :
    refinedCubicEnergyDiff 287 36865 128 (refinedSplineSample 36993) =
      367227695730519494641308208406132 := by
  decide_cbv

private theorem row287 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (36865 + j) ^ 2 +
          refinedSplineSample (36865 + j) * refinedSplineSample (36865 + j + 1))) =
      367227695730519494641308208406132 :=
  ((refined_cubic_energy_diff_eq 287 36865 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check287

private theorem through287 :
    (∑ j ∈ Finset.range 1024,
        (2 * refinedSplineSample (35969 + j) ^ 2 +
          refinedSplineSample (35969 + j) * refinedSplineSample (35969 + j + 1))) =
      2881707295410223502547087282954571 := by
  rw [show (1024 : ℕ) = 896 + 128 from rfl, Finset.sum_range_add, through286]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row287]
  rfl

public section

/-- Exact energy of the cubic cells in the specified consecutive block. -/
theorem refined_cubic_certificate_280 :
    (∑ j ∈ Finset.range 1024,
        (2 * refinedSplineSample (35969 + j) ^ 2 +
          refinedSplineSample (35969 + j) * refinedSplineSample (35969 + j + 1))) =
      2881707295410223502547087282954571 :=
  through287

end

end PseudoPrime.PrimeTestBounds.MillerRabin.NormCert
