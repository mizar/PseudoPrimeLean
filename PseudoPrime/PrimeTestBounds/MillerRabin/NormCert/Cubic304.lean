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
private theorem check304 :
    refinedCubicEnergyDiff 304 39041 128 (refinedSplineSample 39169) =
      383877857783081190263346611289258 := by
  decide_cbv

private theorem row304 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (39041 + j) ^ 2 +
          refinedSplineSample (39041 + j) * refinedSplineSample (39041 + j + 1))) =
      383877857783081190263346611289258 :=
  ((refined_cubic_energy_diff_eq 304 39041 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check304

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check305 :
    refinedCubicEnergyDiff 305 39169 128 (refinedSplineSample 39297) =
      383981406432681166914129788702234 := by
  decide_cbv

private theorem row305 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (39169 + j) ^ 2 +
          refinedSplineSample (39169 + j) * refinedSplineSample (39169 + j + 1))) =
      383981406432681166914129788702234 :=
  ((refined_cubic_energy_diff_eq 305 39169 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check305

private theorem through305 :
    (∑ j ∈ Finset.range 256,
        (2 * refinedSplineSample (39041 + j) ^ 2 +
          refinedSplineSample (39041 + j) * refinedSplineSample (39041 + j + 1))) =
      767859264215762357177476399991492 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, Finset.sum_range_add, row304]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row305]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check306 :
    refinedCubicEnergyDiff 306 39297 128 (refinedSplineSample 39425) =
      383985362924947689695770204076892 := by
  decide_cbv

private theorem row306 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (39297 + j) ^ 2 +
          refinedSplineSample (39297 + j) * refinedSplineSample (39297 + j + 1))) =
      383985362924947689695770204076892 :=
  ((refined_cubic_energy_diff_eq 306 39297 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check306

private theorem through306 :
    (∑ j ∈ Finset.range 384,
        (2 * refinedSplineSample (39041 + j) ^ 2 +
          refinedSplineSample (39041 + j) * refinedSplineSample (39041 + j + 1))) =
      1151844627140710046873246604068384 := by
  rw [show (384 : ℕ) = 256 + 128 from rfl, Finset.sum_range_add, through305]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row306]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check307 :
    refinedCubicEnergyDiff 307 39425 128 (refinedSplineSample 39553) =
      383889467850146355986869181134360 := by
  decide_cbv

private theorem row307 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (39425 + j) ^ 2 +
          refinedSplineSample (39425 + j) * refinedSplineSample (39425 + j + 1))) =
      383889467850146355986869181134360 :=
  ((refined_cubic_energy_diff_eq 307 39425 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check307

private theorem through307 :
    (∑ j ∈ Finset.range 512,
        (2 * refinedSplineSample (39041 + j) ^ 2 +
          refinedSplineSample (39041 + j) * refinedSplineSample (39041 + j + 1))) =
      1535734094990856402860115785202744 := by
  rw [show (512 : ℕ) = 384 + 128 from rfl, Finset.sum_range_add, through306]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row307]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check308 :
    refinedCubicEnergyDiff 308 39553 128 (refinedSplineSample 39681) =
      383693470750813679742561995161184 := by
  decide_cbv

private theorem row308 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (39553 + j) ^ 2 +
          refinedSplineSample (39553 + j) * refinedSplineSample (39553 + j + 1))) =
      383693470750813679742561995161184 :=
  ((refined_cubic_energy_diff_eq 308 39553 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check308

private theorem through308 :
    (∑ j ∈ Finset.range 640,
        (2 * refinedSplineSample (39041 + j) ^ 2 +
          refinedSplineSample (39041 + j) * refinedSplineSample (39041 + j + 1))) =
      1919427565741670082602677780363928 := by
  rw [show (640 : ℕ) = 512 + 128 from rfl, Finset.sum_range_add, through307]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row308]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check309 :
    refinedCubicEnergyDiff 309 39681 128 (refinedSplineSample 39809) =
      383397132650715509991698581839612 := by
  decide_cbv

private theorem row309 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (39681 + j) ^ 2 +
          refinedSplineSample (39681 + j) * refinedSplineSample (39681 + j + 1))) =
      383397132650715509991698581839612 :=
  ((refined_cubic_energy_diff_eq 309 39681 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check309

private theorem through309 :
    (∑ j ∈ Finset.range 768,
        (2 * refinedSplineSample (39041 + j) ^ 2 +
          refinedSplineSample (39041 + j) * refinedSplineSample (39041 + j + 1))) =
      2302824698392385592594376362203540 := by
  rw [show (768 : ℕ) = 640 + 128 from rfl, Finset.sum_range_add, through308]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row309]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check310 :
    refinedCubicEnergyDiff 310 39809 128 (refinedSplineSample 39937) =
      383000240977524979293838053595153 := by
  decide_cbv

private theorem row310 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (39809 + j) ^ 2 +
          refinedSplineSample (39809 + j) * refinedSplineSample (39809 + j + 1))) =
      383000240977524979293838053595153 :=
  ((refined_cubic_energy_diff_eq 310 39809 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check310

private theorem through310 :
    (∑ j ∈ Finset.range 896,
        (2 * refinedSplineSample (39041 + j) ^ 2 +
          refinedSplineSample (39041 + j) * refinedSplineSample (39041 + j + 1))) =
      2685824939369910571888214415798693 := by
  rw [show (896 : ℕ) = 768 + 128 from rfl, Finset.sum_range_add, through309]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row310]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check311 :
    refinedCubicEnergyDiff 311 39937 128 (refinedSplineSample 40065) =
      382502610598921475418479492018424 := by
  decide_cbv

private theorem row311 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (39937 + j) ^ 2 +
          refinedSplineSample (39937 + j) * refinedSplineSample (39937 + j + 1))) =
      382502610598921475418479492018424 :=
  ((refined_cubic_energy_diff_eq 311 39937 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check311

private theorem through311 :
    (∑ j ∈ Finset.range 1024,
        (2 * refinedSplineSample (39041 + j) ^ 2 +
          refinedSplineSample (39041 + j) * refinedSplineSample (39041 + j + 1))) =
      3068327549968832047306693907817117 := by
  rw [show (1024 : ℕ) = 896 + 128 from rfl, Finset.sum_range_add, through310]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row311]
  rfl

public section

/-- Exact energy of the cubic cells in the specified consecutive block. -/
theorem refined_cubic_certificate_304 :
    (∑ j ∈ Finset.range 1024,
        (2 * refinedSplineSample (39041 + j) ^ 2 +
          refinedSplineSample (39041 + j) * refinedSplineSample (39041 + j + 1))) =
      3068327549968832047306693907817117 :=
  through311

end

end PseudoPrime.PrimeTestBounds.MillerRabin.NormCert
