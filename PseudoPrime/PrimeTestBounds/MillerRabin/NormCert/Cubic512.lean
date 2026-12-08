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
private theorem check512 :
    refinedCubicEnergyDiff 512 65665 128 (refinedSplineSample 65793) =
      38669772124374622557026691215649 := by
  decide_cbv

private theorem row512 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (65665 + j) ^ 2 +
          refinedSplineSample (65665 + j) * refinedSplineSample (65665 + j + 1))) =
      38669772124374622557026691215649 :=
  ((refined_cubic_energy_diff_eq 512 65665 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check512

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check513 :
    refinedCubicEnergyDiff 513 65793 128 (refinedSplineSample 65921) =
      38189405153116195172906861230569 := by
  decide_cbv

private theorem row513 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (65793 + j) ^ 2 +
          refinedSplineSample (65793 + j) * refinedSplineSample (65793 + j + 1))) =
      38189405153116195172906861230569 :=
  ((refined_cubic_energy_diff_eq 513 65793 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check513

private theorem through513 :
    (∑ j ∈ Finset.range 256,
        (2 * refinedSplineSample (65665 + j) ^ 2 +
          refinedSplineSample (65665 + j) * refinedSplineSample (65665 + j + 1))) =
      76859177277490817729933552446218 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, Finset.sum_range_add, row512]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row513]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check514 :
    refinedCubicEnergyDiff 514 65921 128 (refinedSplineSample 66049) =
      37715022541174651576560675921796 := by
  decide_cbv

private theorem row514 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (65921 + j) ^ 2 +
          refinedSplineSample (65921 + j) * refinedSplineSample (65921 + j + 1))) =
      37715022541174651576560675921796 :=
  ((refined_cubic_energy_diff_eq 514 65921 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check514

private theorem through514 :
    (∑ j ∈ Finset.range 384,
        (2 * refinedSplineSample (65665 + j) ^ 2 +
          refinedSplineSample (65665 + j) * refinedSplineSample (65665 + j + 1))) =
      114574199818665469306494228368014 := by
  rw [show (384 : ℕ) = 256 + 128 from rfl, Finset.sum_range_add, through513]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row514]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check515 :
    refinedCubicEnergyDiff 515 66049 128 (refinedSplineSample 66177) =
      37246540156329183982587699220454 := by
  decide_cbv

private theorem row515 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (66049 + j) ^ 2 +
          refinedSplineSample (66049 + j) * refinedSplineSample (66049 + j + 1))) =
      37246540156329183982587699220454 :=
  ((refined_cubic_energy_diff_eq 515 66049 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check515

private theorem through515 :
    (∑ j ∈ Finset.range 512,
        (2 * refinedSplineSample (65665 + j) ^ 2 +
          refinedSplineSample (65665 + j) * refinedSplineSample (65665 + j + 1))) =
      151820739974994653289081927588468 := by
  rw [show (512 : ℕ) = 384 + 128 from rfl, Finset.sum_range_add, through514]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row515]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check516 :
    refinedCubicEnergyDiff 516 66177 128 (refinedSplineSample 66305) =
      36783743412682543119510992334672 := by
  decide_cbv

private theorem row516 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (66177 + j) ^ 2 +
          refinedSplineSample (66177 + j) * refinedSplineSample (66177 + j + 1))) =
      36783743412682543119510992334672 :=
  ((refined_cubic_energy_diff_eq 516 66177 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check516

private theorem through516 :
    (∑ j ∈ Finset.range 640,
        (2 * refinedSplineSample (65665 + j) ^ 2 +
          refinedSplineSample (65665 + j) * refinedSplineSample (65665 + j + 1))) =
      188604483387677196408592919923140 := by
  rw [show (640 : ℕ) = 512 + 128 from rfl, Finset.sum_range_add, through515]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row516]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check517 :
    refinedCubicEnergyDiff 517 66305 256 (refinedSplineSample 66561) =
      72202789230929485136903215068439 := by
  decide_cbv

private theorem row517 :
    (∑ j ∈ Finset.range 256,
        (2 * refinedSplineSample (66305 + j) ^ 2 +
          refinedSplineSample (66305 + j) * refinedSplineSample (66305 + j + 1))) =
      72202789230929485136903215068439 :=
  ((refined_cubic_energy_diff_eq 517 66305 256 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check517

private theorem through517 :
    (∑ j ∈ Finset.range 896,
        (2 * refinedSplineSample (65665 + j) ^ 2 +
          refinedSplineSample (65665 + j) * refinedSplineSample (65665 + j + 1))) =
      260807272618606681545496134991579 := by
  rw [show (896 : ℕ) = 640 + 256 from rfl, Finset.sum_range_add, through516]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row517]
  rfl

public section

/-- Exact energy of the cubic cells in the specified consecutive block. -/
theorem refined_cubic_certificate_512 :
    (∑ j ∈ Finset.range 896,
        (2 * refinedSplineSample (65665 + j) ^ 2 +
          refinedSplineSample (65665 + j) * refinedSplineSample (65665 + j + 1))) =
      260807272618606681545496134991579 :=
  through517

end

end PseudoPrime.PrimeTestBounds.MillerRabin.NormCert
