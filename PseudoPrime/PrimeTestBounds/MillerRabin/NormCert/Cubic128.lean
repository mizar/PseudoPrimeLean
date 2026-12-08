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
private theorem check128 :
    refinedCubicEnergyDiff 128 16513 128 (refinedSplineSample 16641) =
      2542450011360773875399574865 := by
  decide_cbv

private theorem row128 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (16513 + j) ^ 2 +
          refinedSplineSample (16513 + j) * refinedSplineSample (16513 + j + 1))) =
      2542450011360773875399574865 :=
  ((refined_cubic_energy_diff_eq 128 16513 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check128

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check129 :
    refinedCubicEnergyDiff 129 16641 128 (refinedSplineSample 16769) =
      2201351373277680364400100369 := by
  decide_cbv

private theorem row129 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (16641 + j) ^ 2 +
          refinedSplineSample (16641 + j) * refinedSplineSample (16641 + j + 1))) =
      2201351373277680364400100369 :=
  ((refined_cubic_energy_diff_eq 129 16641 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check129

private theorem through129 :
    (∑ j ∈ Finset.range 256,
        (2 * refinedSplineSample (16513 + j) ^ 2 +
          refinedSplineSample (16513 + j) * refinedSplineSample (16513 + j + 1))) =
      4743801384638454239799675234 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, Finset.sum_range_add, row128]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row129]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check130 :
    refinedCubicEnergyDiff 130 16769 128 (refinedSplineSample 16897) =
      1729512432179762474384505350 := by
  decide_cbv

private theorem row130 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (16769 + j) ^ 2 +
          refinedSplineSample (16769 + j) * refinedSplineSample (16769 + j + 1))) =
      1729512432179762474384505350 :=
  ((refined_cubic_energy_diff_eq 130 16769 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check130

private theorem through130 :
    (∑ j ∈ Finset.range 384,
        (2 * refinedSplineSample (16513 + j) ^ 2 +
          refinedSplineSample (16513 + j) * refinedSplineSample (16513 + j + 1))) =
      6473313816818216714184180584 := by
  rw [show (384 : ℕ) = 256 + 128 from rfl, Finset.sum_range_add, through129]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row130]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check131 :
    refinedCubicEnergyDiff 131 16897 128 (refinedSplineSample 17025) =
      1181936281360819571327593660 := by
  decide_cbv

private theorem row131 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (16897 + j) ^ 2 +
          refinedSplineSample (16897 + j) * refinedSplineSample (16897 + j + 1))) =
      1181936281360819571327593660 :=
  ((refined_cubic_energy_diff_eq 131 16897 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check131

private theorem through131 :
    (∑ j ∈ Finset.range 512,
        (2 * refinedSplineSample (16513 + j) ^ 2 +
          refinedSplineSample (16513 + j) * refinedSplineSample (16513 + j + 1))) =
      7655250098179036285511774244 := by
  rw [show (512 : ℕ) = 384 + 128 from rfl, Finset.sum_range_add, through130]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row131]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check132 :
    refinedCubicEnergyDiff 132 17025 128 (refinedSplineSample 17153) =
      641005729595847158304042745 := by
  decide_cbv

private theorem row132 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (17025 + j) ^ 2 +
          refinedSplineSample (17025 + j) * refinedSplineSample (17025 + j + 1))) =
      641005729595847158304042745 :=
  ((refined_cubic_energy_diff_eq 132 17025 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check132

private theorem through132 :
    (∑ j ∈ Finset.range 640,
        (2 * refinedSplineSample (16513 + j) ^ 2 +
          refinedSplineSample (16513 + j) * refinedSplineSample (16513 + j + 1))) =
      8296255827774883443815816989 := by
  rw [show (640 : ℕ) = 512 + 128 from rfl, Finset.sum_range_add, through131]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row132]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check133 :
    refinedCubicEnergyDiff 133 17153 128 (refinedSplineSample 17281) =
      211357844262097530036361215 := by
  decide_cbv

private theorem row133 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (17153 + j) ^ 2 +
          refinedSplineSample (17153 + j) * refinedSplineSample (17153 + j + 1))) =
      211357844262097530036361215 :=
  ((refined_cubic_energy_diff_eq 133 17153 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check133

private theorem through133 :
    (∑ j ∈ Finset.range 768,
        (2 * refinedSplineSample (16513 + j) ^ 2 +
          refinedSplineSample (16513 + j) * refinedSplineSample (16513 + j + 1))) =
      8507613672036980973852178204 := by
  rw [show (768 : ℕ) = 640 + 128 from rfl, Finset.sum_range_add, through132]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row133]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check134 :
    refinedCubicEnergyDiff 134 17281 128 (refinedSplineSample 17409) =
      17326456902414006164927388 := by
  decide_cbv

private theorem row134 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (17281 + j) ^ 2 +
          refinedSplineSample (17281 + j) * refinedSplineSample (17281 + j + 1))) =
      17326456902414006164927388 :=
  ((refined_cubic_energy_diff_eq 134 17281 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check134

private theorem through134 :
    (∑ j ∈ Finset.range 896,
        (2 * refinedSplineSample (16513 + j) ^ 2 +
          refinedSplineSample (16513 + j) * refinedSplineSample (16513 + j + 1))) =
      8524940128939394980017105592 := by
  rw [show (896 : ℕ) = 768 + 128 from rfl, Finset.sum_range_add, through133]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row134]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check135 :
    refinedCubicEnergyDiff 135 17409 128 (refinedSplineSample 17537) =
      196125305757127451116164964 := by
  decide_cbv

private theorem row135 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (17409 + j) ^ 2 +
          refinedSplineSample (17409 + j) * refinedSplineSample (17409 + j + 1))) =
      196125305757127451116164964 :=
  ((refined_cubic_energy_diff_eq 135 17409 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check135

private theorem through135 :
    (∑ j ∈ Finset.range 1024,
        (2 * refinedSplineSample (16513 + j) ^ 2 +
          refinedSplineSample (16513 + j) * refinedSplineSample (16513 + j + 1))) =
      8721065434696522431133270556 := by
  rw [show (1024 : ℕ) = 896 + 128 from rfl, Finset.sum_range_add, through134]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row135]
  rfl

public section

/-- Exact energy of the cubic cells in the specified consecutive block. -/
theorem refined_cubic_certificate_128 :
    (∑ j ∈ Finset.range 1024,
        (2 * refinedSplineSample (16513 + j) ^ 2 +
          refinedSplineSample (16513 + j) * refinedSplineSample (16513 + j + 1))) =
      8721065434696522431133270556 :=
  through135

end

end PseudoPrime.PrimeTestBounds.MillerRabin.NormCert
