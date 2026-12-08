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
private theorem check80 :
    refinedCubicEnergyDiff 80 10369 128 (refinedSplineSample 10497) = 340759517430612845718539 := by
  decide_cbv

private theorem row80 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (10369 + j) ^ 2 +
          refinedSplineSample (10369 + j) * refinedSplineSample (10369 + j + 1))) =
      340759517430612845718539 :=
  ((refined_cubic_energy_diff_eq 80 10369 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check80

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check81 :
    refinedCubicEnergyDiff 81 10497 128 (refinedSplineSample 10625) = 232257902583297035182814 := by
  decide_cbv

private theorem row81 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (10497 + j) ^ 2 +
          refinedSplineSample (10497 + j) * refinedSplineSample (10497 + j + 1))) =
      232257902583297035182814 :=
  ((refined_cubic_energy_diff_eq 81 10497 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check81

private theorem through81 :
    (∑ j ∈ Finset.range 256,
        (2 * refinedSplineSample (10369 + j) ^ 2 +
          refinedSplineSample (10369 + j) * refinedSplineSample (10369 + j + 1))) =
      573017420013909880901353 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, Finset.sum_range_add, row80]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row81]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check82 :
    refinedCubicEnergyDiff 82 10625 128 (refinedSplineSample 10753) = 140278968111787631330348 := by
  decide_cbv

private theorem row82 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (10625 + j) ^ 2 +
          refinedSplineSample (10625 + j) * refinedSplineSample (10625 + j + 1))) =
      140278968111787631330348 :=
  ((refined_cubic_energy_diff_eq 82 10625 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check82

private theorem through82 :
    (∑ j ∈ Finset.range 384,
        (2 * refinedSplineSample (10369 + j) ^ 2 +
          refinedSplineSample (10369 + j) * refinedSplineSample (10369 + j + 1))) =
      713296388125697512231701 := by
  rw [show (384 : ℕ) = 256 + 128 from rfl, Finset.sum_range_add, through81]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row82]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check83 :
    refinedCubicEnergyDiff 83 10753 128 (refinedSplineSample 10881) = 77079207693446786274193 := by
  decide_cbv

private theorem row83 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (10753 + j) ^ 2 +
          refinedSplineSample (10753 + j) * refinedSplineSample (10753 + j + 1))) =
      77079207693446786274193 :=
  ((refined_cubic_energy_diff_eq 83 10753 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check83

private theorem through83 :
    (∑ j ∈ Finset.range 512,
        (2 * refinedSplineSample (10369 + j) ^ 2 +
          refinedSplineSample (10369 + j) * refinedSplineSample (10369 + j + 1))) =
      790375595819144298505894 := by
  rw [show (512 : ℕ) = 384 + 128 from rfl, Finset.sum_range_add, through82]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row83]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check84 :
    refinedCubicEnergyDiff 84 10881 128 (refinedSplineSample 11009) = 44291477559601767862397 := by
  decide_cbv

private theorem row84 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (10881 + j) ^ 2 +
          refinedSplineSample (10881 + j) * refinedSplineSample (10881 + j + 1))) =
      44291477559601767862397 :=
  ((refined_cubic_energy_diff_eq 84 10881 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check84

private theorem through84 :
    (∑ j ∈ Finset.range 640,
        (2 * refinedSplineSample (10369 + j) ^ 2 +
          refinedSplineSample (10369 + j) * refinedSplineSample (10369 + j + 1))) =
      834667073378746066368291 := by
  rw [show (640 : ℕ) = 512 + 128 from rfl, Finset.sum_range_add, through83]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row84]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check85 :
    refinedCubicEnergyDiff 85 11009 128 (refinedSplineSample 11137) = 36377635479429065792042 := by
  decide_cbv

private theorem row85 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (11009 + j) ^ 2 +
          refinedSplineSample (11009 + j) * refinedSplineSample (11009 + j + 1))) =
      36377635479429065792042 :=
  ((refined_cubic_energy_diff_eq 85 11009 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check85

private theorem through85 :
    (∑ j ∈ Finset.range 768,
        (2 * refinedSplineSample (10369 + j) ^ 2 +
          refinedSplineSample (10369 + j) * refinedSplineSample (10369 + j + 1))) =
      871044708858175132160333 := by
  rw [show (768 : ℕ) = 640 + 128 from rfl, Finset.sum_range_add, through84]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row85]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check86 :
    refinedCubicEnergyDiff 86 11137 128 (refinedSplineSample 11265) = 55530703787775651405333 := by
  decide_cbv

private theorem row86 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (11137 + j) ^ 2 +
          refinedSplineSample (11137 + j) * refinedSplineSample (11137 + j + 1))) =
      55530703787775651405333 :=
  ((refined_cubic_energy_diff_eq 86 11137 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check86

private theorem through86 :
    (∑ j ∈ Finset.range 896,
        (2 * refinedSplineSample (10369 + j) ^ 2 +
          refinedSplineSample (10369 + j) * refinedSplineSample (10369 + j + 1))) =
      926575412645950783565666 := by
  rw [show (896 : ℕ) = 768 + 128 from rfl, Finset.sum_range_add, through85]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row86]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check87 :
    refinedCubicEnergyDiff 87 11265 128 (refinedSplineSample 11393) = 126247794223173002518702 := by
  decide_cbv

private theorem row87 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (11265 + j) ^ 2 +
          refinedSplineSample (11265 + j) * refinedSplineSample (11265 + j + 1))) =
      126247794223173002518702 :=
  ((refined_cubic_energy_diff_eq 87 11265 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check87

private theorem through87 :
    (∑ j ∈ Finset.range 1024,
        (2 * refinedSplineSample (10369 + j) ^ 2 +
          refinedSplineSample (10369 + j) * refinedSplineSample (10369 + j + 1))) =
      1052823206869123786084368 := by
  rw [show (1024 : ℕ) = 896 + 128 from rfl, Finset.sum_range_add, through86]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row87]
  rfl

public section

/-- Exact energy of the cubic cells in the specified consecutive block. -/
theorem refined_cubic_certificate_80 :
    (∑ j ∈ Finset.range 1024,
        (2 * refinedSplineSample (10369 + j) ^ 2 +
          refinedSplineSample (10369 + j) * refinedSplineSample (10369 + j + 1))) =
      1052823206869123786084368 :=
  through87

end

end PseudoPrime.PrimeTestBounds.MillerRabin.NormCert
