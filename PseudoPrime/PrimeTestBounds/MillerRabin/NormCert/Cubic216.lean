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
private theorem check216 :
    refinedCubicEnergyDiff 216 27777 128 (refinedSplineSample 27905) =
      106120528636784876981963636373711 := by
  decide_cbv

private theorem row216 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (27777 + j) ^ 2 +
          refinedSplineSample (27777 + j) * refinedSplineSample (27777 + j + 1))) =
      106120528636784876981963636373711 :=
  ((refined_cubic_energy_diff_eq 216 27777 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check216

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check217 :
    refinedCubicEnergyDiff 217 27905 128 (refinedSplineSample 28033) =
      110021814195258658106565302528991 := by
  decide_cbv

private theorem row217 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (27905 + j) ^ 2 +
          refinedSplineSample (27905 + j) * refinedSplineSample (27905 + j + 1))) =
      110021814195258658106565302528991 :=
  ((refined_cubic_energy_diff_eq 217 27905 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check217

private theorem through217 :
    (∑ j ∈ Finset.range 256,
        (2 * refinedSplineSample (27777 + j) ^ 2 +
          refinedSplineSample (27777 + j) * refinedSplineSample (27777 + j + 1))) =
      216142342832043535088528938902702 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, Finset.sum_range_add, row216]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row217]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check218 :
    refinedCubicEnergyDiff 218 28033 128 (refinedSplineSample 28161) =
      113961492382554024606824915695011 := by
  decide_cbv

private theorem row218 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (28033 + j) ^ 2 +
          refinedSplineSample (28033 + j) * refinedSplineSample (28033 + j + 1))) =
      113961492382554024606824915695011 :=
  ((refined_cubic_energy_diff_eq 218 28033 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check218

private theorem through218 :
    (∑ j ∈ Finset.range 384,
        (2 * refinedSplineSample (27777 + j) ^ 2 +
          refinedSplineSample (27777 + j) * refinedSplineSample (27777 + j + 1))) =
      330103835214597559695353854597713 := by
  rw [show (384 : ℕ) = 256 + 128 from rfl, Finset.sum_range_add, through217]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row218]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check219 :
    refinedCubicEnergyDiff 219 28161 128 (refinedSplineSample 28289) =
      117938685048842650425196055700944 := by
  decide_cbv

private theorem row219 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (28161 + j) ^ 2 +
          refinedSplineSample (28161 + j) * refinedSplineSample (28161 + j + 1))) =
      117938685048842650425196055700944 :=
  ((refined_cubic_energy_diff_eq 219 28161 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check219

private theorem through219 :
    (∑ j ∈ Finset.range 512,
        (2 * refinedSplineSample (27777 + j) ^ 2 +
          refinedSplineSample (27777 + j) * refinedSplineSample (27777 + j + 1))) =
      448042520263440210120549910298657 := by
  rw [show (512 : ℕ) = 384 + 128 from rfl, Finset.sum_range_add, through218]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row219]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check220 :
    refinedCubicEnergyDiff 220 28289 128 (refinedSplineSample 28417) =
      121952497961557439991837231556947 := by
  decide_cbv

private theorem row220 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (28289 + j) ^ 2 +
          refinedSplineSample (28289 + j) * refinedSplineSample (28289 + j + 1))) =
      121952497961557439991837231556947 :=
  ((refined_cubic_energy_diff_eq 220 28289 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check220

private theorem through220 :
    (∑ j ∈ Finset.range 640,
        (2 * refinedSplineSample (27777 + j) ^ 2 +
          refinedSplineSample (27777 + j) * refinedSplineSample (27777 + j + 1))) =
      569995018224997650112387141855604 := by
  rw [show (640 : ℕ) = 512 + 128 from rfl, Finset.sum_range_add, through219]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row220]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check221 :
    refinedCubicEnergyDiff 221 28417 128 (refinedSplineSample 28545) =
      126001976431390975230438422660558 := by
  decide_cbv

private theorem row221 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (28417 + j) ^ 2 +
          refinedSplineSample (28417 + j) * refinedSplineSample (28417 + j + 1))) =
      126001976431390975230438422660558 :=
  ((refined_cubic_energy_diff_eq 221 28417 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check221

private theorem through221 :
    (∑ j ∈ Finset.range 768,
        (2 * refinedSplineSample (27777 + j) ^ 2 +
          refinedSplineSample (27777 + j) * refinedSplineSample (27777 + j + 1))) =
      695996994656388625342825564516162 := by
  rw [show (768 : ℕ) = 640 + 128 from rfl, Finset.sum_range_add, through220]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row221]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check222 :
    refinedCubicEnergyDiff 222 28545 128 (refinedSplineSample 28673) =
      130086052368675837604437426622334 := by
  decide_cbv

private theorem row222 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (28545 + j) ^ 2 +
          refinedSplineSample (28545 + j) * refinedSplineSample (28545 + j + 1))) =
      130086052368675837604437426622334 :=
  ((refined_cubic_energy_diff_eq 222 28545 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check222

private theorem through222 :
    (∑ j ∈ Finset.range 896,
        (2 * refinedSplineSample (27777 + j) ^ 2 +
          refinedSplineSample (27777 + j) * refinedSplineSample (27777 + j + 1))) =
      826083047025064462947262991138496 := by
  rw [show (896 : ℕ) = 768 + 128 from rfl, Finset.sum_range_add, through221]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row222]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check223 :
    refinedCubicEnergyDiff 223 28673 128 (refinedSplineSample 28801) =
      134203517339464871530478111974372 := by
  decide_cbv

private theorem row223 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (28673 + j) ^ 2 +
          refinedSplineSample (28673 + j) * refinedSplineSample (28673 + j + 1))) =
      134203517339464871530478111974372 :=
  ((refined_cubic_energy_diff_eq 223 28673 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check223

private theorem through223 :
    (∑ j ∈ Finset.range 1024,
        (2 * refinedSplineSample (27777 + j) ^ 2 +
          refinedSplineSample (27777 + j) * refinedSplineSample (27777 + j + 1))) =
      960286564364529334477741103112868 := by
  rw [show (1024 : ℕ) = 896 + 128 from rfl, Finset.sum_range_add, through222]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row223]
  rfl

public section

/-- Exact energy of the cubic cells in the specified consecutive block. -/
theorem refined_cubic_certificate_216 :
    (∑ j ∈ Finset.range 1024,
        (2 * refinedSplineSample (27777 + j) ^ 2 +
          refinedSplineSample (27777 + j) * refinedSplineSample (27777 + j + 1))) =
      960286564364529334477741103112868 :=
  through223

end

end PseudoPrime.PrimeTestBounds.MillerRabin.NormCert
