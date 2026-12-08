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
private theorem check320 :
    refinedCubicEnergyDiff 320 41089 128 (refinedSplineSample 41217) =
      373479085286575931343745325572112 := by
  decide_cbv

private theorem row320 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (41089 + j) ^ 2 +
          refinedSplineSample (41089 + j) * refinedSplineSample (41089 + j + 1))) =
      373479085286575931343745325572112 :=
  ((refined_cubic_energy_diff_eq 320 41089 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check320

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check321 :
    refinedCubicEnergyDiff 321 41217 128 (refinedSplineSample 41345) =
      371974106153888962216466764931138 := by
  decide_cbv

private theorem row321 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (41217 + j) ^ 2 +
          refinedSplineSample (41217 + j) * refinedSplineSample (41217 + j + 1))) =
      371974106153888962216466764931138 :=
  ((refined_cubic_energy_diff_eq 321 41217 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check321

private theorem through321 :
    (∑ j ∈ Finset.range 256,
        (2 * refinedSplineSample (41089 + j) ^ 2 +
          refinedSplineSample (41089 + j) * refinedSplineSample (41089 + j + 1))) =
      745453191440464893560212090503250 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, Finset.sum_range_add, row320]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row321]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check322 :
    refinedCubicEnergyDiff 322 41345 128 (refinedSplineSample 41473) =
      370370248081904745551935425521276 := by
  decide_cbv

private theorem row322 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (41345 + j) ^ 2 +
          refinedSplineSample (41345 + j) * refinedSplineSample (41345 + j + 1))) =
      370370248081904745551935425521276 :=
  ((refined_cubic_energy_diff_eq 322 41345 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check322

private theorem through322 :
    (∑ j ∈ Finset.range 384,
        (2 * refinedSplineSample (41089 + j) ^ 2 +
          refinedSplineSample (41089 + j) * refinedSplineSample (41089 + j + 1))) =
      1115823439522369639112147516024526 := by
  rw [show (384 : ℕ) = 256 + 128 from rfl, Finset.sum_range_add, through321]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row322]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check323 :
    refinedCubicEnergyDiff 323 41473 128 (refinedSplineSample 41601) =
      368668337361587907734723707802210 := by
  decide_cbv

private theorem row323 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (41473 + j) ^ 2 +
          refinedSplineSample (41473 + j) * refinedSplineSample (41473 + j + 1))) =
      368668337361587907734723707802210 :=
  ((refined_cubic_energy_diff_eq 323 41473 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check323

private theorem through323 :
    (∑ j ∈ Finset.range 512,
        (2 * refinedSplineSample (41089 + j) ^ 2 +
          refinedSplineSample (41089 + j) * refinedSplineSample (41089 + j + 1))) =
      1484491776883957546846871223826736 := by
  rw [show (512 : ℕ) = 384 + 128 from rfl, Finset.sum_range_add, through322]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row323]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check324 :
    refinedCubicEnergyDiff 324 41601 128 (refinedSplineSample 41729) =
      366869337660632536102780487891663 := by
  decide_cbv

private theorem row324 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (41601 + j) ^ 2 +
          refinedSplineSample (41601 + j) * refinedSplineSample (41601 + j + 1))) =
      366869337660632536102780487891663 :=
  ((refined_cubic_energy_diff_eq 324 41601 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check324

private theorem through324 :
    (∑ j ∈ Finset.range 640,
        (2 * refinedSplineSample (41089 + j) ^ 2 +
          refinedSplineSample (41089 + j) * refinedSplineSample (41089 + j + 1))) =
      1851361114544590082949651711718399 := by
  rw [show (640 : ℕ) = 512 + 128 from rfl, Finset.sum_range_add, through323]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row324]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check325 :
    refinedCubicEnergyDiff 325 41729 128 (refinedSplineSample 41857) =
      364974387644077783815485748093355 := by
  decide_cbv

private theorem row325 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (41729 + j) ^ 2 +
          refinedSplineSample (41729 + j) * refinedSplineSample (41729 + j + 1))) =
      364974387644077783815485748093355 :=
  ((refined_cubic_energy_diff_eq 325 41729 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check325

private theorem through325 :
    (∑ j ∈ Finset.range 768,
        (2 * refinedSplineSample (41089 + j) ^ 2 +
          refinedSplineSample (41089 + j) * refinedSplineSample (41089 + j + 1))) =
      2216335502188667866765137459811754 := by
  rw [show (768 : ℕ) = 640 + 128 from rfl, Finset.sum_range_add, through324]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row325]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check326 :
    refinedCubicEnergyDiff 326 41857 128 (refinedSplineSample 41985) =
      362984810954705207672278862586902 := by
  decide_cbv

private theorem row326 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (41857 + j) ^ 2 +
          refinedSplineSample (41857 + j) * refinedSplineSample (41857 + j + 1))) =
      362984810954705207672278862586902 :=
  ((refined_cubic_energy_diff_eq 326 41857 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check326

private theorem through326 :
    (∑ j ∈ Finset.range 896,
        (2 * refinedSplineSample (41089 + j) ^ 2 +
          refinedSplineSample (41089 + j) * refinedSplineSample (41089 + j + 1))) =
      2579320313143373074437416322398656 := by
  rw [show (896 : ℕ) = 768 + 128 from rfl, Finset.sum_range_add, through325]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row326]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check327 :
    refinedCubicEnergyDiff 327 41985 128 (refinedSplineSample 42113) =
      360902123205090354613523595143965 := by
  decide_cbv

private theorem row327 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (41985 + j) ^ 2 +
          refinedSplineSample (41985 + j) * refinedSplineSample (41985 + j + 1))) =
      360902123205090354613523595143965 :=
  ((refined_cubic_energy_diff_eq 327 41985 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check327

private theorem through327 :
    (∑ j ∈ Finset.range 1024,
        (2 * refinedSplineSample (41089 + j) ^ 2 +
          refinedSplineSample (41089 + j) * refinedSplineSample (41089 + j + 1))) =
      2940222436348463429050939917542621 := by
  rw [show (1024 : ℕ) = 896 + 128 from rfl, Finset.sum_range_add, through326]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row327]
  rfl

public section

/-- Exact energy of the cubic cells in the specified consecutive block. -/
theorem refined_cubic_certificate_320 :
    (∑ j ∈ Finset.range 1024,
        (2 * refinedSplineSample (41089 + j) ^ 2 +
          refinedSplineSample (41089 + j) * refinedSplineSample (41089 + j + 1))) =
      2940222436348463429050939917542621 :=
  through327

end

end PseudoPrime.PrimeTestBounds.MillerRabin.NormCert
