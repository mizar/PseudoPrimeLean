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
private theorem check208 :
    refinedCubicEnergyDiff 208 26753 128 (refinedSplineSample 26881) =
      76404225864877201005219471625157 := by
  decide_cbv

private theorem row208 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (26753 + j) ^ 2 +
          refinedSplineSample (26753 + j) * refinedSplineSample (26753 + j + 1))) =
      76404225864877201005219471625157 :=
  ((refined_cubic_energy_diff_eq 208 26753 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check208

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check209 :
    refinedCubicEnergyDiff 209 26881 128 (refinedSplineSample 27009) =
      79963753150522722218927502625481 := by
  decide_cbv

private theorem row209 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (26881 + j) ^ 2 +
          refinedSplineSample (26881 + j) * refinedSplineSample (26881 + j + 1))) =
      79963753150522722218927502625481 :=
  ((refined_cubic_energy_diff_eq 209 26881 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check209

private theorem through209 :
    (∑ j ∈ Finset.range 256,
        (2 * refinedSplineSample (26753 + j) ^ 2 +
          refinedSplineSample (26753 + j) * refinedSplineSample (26753 + j + 1))) =
      156367979015399923224146974250638 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, Finset.sum_range_add, row208]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row209]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check210 :
    refinedCubicEnergyDiff 210 27009 128 (refinedSplineSample 27137) =
      83569991390409548073403625393864 := by
  decide_cbv

private theorem row210 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (27009 + j) ^ 2 +
          refinedSplineSample (27009 + j) * refinedSplineSample (27009 + j + 1))) =
      83569991390409548073403625393864 :=
  ((refined_cubic_energy_diff_eq 210 27009 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check210

private theorem through210 :
    (∑ j ∈ Finset.range 384,
        (2 * refinedSplineSample (26753 + j) ^ 2 +
          refinedSplineSample (26753 + j) * refinedSplineSample (26753 + j + 1))) =
      239937970405809471297550599644502 := by
  rw [show (384 : ℕ) = 256 + 128 from rfl, Finset.sum_range_add, through209]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row210]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check211 :
    refinedCubicEnergyDiff 211 27137 128 (refinedSplineSample 27265) =
      87221518261636226653143770236141 := by
  decide_cbv

private theorem row211 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (27137 + j) ^ 2 +
          refinedSplineSample (27137 + j) * refinedSplineSample (27137 + j + 1))) =
      87221518261636226653143770236141 :=
  ((refined_cubic_energy_diff_eq 211 27137 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check211

private theorem through211 :
    (∑ j ∈ Finset.range 512,
        (2 * refinedSplineSample (26753 + j) ^ 2 +
          refinedSplineSample (26753 + j) * refinedSplineSample (26753 + j + 1))) =
      327159488667445697950694369880643 := by
  rw [show (512 : ℕ) = 384 + 128 from rfl, Finset.sum_range_add, through210]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row211]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check212 :
    refinedCubicEnergyDiff 212 27265 128 (refinedSplineSample 27393) =
      90917180589829111791908936585258 := by
  decide_cbv

private theorem row212 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (27265 + j) ^ 2 +
          refinedSplineSample (27265 + j) * refinedSplineSample (27265 + j + 1))) =
      90917180589829111791908936585258 :=
  ((refined_cubic_energy_diff_eq 212 27265 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check212

private theorem through212 :
    (∑ j ∈ Finset.range 640,
        (2 * refinedSplineSample (26753 + j) ^ 2 +
          refinedSplineSample (26753 + j) * refinedSplineSample (26753 + j + 1))) =
      418076669257274809742603306465901 := by
  rw [show (640 : ℕ) = 512 + 128 from rfl, Finset.sum_range_add, through211]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row212]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check213 :
    refinedCubicEnergyDiff 213 27393 128 (refinedSplineSample 27521) =
      94655897814165687364727208738707 := by
  decide_cbv

private theorem row213 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (27393 + j) ^ 2 +
          refinedSplineSample (27393 + j) * refinedSplineSample (27393 + j + 1))) =
      94655897814165687364727208738707 :=
  ((refined_cubic_energy_diff_eq 213 27393 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check213

private theorem through213 :
    (∑ j ∈ Finset.range 768,
        (2 * refinedSplineSample (26753 + j) ^ 2 +
          refinedSplineSample (26753 + j) * refinedSplineSample (26753 + j + 1))) =
      512732567071440497107330515204608 := by
  rw [show (768 : ℕ) = 640 + 128 from rfl, Finset.sum_range_add, through212]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row213]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check214 :
    refinedCubicEnergyDiff 214 27521 128 (refinedSplineSample 27649) =
      98436655904665348610581509439341 := by
  decide_cbv

private theorem row214 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (27521 + j) ^ 2 +
          refinedSplineSample (27521 + j) * refinedSplineSample (27521 + j + 1))) =
      98436655904665348610581509439341 :=
  ((refined_cubic_energy_diff_eq 214 27521 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check214

private theorem through214 :
    (∑ j ∈ Finset.range 896,
        (2 * refinedSplineSample (26753 + j) ^ 2 +
          refinedSplineSample (26753 + j) * refinedSplineSample (26753 + j + 1))) =
      611169222976105845717912024643949 := by
  rw [show (896 : ℕ) = 768 + 128 from rfl, Finset.sum_range_add, through213]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row214]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check215 :
    refinedCubicEnergyDiff 215 27649 128 (refinedSplineSample 27777) =
      102258511362272052148351912182910 := by
  decide_cbv

private theorem row215 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (27649 + j) ^ 2 +
          refinedSplineSample (27649 + j) * refinedSplineSample (27649 + j + 1))) =
      102258511362272052148351912182910 :=
  ((refined_cubic_energy_diff_eq 215 27649 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check215

private theorem through215 :
    (∑ j ∈ Finset.range 1024,
        (2 * refinedSplineSample (26753 + j) ^ 2 +
          refinedSplineSample (26753 + j) * refinedSplineSample (26753 + j + 1))) =
      713427734338377897866263936826859 := by
  rw [show (1024 : ℕ) = 896 + 128 from rfl, Finset.sum_range_add, through214]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row215]
  rfl

public section

/-- Exact energy of the cubic cells in the specified consecutive block. -/
theorem refined_cubic_certificate_208 :
    (∑ j ∈ Finset.range 1024,
        (2 * refinedSplineSample (26753 + j) ^ 2 +
          refinedSplineSample (26753 + j) * refinedSplineSample (26753 + j + 1))) =
      713427734338377897866263936826859 :=
  through215

end

end PseudoPrime.PrimeTestBounds.MillerRabin.NormCert
