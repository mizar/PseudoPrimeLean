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
private theorem check440 :
    refinedCubicEnergyDiff 440 56449 128 (refinedSplineSample 56577) =
      95111197549582836708441777516916 := by
  decide_cbv

private theorem row440 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (56449 + j) ^ 2 +
          refinedSplineSample (56449 + j) * refinedSplineSample (56449 + j + 1))) =
      95111197549582836708441777516916 :=
  ((refined_cubic_energy_diff_eq 440 56449 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check440

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check441 :
    refinedCubicEnergyDiff 441 56577 128 (refinedSplineSample 56705) =
      93929883750533966066905848774119 := by
  decide_cbv

private theorem row441 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (56577 + j) ^ 2 +
          refinedSplineSample (56577 + j) * refinedSplineSample (56577 + j + 1))) =
      93929883750533966066905848774119 :=
  ((refined_cubic_energy_diff_eq 441 56577 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check441

private theorem through441 :
    (∑ j ∈ Finset.range 256,
        (2 * refinedSplineSample (56449 + j) ^ 2 +
          refinedSplineSample (56449 + j) * refinedSplineSample (56449 + j + 1))) =
      189041081300116802775347626291035 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, Finset.sum_range_add, row440]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row441]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check442 :
    refinedCubicEnergyDiff 442 56705 128 (refinedSplineSample 56833) =
      92763226635622219144102924774236 := by
  decide_cbv

private theorem row442 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (56705 + j) ^ 2 +
          refinedSplineSample (56705 + j) * refinedSplineSample (56705 + j + 1))) =
      92763226635622219144102924774236 :=
  ((refined_cubic_energy_diff_eq 442 56705 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check442

private theorem through442 :
    (∑ j ∈ Finset.range 384,
        (2 * refinedSplineSample (56449 + j) ^ 2 +
          refinedSplineSample (56449 + j) * refinedSplineSample (56449 + j + 1))) =
      281804307935739021919450551065271 := by
  rw [show (384 : ℕ) = 256 + 128 from rfl, Finset.sum_range_add, through441]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row442]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check443 :
    refinedCubicEnergyDiff 443 56833 128 (refinedSplineSample 56961) =
      91611039643785869362583080260192 := by
  decide_cbv

private theorem row443 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (56833 + j) ^ 2 +
          refinedSplineSample (56833 + j) * refinedSplineSample (56833 + j + 1))) =
      91611039643785869362583080260192 :=
  ((refined_cubic_energy_diff_eq 443 56833 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check443

private theorem through443 :
    (∑ j ∈ Finset.range 512,
        (2 * refinedSplineSample (56449 + j) ^ 2 +
          refinedSplineSample (56449 + j) * refinedSplineSample (56449 + j + 1))) =
      373415347579524891282033631325463 := by
  rw [show (512 : ℕ) = 384 + 128 from rfl, Finset.sum_range_add, through442]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row443]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check444 :
    refinedCubicEnergyDiff 444 56961 128 (refinedSplineSample 57089) =
      90473139741236012670307828490357 := by
  decide_cbv

private theorem row444 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (56961 + j) ^ 2 +
          refinedSplineSample (56961 + j) * refinedSplineSample (56961 + j + 1))) =
      90473139741236012670307828490357 :=
  ((refined_cubic_energy_diff_eq 444 56961 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check444

private theorem through444 :
    (∑ j ∈ Finset.range 640,
        (2 * refinedSplineSample (56449 + j) ^ 2 +
          refinedSplineSample (56449 + j) * refinedSplineSample (56449 + j + 1))) =
      463888487320760903952341459815820 := by
  rw [show (640 : ℕ) = 512 + 128 from rfl, Finset.sum_range_add, through443]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row444]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check445 :
    refinedCubicEnergyDiff 445 57089 128 (refinedSplineSample 57217) =
      89349337114826171014959171148154 := by
  decide_cbv

private theorem row445 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (57089 + j) ^ 2 +
          refinedSplineSample (57089 + j) * refinedSplineSample (57089 + j + 1))) =
      89349337114826171014959171148154 :=
  ((refined_cubic_energy_diff_eq 445 57089 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check445

private theorem through445 :
    (∑ j ∈ Finset.range 768,
        (2 * refinedSplineSample (56449 + j) ^ 2 +
          refinedSplineSample (56449 + j) * refinedSplineSample (56449 + j + 1))) =
      553237824435587074967300630963974 := by
  rw [show (768 : ℕ) = 640 + 128 from rfl, Finset.sum_range_add, through444]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row445]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check446 :
    refinedCubicEnergyDiff 446 57217 128 (refinedSplineSample 57345) =
      88239448672846742677267630636076 := by
  decide_cbv

private theorem row446 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (57217 + j) ^ 2 +
          refinedSplineSample (57217 + j) * refinedSplineSample (57217 + j + 1))) =
      88239448672846742677267630636076 :=
  ((refined_cubic_energy_diff_eq 446 57217 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check446

private theorem through446 :
    (∑ j ∈ Finset.range 896,
        (2 * refinedSplineSample (56449 + j) ^ 2 +
          refinedSplineSample (56449 + j) * refinedSplineSample (56449 + j + 1))) =
      641477273108433817644568261600050 := by
  rw [show (896 : ℕ) = 768 + 128 from rfl, Finset.sum_range_add, through445]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row446]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check447 :
    refinedCubicEnergyDiff 447 57345 128 (refinedSplineSample 57473) =
      87143313645088145018346815405070 := by
  decide_cbv

private theorem row447 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (57345 + j) ^ 2 +
          refinedSplineSample (57345 + j) * refinedSplineSample (57345 + j + 1))) =
      87143313645088145018346815405070 :=
  ((refined_cubic_energy_diff_eq 447 57345 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check447

private theorem through447 :
    (∑ j ∈ Finset.range 1024,
        (2 * refinedSplineSample (56449 + j) ^ 2 +
          refinedSplineSample (56449 + j) * refinedSplineSample (56449 + j + 1))) =
      728620586753521962662915077005120 := by
  rw [show (1024 : ℕ) = 896 + 128 from rfl, Finset.sum_range_add, through446]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row447]
  rfl

public section

/-- Exact energy of the cubic cells in the specified consecutive block. -/
theorem refined_cubic_certificate_440 :
    (∑ j ∈ Finset.range 1024,
        (2 * refinedSplineSample (56449 + j) ^ 2 +
          refinedSplineSample (56449 + j) * refinedSplineSample (56449 + j + 1))) =
      728620586753521962662915077005120 :=
  through447

end

end PseudoPrime.PrimeTestBounds.MillerRabin.NormCert
