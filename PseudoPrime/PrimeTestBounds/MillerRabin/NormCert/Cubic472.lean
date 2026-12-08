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
private theorem check472 :
    refinedCubicEnergyDiff 472 60545 128 (refinedSplineSample 60673) =
      63755627268568159502148746489307 := by
  decide_cbv

private theorem row472 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (60545 + j) ^ 2 +
          refinedSplineSample (60545 + j) * refinedSplineSample (60545 + j + 1))) =
      63755627268568159502148746489307 :=
  ((refined_cubic_energy_diff_eq 472 60545 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check472

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check473 :
    refinedCubicEnergyDiff 473 60673 128 (refinedSplineSample 60801) =
      62963646564820870725487379897504 := by
  decide_cbv

private theorem row473 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (60673 + j) ^ 2 +
          refinedSplineSample (60673 + j) * refinedSplineSample (60673 + j + 1))) =
      62963646564820870725487379897504 :=
  ((refined_cubic_energy_diff_eq 473 60673 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check473

private theorem through473 :
    (∑ j ∈ Finset.range 256,
        (2 * refinedSplineSample (60545 + j) ^ 2 +
          refinedSplineSample (60545 + j) * refinedSplineSample (60545 + j + 1))) =
      126719273833389030227636126386811 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, Finset.sum_range_add, row472]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row473]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check474 :
    refinedCubicEnergyDiff 474 60801 128 (refinedSplineSample 60929) =
      62181506329110989188506681186813 := by
  decide_cbv

private theorem row474 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (60801 + j) ^ 2 +
          refinedSplineSample (60801 + j) * refinedSplineSample (60801 + j + 1))) =
      62181506329110989188506681186813 :=
  ((refined_cubic_energy_diff_eq 474 60801 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check474

private theorem through474 :
    (∑ j ∈ Finset.range 384,
        (2 * refinedSplineSample (60545 + j) ^ 2 +
          refinedSplineSample (60545 + j) * refinedSplineSample (60545 + j + 1))) =
      188900780162500019416142807573624 := by
  rw [show (384 : ℕ) = 256 + 128 from rfl, Finset.sum_range_add, through473]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row474]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check475 :
    refinedCubicEnergyDiff 475 60929 128 (refinedSplineSample 61057) =
      61409083968677367709044603575057 := by
  decide_cbv

private theorem row475 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (60929 + j) ^ 2 +
          refinedSplineSample (60929 + j) * refinedSplineSample (60929 + j + 1))) =
      61409083968677367709044603575057 :=
  ((refined_cubic_energy_diff_eq 475 60929 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check475

private theorem through475 :
    (∑ j ∈ Finset.range 512,
        (2 * refinedSplineSample (60545 + j) ^ 2 +
          refinedSplineSample (60545 + j) * refinedSplineSample (60545 + j + 1))) =
      250309864131177387125187411148681 := by
  rw [show (512 : ℕ) = 384 + 128 from rfl, Finset.sum_range_add, through474]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row475]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check476 :
    refinedCubicEnergyDiff 476 61057 128 (refinedSplineSample 61185) =
      60646257969444345910397170825704 := by
  decide_cbv

private theorem row476 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (61057 + j) ^ 2 +
          refinedSplineSample (61057 + j) * refinedSplineSample (61057 + j + 1))) =
      60646257969444345910397170825704 :=
  ((refined_cubic_energy_diff_eq 476 61057 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check476

private theorem through476 :
    (∑ j ∈ Finset.range 640,
        (2 * refinedSplineSample (60545 + j) ^ 2 +
          refinedSplineSample (60545 + j) * refinedSplineSample (60545 + j + 1))) =
      310956122100621733035584581974385 := by
  rw [show (640 : ℕ) = 512 + 128 from rfl, Finset.sum_range_add, through475]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row476]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check477 :
    refinedCubicEnergyDiff 477 61185 128 (refinedSplineSample 61313) =
      59892907829116358663669823173224 := by
  decide_cbv

private theorem row477 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (61185 + j) ^ 2 +
          refinedSplineSample (61185 + j) * refinedSplineSample (61185 + j + 1))) =
      59892907829116358663669823173224 :=
  ((refined_cubic_energy_diff_eq 477 61185 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check477

private theorem through477 :
    (∑ j ∈ Finset.range 768,
        (2 * refinedSplineSample (60545 + j) ^ 2 +
          refinedSplineSample (60545 + j) * refinedSplineSample (60545 + j + 1))) =
      370849029929738091699254405147609 := by
  rw [show (768 : ℕ) = 640 + 128 from rfl, Finset.sum_range_add, through476]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row477]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check478 :
    refinedCubicEnergyDiff 478 61313 128 (refinedSplineSample 61441) =
      59148914547047692544192576964205 := by
  decide_cbv

private theorem row478 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (61313 + j) ^ 2 +
          refinedSplineSample (61313 + j) * refinedSplineSample (61313 + j + 1))) =
      59148914547047692544192576964205 :=
  ((refined_cubic_energy_diff_eq 478 61313 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check478

private theorem through478 :
    (∑ j ∈ Finset.range 896,
        (2 * refinedSplineSample (60545 + j) ^ 2 +
          refinedSplineSample (60545 + j) * refinedSplineSample (60545 + j + 1))) =
      429997944476785784243446982111814 := by
  rw [show (896 : ℕ) = 768 + 128 from rfl, Finset.sum_range_add, through477]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row478]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check479 :
    refinedCubicEnergyDiff 479 61441 128 (refinedSplineSample 61569) =
      58414161298519847746227206757983 := by
  decide_cbv

private theorem row479 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (61441 + j) ^ 2 +
          refinedSplineSample (61441 + j) * refinedSplineSample (61441 + j + 1))) =
      58414161298519847746227206757983 :=
  ((refined_cubic_energy_diff_eq 479 61441 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check479

private theorem through479 :
    (∑ j ∈ Finset.range 1024,
        (2 * refinedSplineSample (60545 + j) ^ 2 +
          refinedSplineSample (60545 + j) * refinedSplineSample (60545 + j + 1))) =
      488412105775305631989674188869797 := by
  rw [show (1024 : ℕ) = 896 + 128 from rfl, Finset.sum_range_add, through478]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row479]
  rfl

public section

/-- Exact energy of the cubic cells in the specified consecutive block. -/
theorem refined_cubic_certificate_472 :
    (∑ j ∈ Finset.range 1024,
        (2 * refinedSplineSample (60545 + j) ^ 2 +
          refinedSplineSample (60545 + j) * refinedSplineSample (60545 + j + 1))) =
      488412105775305631989674188869797 :=
  through479

end

end PseudoPrime.PrimeTestBounds.MillerRabin.NormCert
