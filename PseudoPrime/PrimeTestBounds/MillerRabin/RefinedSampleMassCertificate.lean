/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedMassFactorization
public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineMassHorner
public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedPackedPrefixWindow
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedMassFactorization
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineMassHorner
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedConvolutionWindow
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedPackedPrefixWindow
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineSamples
import all PseudoPrime.Analysis.IntegerIntervals
import Mathlib.Tactic.NormNum

/-! # Sample-weight certificates for the unmodified spline mass -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- An exact integer as a fixed-point interval at the mass scale. -/
private def massPoint (z : ℤ) : Analysis.IntegerInterval :=
  ⟨z * refinedMassScale, z * refinedMassScale⟩

/-- The two endpoints of an exact interval bound the same integer. -/
private theorem mass_point_contains (z : ℤ) :
    (massPoint z).Contains refinedMassScale (z : ℝ) := by
  have h : (refinedMassScale : ℝ) ≠ 0 := by norm_num only [refinedMassScale, Int.cast_pow,
    Int.cast_ofNat, ne_eq, pow_eq_zero_iff, OfNat.ofNat_ne_zero, false_and, not_false_eq_true]
  simp only [massPoint, Analysis.IntegerInterval.Contains, Int.cast_mul, mul_div_cancel_right₀ _ h,
    le_refl, and_self]

/-- Compute the fixed-point interval for the common weighted moment factor. -/
private def massBasisInterval : Analysis.IntegerInterval :=
  let x := refinedMassRatio
  let x2 := Analysis.roundedProduct refinedMassScale x x
  let x3 := Analysis.roundedProduct refinedMassScale x x2
  let a := Analysis.roundedProduct refinedMassScale refinedMassMomentA
    ((x3.add (x2.scale 4)).add x)
  let b := Analysis.roundedProduct refinedMassScale refinedMassMomentB
    ((x2.scale 4).add (x.scale 2))
  let c := Analysis.roundedProduct refinedMassScale refinedMassMomentC
    ((x2.scale 2).add (x.scale 4))
  let d := Analysis.roundedProduct refinedMassScale refinedMassMomentD
    ((x2.add (x.scale 4)).add (massPoint 1))
  ((a.add b).add c).add d

/-- The interval encloses the cubic multiplier computed from the four moments. -/
private theorem mass_basis_contains :
    let x := Real.exp (-(1 / 20480 : ℝ))
    massBasisInterval.Contains refinedMassScale
      (refinedWeightedMoment 0 * (x ^ 3 + 4 * x ^ 2 + x) +
        refinedWeightedMoment 1 * (4 * x ^ 2 + 2 * x) +
        refinedWeightedMoment 2 * (2 * x ^ 2 + 4 * x) +
        refinedWeightedMoment 3 * (x ^ 2 + 4 * x + 1)) := by
  let G := refinedMassScale
  let hG : 0 < G := by decide +kernel
  have ha : refinedMassMomentA.Contains G (refinedWeightedMoment 0) :=
    refined_mass_moment_interval (by decide) (by decide +kernel) (by decide +kernel)
  have hb : refinedMassMomentB.Contains G (refinedWeightedMoment 1) :=
    refined_mass_moment_interval (by decide) (by decide +kernel) (by decide +kernel)
  have hc : refinedMassMomentC.Contains G (refinedWeightedMoment 2) :=
    refined_mass_moment_interval (by decide) (by decide +kernel) (by decide +kernel)
  have hd : refinedMassMomentD.Contains G (refinedWeightedMoment 3) :=
    refined_mass_moment_interval (by decide) (by decide +kernel) (by decide +kernel)
  have hx := refined_mass_ratio_contains
  have h2 := Analysis.roundedProduct_contains hG hx hx
  have h3 := Analysis.roundedProduct_contains hG hx h2
  have h24 := Analysis.IntegerInterval.scale_contains (k := 4) h2
  have h22 := Analysis.IntegerInterval.scale_contains (k := 2) h2
  have h14 := Analysis.IntegerInterval.scale_contains (k := 4) hx
  have h12 := Analysis.IntegerInterval.scale_contains (k := 2) hx
  have h1 := Analysis.IntegerInterval.add_contains
    (Analysis.IntegerInterval.add_contains h3 h24) hx
  have h4 := Analysis.IntegerInterval.add_contains
    (Analysis.IntegerInterval.add_contains h2 h14) (mass_point_contains 1)
  have hhA := Analysis.roundedProduct_contains hG ha h1
  have hhB :=
    Analysis.roundedProduct_contains hG hb (Analysis.IntegerInterval.add_contains h24 h12)
  have hhC :=
    Analysis.roundedProduct_contains hG hc (Analysis.IntegerInterval.add_contains h22 h14)
  have hhD := Analysis.roundedProduct_contains hG hd h4
  simpa only [massBasisInterval, pow_succ', pow_zero, mul_one, Int.cast_ofNat, Int.cast_one] using
    Analysis.IntegerInterval.add_contains (Analysis.IntegerInterval.add_contains
      (Analysis.IntegerInterval.add_contains hhA hhB) hhC) hhD


public section

/-- The weighted sample sum of one block, with exponent zero at its first sample. -/
noncomputable def refinedSampleWeight (start len : ℕ) : ℝ :=
  ∑ j ∈ Finset.range len,
    Real.exp (-(1 / 20480 : ℝ)) ^ j * (refinedSplineSample (start + j + 1) : ℝ)

/-- Evaluate a block from the consecutive digits of a packed sample word.
The incoming interval represents the already weighted part to its right. -/
def refinedSampleHorner (bits len : ℕ) (acc : Analysis.IntegerInterval) :
    Analysis.IntegerInterval :=
  refinedMassBlock refinedMassScale refinedMassRatio
    (fun j ↦ massPoint ((refinedBinaryDigit bits j : ℤ) - 2000000000000000)) 0 len acc

/-- A local window of the packed input yields an enclosure of the weighted
samples in the block and of the initial value multiplied by the block weight. -/
theorem refined_sample_horner_contains {bits start len : ℕ}
    (hbits : refinedDigitWindow refinedBinaryInput start len = bits)
    (hend : start + len ≤ 289279) {acc : Analysis.IntegerInterval} {z : ℝ}
    (hz : acc.Contains refinedMassScale z) :
    (refinedSampleHorner bits len acc).Contains refinedMassScale
      (refinedSampleWeight start len + Real.exp (-(1 / 20480 : ℝ)) ^ len * z) := by
  have hrow (j : ℕ) (hj : j < len) :
      (massPoint ((refinedBinaryDigit bits j : ℤ) - 2000000000000000)).Contains
        refinedMassScale (refinedSplineSample (start + j + 1) : ℝ) := by
    have ha := (abs_le.mp (refined_spline_sample_coarse (start + j + 1))).1
    have hn : 0 ≤ refinedSplineSample (start + j + 1) + 2000000000000000 :=
      by simpa only [neg_add_cancel] using add_le_add ha (le_refl (2000000000000000 : ℤ))
    rw [← hbits, refined_digit_window_get _ _ _ _ hj,
      refined_input_digit ((Nat.add_lt_add_left hj start).trans_le hend),
      Int.toNat_of_nonneg hn, add_sub_cancel_right]
    exact mass_point_contains _
  simpa only [refinedSampleHorner, refinedSampleWeight, Nat.zero_add] using
    refined_mass_block_contains (by decide +kernel : 0 < refinedMassScale)
      refined_mass_ratio_contains _ (fun j ↦ (refinedSplineSample (start + j + 1) : ℝ))
      0 len (fun j hj ↦ by simpa only [Nat.zero_add] using hrow j hj) hz

/-- A prefix residue can supply the same digit window without evaluating
the missing suffix. In particular the cubic sample certificate can be reused. -/
theorem refined_sample_horner_of_prefix {word start len : ℕ}
    (hword : refinedBinaryInput % (2 ^ 128) ^ 66560 = word)
    (hend : start + len ≤ 66560) {acc : Analysis.IntegerInterval} {z : ℝ}
    (hz : acc.Contains refinedMassScale z) :
    (refinedSampleHorner (refinedDigitWindow word start len) len acc).Contains refinedMassScale
      (refinedSampleWeight start len + Real.exp (-(1 / 20480 : ℝ)) ^ len * z) := by
  exact refined_sample_horner_contains (refined_digit_window_of_residue hword hend)
    (hend.trans (by decide)) hz

/-- Adjacent sample sums compose using the geometric weight at the join. -/
theorem refined_sample_weight_append (start m n : ℕ) :
    refinedSampleWeight start (m + n) = refinedSampleWeight start m +
      Real.exp (-(1 / 20480 : ℝ)) ^ m * refinedSampleWeight (start + m) n := by
  simp only [refinedSampleWeight, Finset.sum_range_add, Finset.mul_sum]
  apply congrArg (_ + ·)
  apply Finset.sum_congr rfl
  intro j _
  rw [pow_add, Nat.add_assoc start m j, mul_assoc]

/-- The local certified packing gives exactly the requested input digits.
The high digits outside the block do not occur in the evaluator. -/
theorem refined_input_window_eq_interval {start len : ℕ} (hend : start + len ≤ 289279) :
    refinedDigitWindow refinedBinaryInput start len = refinedPackInterval start len := by
  rw [refined_input_window_of_prefix hend, refined_pack_interval_add, refinedDigitWindow,
    Nat.shiftRight_eq_div_pow, pow_mul,
    Nat.add_mul_div_left _ _ (pow_pos (by decide : (0 : ℕ) < 2 ^ 128) _),
    Nat.div_eq_of_lt (refined_pack_interval_lt 0 start), zero_add, Nat.zero_add,
    Nat.mod_eq_of_lt (refined_pack_interval_lt start len)]

/-- A separately certified packing of a block is sufficient to run its
Horner check, without rebuilding the packed input for other blocks. -/
theorem refined_sample_horner_of_interval {bits start len : ℕ}
    (hbits : refinedPackInterval start len = bits) (hend : start + len ≤ 289279)
    {acc : Analysis.IntegerInterval} {z : ℝ} (hz : acc.Contains refinedMassScale z) :
    (refinedSampleHorner bits len acc).Contains refinedMassScale
      (refinedSampleWeight start len + Real.exp (-(1 / 20480 : ℝ)) ^ len * z) :=
  refined_sample_horner_contains ((refined_input_window_eq_interval hend).trans hbits) hend hz


/-- Evaluate consecutive decay samples without building or decoding an intermediate word. -/
def refinedDecayWeightFold : ℕ → ℤ → Analysis.IntegerInterval → Analysis.IntegerInterval
  | 0, _, acc => acc
  | n + 1, seed, acc =>
    (massPoint seed).add (Analysis.roundedProduct refinedMassScale refinedMassRatio
      (refinedDecayWeightFold n (refinedRoundQuotient (40959 * seed) 40961) acc))

/-- The decay recurrence supplies the Horner rows from the first interior sample. -/
theorem refined_decay_weight_fold_contains {start len : ℕ} {seed : ℤ}
    (hstart : 66561 ≤ start + 1) (hend : start + len + 1 < 289280)
    (hseed : refinedSplineSample (start + 1) = seed)
    {acc : Analysis.IntegerInterval} {z : ℝ} (hz : acc.Contains refinedMassScale z) :
    (refinedDecayWeightFold len seed acc).Contains refinedMassScale
      (refinedSampleWeight start len + Real.exp (-(1 / 20480 : ℝ)) ^ len * z) := by
  induction len generalizing start seed with
  | zero =>
    simpa only [refinedDecayWeightFold, refinedSampleWeight, Finset.range_zero, Finset.sum_empty,
      pow_zero, one_mul, zero_add] using hz
  | succ n ih =>
    have hs : 66561 ≤ (start + 1) + 1 := hstart.trans (Nat.le_succ _)
    have he : start + 1 + n + 1 < 289280 := by
      rw [show start + 1 + n + 1 = start + (n + 1) + 1 by ac_rfl]
      exact hend
    have hn : start + 1 + 1 < 289280 :=
      (Nat.add_le_add_right (Nat.le_add_right (start + 1) n) 1).trans_lt he
    have hnext := refined_spline_sample_decay hstart hn
    rw [hseed] at hnext
    have htail := ih hs he hnext
    have hp := Analysis.roundedProduct_contains (by decide +kernel : 0 < refinedMassScale)
      refined_mass_ratio_contains htail
    have hhead := (mass_point_contains seed)
    have hsum := Analysis.IntegerInterval.add_contains hhead hp
    rw [show n + 1 = 1 + n by exact Nat.add_comm n 1, refined_sample_weight_append]
    simpa only [show 1 + n = n + 1 by exact Nat.add_comm 1 n, refinedDecayWeightFold,
      refinedSampleWeight, Finset.sum_range_one, Nat.add_zero, pow_zero, one_mul, hseed,
      pow_one, pow_succ', mul_add, mul_assoc, add_assoc] using hsum

/-- Multiply the interval for the sample sum squared by the moment factor
and left endpoint weight, leaving out the final positive grid denominator. -/
def refinedUnclippedNumerator (sample : Analysis.IntegerInterval) : Analysis.IntegerInterval :=
  let square := Analysis.roundedProduct refinedMassScale sample sample
  Analysis.roundedProduct refinedMassScale refinedMassExp
    (Analysis.roundedProduct refinedMassScale massBasisInterval square)

/-- A certified weighted sample sum supplies a lower bound on the original
unclipped mass after applying the moment factor and normalizing the scale. -/
theorem refined_unclipped_mass_of_sample_interval {sample : Analysis.IntegerInterval}
    (hsample : sample.Contains refinedMassScale (refinedSampleWeight 0 289279)) :
    ((refinedUnclippedNumerator sample).lower : ℝ) / refinedMassScale /
        (6 * 10240 ^ 2 * (10 ^ 15) ^ 2) ≤ refinedUnclippedMass := by
  let hG : 0 < refinedMassScale := by decide +kernel
  have hs := Analysis.roundedProduct_contains hG hsample hsample
  have hm := Analysis.roundedProduct_contains hG mass_basis_contains hs
  have h := Analysis.roundedProduct_contains hG refined_mass_exp_contains hm
  have hlo := div_le_div_of_nonneg_right h.1
    (by norm_num only : (0 : ℝ) ≤ 6 * 10240 ^ 2 * (10 ^ 15) ^ 2)
  unfold refinedUnclippedMass
  simp only [div_mul_eq_mul_div]
  unfold refinedSampleWeight at hlo
  simp only [Nat.zero_add, mul_comm (_ ^ _)] at hlo
  simpa only [refinedUnclippedNumerator, pow_two] using hlo


/-- The candidate weighted sample interval supplies the required unclipped mass lower bound. -/
theorem refined_unclipped_mass_of_sample_ticks
    (h : Analysis.IntegerInterval.Contains
      ⟨40030169571013607249714148986365615983982503830158237744643,
        40030169571013607249714148986365616142102120091431907413057⟩
      refinedMassScale (refinedSampleWeight 0 289279)) :
    3.94084724550966469291689080649 ≤ refinedUnclippedMass := by
  let I : Analysis.IntegerInterval :=
    ⟨40030169571013607249714148986365615983982503830158237744643,
      40030169571013607249714148986365616142102120091431907413057⟩
  have ht : 24793667047845252990240130165836349440000000000000000000000000000000000000000000 ≤
      (refinedUnclippedNumerator I).lower := by
    decide +kernel
  have hc := (Int.cast_le (R := ℝ)).mpr ht
  have hg : (0 : ℝ) ≤ refinedMassScale := by
    norm_num only [refinedMassScale, Int.cast_pow, Int.cast_ofNat]
  have hd : (0 : ℝ) ≤ 6 * 10240 ^ 2 * (10 ^ 15) ^ 2 := by norm_num only
  calc
    _ ≤ (24793667047845252990240130165836349440000000000000000000000000000000000000000000 : ℝ) /
        refinedMassScale / (6 * 10240 ^ 2 * (10 ^ 15) ^ 2) := by
      norm_num only [refinedMassScale, Int.cast_pow, Int.cast_ofNat]
    _ ≤ _ := (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hc hg) hd).trans
      (refined_unclipped_mass_of_sample_interval h)

end

end PseudoPrime.PrimeTestBounds.MillerRabin
