/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineMassHorner
public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedLocalControlWindow
public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedPackedPrefixWindow
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineMassHorner
import all PseudoPrime.PrimeTestBounds.MillerRabin.SplineEnvelope
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedLocalControlWindow
import all PseudoPrime.Analysis.IntegerIntervals
import Mathlib.Tactic.Ring

/-! # Fixed-point bounds for the clipping correction to the factored mass -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Three times the correction to one integer Bernstein control has integer endpoints. -/
private theorem clip_control_eq (z : ℤ) :
    (z : ℝ) - splineLowerControl z = ((max 0 (4 * z) : ℤ) : ℝ) / 3 := by
  unfold splineLowerControl
  by_cases h : 0 ≤ z
  · have hz : (0 : ℝ) ≤ z := Int.cast_nonneg h
    have hclip : -(z : ℝ) / 3 ≤ z :=
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hz) (by norm_num only)).trans hz
    rw [min_eq_right hclip, max_eq_right (mul_nonneg (by decide : (0 : ℤ) ≤ 4) h), Int.cast_mul,
      Int.cast_ofNat]
    ring
  · have hz : (z : ℝ) ≤ 0 := Int.cast_nonpos.mpr (le_of_not_ge h)
    have hclip : (z : ℝ) ≤ -z / 3 := hz.trans (div_nonneg (neg_nonneg.mpr hz) (by norm_num only))
    rw [min_eq_left hclip,
      max_eq_left (mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : ℤ) ≤ 4) (le_of_not_ge h)),
      Int.cast_zero, sub_self, zero_div]

/-- The clipping correction score through the four common moments before the
geometric weight and grid scaling. -/
private noncomputable def clipScore (j : ℕ) : ℝ :=
  let (a, b, c, d) := refinedSplineControls j
  (max 0 (4 * a) : ℤ) * refinedWeightedMoment 0 + (max 0 (4 * b) : ℤ) * refinedWeightedMoment 1 +
    (max 0 (4 * c) : ℤ) * refinedWeightedMoment 2 +
    (max 0 (4 * d) : ℤ) * refinedWeightedMoment 3

/-- The difference between the unmodified and clipped cell weights is
exactly the rescaled clipping score. -/
private theorem clip_cell_eq (j : ℕ) :
    refinedBaseCell false j - refinedBaseCell true j =
      Real.exp (13 / 4) * (Real.exp (-(1 / 20480 : ℝ)) ^ j * clipScore j) /
        (18 * 10240 ^ 2 * (10 ^ 15) ^ 2) := by
  have hf := refined_base_cell_eval false j
  have ht := refined_base_cell_eval true j
  rw [refined_base_moments_eq] at hf ht
  rcases hctl : refinedSplineControls j with ⟨a, b, c, d⟩
  rw [hctl] at hf ht
  dsimp only at hf ht
  rw [hf, ht, refined_conv_knot_exp, clipScore, hctl]
  simp only [Bool.false_eq_true, ite_false, ite_true]
  have h (a : ℤ) : splineLowerControl a = (a : ℝ) - ((max 0 (4 * a) : ℤ) : ℝ) / 3 := by
    have h' := congrArg (fun v : ℝ ↦ (a : ℝ) - v) (clip_control_eq a)
    simpa only [sub_sub_cancel] using h'
  rw [h a, h b, h c, h d]
  ring

/-- The row evaluator takes any four integer Bernstein controls and
encloses the corresponding clipping score with outward moment bounds. -/
private def clipRow (control : ℤ × ℤ × ℤ × ℤ) : Analysis.IntegerInterval :=
  let (a, b, c, d) := control
  (((refinedMassMomentA.scale (max 0 (4 * a))).add (refinedMassMomentB.scale (max 0 (4 * b)))).add
        (refinedMassMomentC.scale (max 0 (4 * c)))).add
    (refinedMassMomentD.scale (max 0 (4 * d)))

private theorem clip_row_contains (j : ℕ) :
    (clipRow (refinedSplineControls j)).Contains refinedMassScale (clipScore j) := by
  have hA : refinedMassMomentA.Contains refinedMassScale (refinedWeightedMoment 0) :=
    refined_mass_moment_interval (by decide) (by decide +kernel) (by decide +kernel)
  have hB : refinedMassMomentB.Contains refinedMassScale (refinedWeightedMoment 1) :=
    refined_mass_moment_interval (by decide) (by decide +kernel) (by decide +kernel)
  have hC : refinedMassMomentC.Contains refinedMassScale (refinedWeightedMoment 2) :=
    refined_mass_moment_interval (by decide) (by decide +kernel) (by decide +kernel)
  have hD : refinedMassMomentD.Contains refinedMassScale (refinedWeightedMoment 3) :=
    refined_mass_moment_interval (by decide) (by decide +kernel) (by decide +kernel)
  unfold clipRow clipScore
  rcases refinedSplineControls j with ⟨a, b, c, d⟩
  have ha := Analysis.IntegerInterval.scale_contains (k := max 0 (4 * a)) hA
  have hb := Analysis.IntegerInterval.scale_contains (k := max 0 (4 * b)) hB
  have hc := Analysis.IntegerInterval.scale_contains (k := max 0 (4 * c)) hC
  have hd := Analysis.IntegerInterval.scale_contains (k := max 0 (4 * d)) hD
  exact
    Analysis.IntegerInterval.add_contains
      (Analysis.IntegerInterval.add_contains (Analysis.IntegerInterval.add_contains ha hb) hc) hd

public section

/-- Sum the clipping scores with exponents local to the start of the block. -/
noncomputable def refinedClipWeight (start len : ℕ) : ℝ :=
  ∑ j ∈ Finset.range len, Real.exp (-(1 / 20480 : ℝ)) ^ j * clipScore (start + j)

/-- Compute the outward interval for a consecutive block of clipping scores
using a supplied evaluator for the four controls. -/
def refinedClipHorner (control : ℕ → ℤ × ℤ × ℤ × ℤ) (start len : ℕ)
    (acc : Analysis.IntegerInterval) : Analysis.IntegerInterval :=
  refinedMassBlock refinedMassScale refinedMassRatio (fun j ↦ clipRow (control j)) start len acc

/-- Correct controls on the block suffice to certify its Horner enclosure. -/
theorem refined_clip_horner_contains {control : ℕ → ℤ × ℤ × ℤ × ℤ} {start len : ℕ}
    (hcontrol : ∀ j < len, control (start + j) = refinedSplineControls (start + j))
    {acc : Analysis.IntegerInterval} {z : ℝ} (hz : acc.Contains refinedMassScale z) :
    (refinedClipHorner control start len acc).Contains refinedMassScale
      (refinedClipWeight start len + Real.exp (-(1 / 20480 : ℝ)) ^ len * z) := by
  exact
    refined_mass_block_contains (by decide +kernel) refined_mass_ratio_contains _ _ start len
      (fun j hj ↦ (hcontrol j hj).symm ▸ clip_row_contains (start + j)) hz

/-- Evaluate a clipping block with coefficients decoded from a certified prefix. -/
def refinedClipPrefixHorner (word start len : ℕ) (acc : Analysis.IntegerInterval) :
    Analysis.IntegerInterval :=
  let origin := start - 3
  let coeff := refinedCoeffWindow word (word ^ 2) origin (len + 4)
  refinedClipHorner (refinedLocalControls coeff origin) start len acc

/-- A prefix containing all requested digits and both initial sums gives
the correct controls on the interior of a clipping block. -/
theorem refined_clip_prefix_contains {word start len n : ℕ}
    (hword : refinedBinaryInput % (2 ^ 128) ^ n = word) (hsquare : start - 3 + (len + 4) ≤ n)
    (hlow : start - 3 - 289278 + (len + 4) ≤ n) (hhigh : min (start - 3) 289278 + 1 + (len + 4) ≤ n)
    {acc : Analysis.IntegerInterval} {z : ℝ} (hz : acc.Contains refinedMassScale z) :
    (refinedClipPrefixHorner word start len acc).Contains refinedMassScale
      (refinedClipWeight start len + Real.exp (-(1 / 20480 : ℝ)) ^ len * z) := by
  let origin := start - 3
  have htable :
    refinedCoeffWindow refinedBinaryInput (refinedBinaryInput ^ 2) origin (len + 4) =
      refinedCoeffWindow word (word ^ 2) origin (len + 4) := by
    unfold refinedCoeffWindow
    rw [refined_square_window_of_residue hword hsquare, refined_digit_window_of_residue hword hlow,
      refined_digit_window_of_residue hword hhigh,
      refined_prefix_of_residue hword ((Nat.le_add_right _ _).trans hlow),
      refined_prefix_of_residue hword ((Nat.le_add_right _ _).trans hhigh)]
  apply refined_clip_horner_contains _ hz
  intro j hj
  rw [← htable]
  exact refined_local_controls_eq (Nat.le_add_right _ _) (Nat.add_le_add_left hj.le start) rfl rfl

/-- Four consecutive padded coefficients give the cubic Bernstein controls. -/
private def controlsFromCoeffs (a b c d : ℤ) : ℤ × ℤ × ℤ × ℤ :=
  (a + 4 * b + c, 4 * b + 2 * c, 2 * b + 4 * c, b + 4 * c + d)

/-- Before index three the convolution samples are padded by zeroes. -/
private def clipPaddedCoeff (j : ℕ) : ℤ :=
  if j < 3 then 0 else refinedSplineConvCoeff (j - 3)

/-- The exact coefficient list decoded from a packed input window. -/
private theorem clip_coeff_window_list_eq {word origin count n : ℕ}
    (hword : refinedBinaryInput % (2 ^ 128) ^ n = word) (hsquare : origin + count ≤ n)
    (hlow : origin - 289278 + count ≤ n) (hhigh : min origin 289278 + 1 + count ≤ n) :
    (refinedCoeffWindow word (word ^ 2) origin count).toList =
      List.ofFn fun i : Fin count ↦ refinedSplineConvCoeff (origin + i.val) := by
  have hlo := refined_digit_window_of_residue hword hlow
  have hhi := refined_digit_window_of_residue hword hhigh
  have hseedl := refined_prefix_of_residue hword ((Nat.le_add_right _ _).trans hlow)
  have hseedh := refined_prefix_of_residue hword ((Nat.le_add_right _ _).trans hhigh)
  unfold refinedCoeffWindow refinedCoeffWindowFromDigits
  rw [List.toList_toArray, refined_stream_coefficients_eq]
  apply congrArg List.ofFn
  funext i
  exact
    refined_signed_window_coeff_eq (refined_square_window_of_residue hword hsquare) hlo hhi hseedl
      hseedh i.isLt

/-- Evaluate the clipping score while retaining the three previous coefficients.
The remaining coefficients are read in order and the Horner updates compose
from the right. -/
private def refinedClipCoeffFold (a b c : ℤ) (coeffs : List ℤ) (acc : Analysis.IntegerInterval) :
    Analysis.IntegerInterval :=
  match coeffs with
  | [] => acc
  | d :: ds =>
    (clipRow (controlsFromCoeffs a b c d)).add
      (Analysis.roundedProduct refinedMassScale refinedMassRatio
        (refinedClipCoeffFold b c d ds acc))

/-- The list fold gives the same interval as the indexed Horner expression. -/
private theorem clip_coeff_fold_eq (f : ℕ → ℤ) (start len : ℕ) (acc : Analysis.IntegerInterval) :
    refinedClipCoeffFold (f start) (f (start + 1)) (f (start + 2))
        (List.ofFn fun i : Fin len ↦ f (start + i.val + 3)) acc =
      refinedClipHorner (fun j ↦ controlsFromCoeffs (f j) (f (j + 1)) (f (j + 2)) (f (j + 3))) start
        len acc := by
  induction len generalizing start with
  | zero =>
    simp only [List.ofFn_zero, refinedClipCoeffFold, refinedClipHorner, refinedMassBlock,
      List.range'_zero, List.reverse_nil, List.foldl_nil]
  | succ n ih =>
    rw [List.ofFn_succ, refinedClipCoeffFold]
    simp only [Fin.val_zero, Fin.val_succ]
    have hshift (i : Fin n) : start + (i.val + 1) + 3 = start + 1 + i.val + 3 := by
      rw [Nat.add_comm i.val 1, ← Nat.add_assoc]
    rw [show
        (fun i : Fin n ↦ f (start + (i.val + 1) + 3)) = (fun i : Fin n ↦ f (start + 1 + i.val + 3))
        from funext fun i ↦ congrArg f (hshift i)]
    rw [show start + 2 = start + 1 + 1 from (Nat.add_assoc start 1 1).symm,
      show start + 3 = start + 1 + 2 from (Nat.add_assoc start 1 2).symm, ih]
    simp only [refinedClipHorner]
    rw [show n + 1 = 1 + n from Nat.add_comm n 1, refined_mass_block_append]
    rfl

/-- The padded coefficient fold encloses the clipping score for the
corresponding cells and includes the weighted suffix value. -/
private theorem refined_clip_coeff_fold_contains {start len : ℕ} {acc : Analysis.IntegerInterval}
    {z : ℝ} (hz : acc.Contains refinedMassScale z) :
    (refinedClipCoeffFold (clipPaddedCoeff start) (clipPaddedCoeff (start + 1))
          (clipPaddedCoeff (start + 2))
          (List.ofFn fun i : Fin len ↦ clipPaddedCoeff (start + i.val + 3)) acc).Contains
      refinedMassScale (refinedClipWeight start len + Real.exp (-(1 / 20480 : ℝ)) ^ len * z) := by
  rw [clip_coeff_fold_eq]
  apply refined_clip_horner_contains _ hz
  intro j _
  simpa only [controlsFromCoeffs, clipPaddedCoeff] using
    (refined_spline_controls_eq (start + j)).symm

/-- Fold the prefix block with three leading zero coefficients. The window
does not need any artificial trailing entries. -/
def refinedClipStreamInitial (word len : ℕ) (acc : Analysis.IntegerInterval) :
    Analysis.IntegerInterval :=
  refinedClipCoeffFold 0 0 0 (refinedCoeffWindow word (word ^ 2) 0 len).toList acc

/-- The stream at the left endpoint encloses the weighted clipping scores
when its coefficient window fits in the certified prefix. -/
theorem refined_clip_stream_initial_contains {word len n : ℕ}
    (hword : refinedBinaryInput % (2 ^ 128) ^ n = word) (hlen : 1 + len ≤ n)
    {acc : Analysis.IntegerInterval} {z : ℝ} (hz : acc.Contains refinedMassScale z) :
    (refinedClipStreamInitial word len acc).Contains refinedMassScale
      (refinedClipWeight 0 len + Real.exp (-(1 / 20480 : ℝ)) ^ len * z) := by
  have h := refined_clip_coeff_fold_contains (start := 0) (len := len) hz
  rw [refinedClipStreamInitial, clip_coeff_window_list_eq hword]
  · simpa only [clipPaddedCoeff, Nat.zero_add, Nat.reduceAdd, Nat.reduceLT, ite_true,
      ite_eq_right (not_lt_of_ge (Nat.le_add_left 3 _)), Nat.add_sub_cancel] using h
  · simpa only [Nat.zero_add, Nat.zero_sub] using (Nat.le_add_left len 1).trans hlen
  · simpa only [Nat.zero_add, Nat.zero_sub] using (Nat.le_add_left len 1).trans hlen
  · exact hlen

/-- Fold an interior window in order by taking the first three coefficients
as the initial state and consuming the remaining coefficients once. -/
def refinedClipStream (word start len : ℕ) (acc : Analysis.IntegerInterval) :
    Analysis.IntegerInterval :=
  match (refinedCoeffWindow word (word ^ 2) (start - 3) (len + 3)).toList with
  | a :: b :: c :: tail => refinedClipCoeffFold a b c tail acc
  | _ => acc

/-- The interior stream encloses the clipping score with a certified prefix
and a window containing all coefficients needed by the block. -/
theorem refined_clip_stream_contains {word start len n : ℕ} (hstart : 3 ≤ start)
    (hword : refinedBinaryInput % (2 ^ 128) ^ n = word) (hsquare : start - 3 + (len + 3) ≤ n)
    (hlow : start - 3 - 289278 + (len + 3) ≤ n) (hhigh : min (start - 3) 289278 + 1 + (len + 3) ≤ n)
    {acc : Analysis.IntegerInterval} {z : ℝ} (hz : acc.Contains refinedMassScale z) :
    (refinedClipStream word start len acc).Contains refinedMassScale
      (refinedClipWeight start len + Real.exp (-(1 / 20480 : ℝ)) ^ len * z) := by
  have hlist :
    (List.ofFn fun i : Fin (len + 3) ↦ refinedSplineConvCoeff (start - 3 + i.val)) =
      List.ofFn fun i : Fin (len + 3) ↦ clipPaddedCoeff (start + i.val) := by
    apply congrArg List.ofFn
    funext i
    simp only [clipPaddedCoeff, ite_eq_right (not_lt_of_ge (hstart.trans (Nat.le_add_right _ _))),
      Nat.sub_add_comm hstart]
  rw [refinedClipStream, clip_coeff_window_list_eq hword hsquare hlow hhigh, hlist, List.ofFn_succ,
    List.ofFn_succ, List.ofFn_succ]
  simpa only [Fin.val_zero, Fin.val_succ, Nat.add_zero, Nat.add_assoc] using
    refined_clip_coeff_fold_contains (start := start) (len := len) hz

/-- Adjacent clipping scores compose using the geometric weight at the join. -/
theorem refined_clip_weight_append (start m n : ℕ) :
    refinedClipWeight start (m + n) =
      refinedClipWeight start m +
        Real.exp (-(1 / 20480 : ℝ)) ^ m * refinedClipWeight (start + m) n := by
  simp only [refinedClipWeight, Finset.sum_range_add, Finset.mul_sum]
  apply congrArg (_ + ·)
  apply Finset.sum_congr rfl
  intro j _
  rw [pow_add, Nat.add_assoc start m j, mul_assoc]

/-- Multiply a verified whole-grid clipping score by the left endpoint weight. -/
def refinedClipNumerator (score : Analysis.IntegerInterval) : Analysis.IntegerInterval :=
  Analysis.roundedProduct refinedMassScale refinedMassExp score

/-- The verified upper clipping-score endpoint bounds the actual negative-side
correction after the same grid normalization as the original Horner mass. -/
theorem refined_clip_bound_of_interval {score : Analysis.IntegerInterval}
    (hscore : score.Contains refinedMassScale (refinedClipWeight 0 66560)) :
    (∑ j ∈ Finset.range 66560, (refinedBaseCell false j - refinedBaseCell true j)) ≤
      ((refinedClipNumerator score).upper : ℝ) / refinedMassScale /
        (18 * 10240 ^ 2 * (10 ^ 15) ^ 2) := by
  have h :=
    Analysis.roundedProduct_contains (by decide +kernel : 0 < refinedMassScale)
      refined_mass_exp_contains hscore
  have hup :=
    div_le_div_of_nonneg_right h.2 (by norm_num only : (0 : ℝ) ≤ 18 * 10240 ^ 2 * (10 ^ 15) ^ 2)
  simpa only [refinedClipNumerator, refinedClipWeight, Nat.zero_add, Finset.mul_sum, Finset.sum_div,
    ← clip_cell_eq] using hup

/-- The candidate clipping-score interval gives the upper bound required
by the factored mass proof after the numerical scaling is checked. -/
theorem refined_clip_bound_of_ticks
    (h :
      Analysis.IntegerInterval.Contains
        ⟨878525745336074993690284477349940800377033877479123003450778510970301329510965,
          878525745336074993690284477349940805705022226059739833305771167659208112905952⟩
        refinedMassScale (refinedClipWeight 0 66560)) :
    (∑ j ∈ Finset.range 66560, (refinedBaseCell false j - refinedBaseCell true j)) ≤
      1.20043635888750084270802117383 := by
  let I : Analysis.IntegerInterval :=
    ⟨878525745336074993690284477349940800377033877479123003450778510970301329510965,
      878525745336074993690284477349940805705022226059739833305771167659208112905952⟩
  have ht :
    (refinedClipNumerator I).upper ≤
      22657477598222761505581308186659389440000000000000000000000000000000000000000000 := by
    decide +kernel
  have hc := (Int.cast_le (R := ℝ)).mpr ht
  have hg : (0 : ℝ) ≤ refinedMassScale := by
    norm_num only [refinedMassScale, Int.cast_pow, Int.cast_ofNat]
  have hd : (0 : ℝ) ≤ 18 * 10240 ^ 2 * (10 ^ 15) ^ 2 := by norm_num only
  refine (refined_clip_bound_of_interval h).trans ?_
  refine (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hc hg) hd).trans ?_
  norm_num only [refinedMassScale, Int.cast_pow, Int.cast_ofNat]

end

end PseudoPrime.PrimeTestBounds.MillerRabin
