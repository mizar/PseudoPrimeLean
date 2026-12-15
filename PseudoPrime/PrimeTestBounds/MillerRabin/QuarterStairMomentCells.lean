/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterStairMomentPoly
public import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterStairWeightCert
import all PseudoPrime.PrimeTestBounds.MillerRabin.QuarterStairWeightCert
import all PseudoPrime.PrimeTestBounds.MillerRabin.QuarterStairWeightBounds
import all PseudoPrime.PrimeTestBounds.MillerRabin.QuarterStairDrops
import all PseudoPrime.AnalyticNumberTheory.JointChebyshev.Scan

/-! # Polynomial bounds on the final logarithmic cells of the quarter staircase -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private def quarterCellSearch (k : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, r => r
  | fuel + 1, l, r =>
    if l < r then
      let m := l + (r - l) / 2
      if quarterLogScale * k ≤ 50 * (quarterLogTicks m).lower then quarterCellSearch k fuel l m
      else quarterCellSearch k fuel (m + 1) r
    else r

/-- Compute a candidate first integer of a logarithmic cell. The
endpoint check below certifies coverage independently of the search. -/
public def quarterCellStart (k : ℕ) : ℕ :=
  quarterCellSearch k 21 109893 1202610

private def quarterCellCheck (k : ℕ) : Bool :=
  let a := quarterCellStart k
  let b := quarterCellStart (k + 1)
  decide
    (109893 ≤ a ∧
      a < b ∧
      b - a ≤ 32768 ∧
      k < 700 ∧
      quarterLogScale * k ≤ 50 * (quarterLogTicks a).lower ∧
      50 * (quarterLogTicks (b - 1)).upper ≤ quarterLogScale * (k + 1 : ℕ) ∧ b ≤ 1202610)

private theorem quarter_cell_check :
    (List.range 120).all (fun i ↦ quarterCellCheck (580 + i)) = true := by decide +kernel

/-- The cells begin at the first crossing and end at the first integer
past the logarithmic support. -/
public theorem quarter_cell_outer_endpoints :
    quarterCellStart 580 = 109893 ∧ quarterCellStart 700 = 1202605 := by decide +kernel

private theorem quarter_cell_checked {k : ℕ} (hl : 580 ≤ k) (hu : k < 700) :
    quarterCellCheck k = true := by
  have hi : k - 580 ∈ List.range 120 := List.mem_range.mpr ((Nat.sub_lt_iff_lt_add hl).mpr hu)
  have ht := List.all_eq_true.mp quarter_cell_check _ hi
  simpa only [Nat.add_comm 580 (k - 580), Nat.sub_add_cancel hl] using ht

/-- Every checked cell has positive width and fits within the moment
packing bound. These intervals meet at the integer search endpoints. -/
public theorem quarter_cell_width {k : ℕ} (hl : 580 ≤ k) (hu : k < 700) :
    109893 ≤ quarterCellStart k ∧
      quarterCellStart k < quarterCellStart (k + 1) ∧
      quarterCellStart (k + 1) - quarterCellStart k ≤ 32768 := by
  have h := quarter_cell_checked hl hu
  simp only [quarterCellCheck, decide_eq_true_eq] at h
  exact ⟨h.1, h.2.1, h.2.2.1⟩

/-- Every checked cell ends within the support sum and the certified sieve range. -/
public theorem quarter_cell_end_le {k : ℕ} (hl : 580 ≤ k) (hu : k < 700) :
    quarterCellStart (k + 1) ≤ 1202610 := by
  have h := quarter_cell_checked hl hu
  simp only [quarterCellCheck, decide_eq_true_eq] at h
  exact h.2.2.2.2.2.2

private theorem quarter_cell_left_tick {a k : ℕ}
    (h : quarterLogScale * k ≤ 50 * (quarterLogTicks a).lower) :
    (k : ℝ) ≤ 50 * ((quarterLogTicks a).lower : ℝ) / quarterLogScale := by
  apply (le_div_iff₀ (Int.cast_pos.mpr quarter_log_scale_pos)).mpr
  rw [mul_comm (k : ℝ) (quarterLogScale : ℝ)]
  exact_mod_cast h

private theorem quarter_cell_right_tick {b k : ℕ}
    (h : 50 * (quarterLogTicks (b - 1)).upper ≤ quarterLogScale * (k + 1 : ℕ)) :
    50 * ((quarterLogTicks (b - 1)).upper : ℝ) / quarterLogScale ≤ ((k + 1 : ℕ) : ℝ) := by
  apply (div_le_iff₀ (Int.cast_pos.mpr quarter_log_scale_pos)).mpr
  rw [mul_comm ((k + 1 : ℕ) : ℝ) (quarterLogScale : ℝ)]
  exact_mod_cast h

/-- Monotonicity places every integer in a checked cell within its two
logarithmic knots, so the same affine test formula applies to all primes there. -/
public theorem quarter_cell_log_bounds {k m : ℕ} (hl : 580 ≤ k) (hu : k < 700)
    (ha : quarterCellStart k ≤ m) (hb : m < quarterCellStart (k + 1)) :
    (k : ℝ) ≤ 50 * Real.log m ∧ 50 * Real.log m ≤ (k : ℝ) + 1 := by
  have h := quarter_cell_checked hl hu
  simp only [quarterCellCheck, decide_eq_true_eq] at h
  have hpos : 0 < quarterCellStart k := (by decide : 0 < 109893).trans_le h.1
  have hlast : m ≤ quarterCellStart (k + 1) - 1 := Nat.le_sub_one_of_lt hb
  have hL :=
    (quarter_log_ticks_sound hpos.ne').1.trans
      (Real.log_le_log (Nat.cast_pos.mpr hpos) (Nat.cast_le.mpr ha))
  have hU :=
    (Real.log_le_log (Nat.cast_pos.mpr (hpos.trans_le ha)) (Nat.cast_le.mpr hlast)).trans
      (quarter_log_ticks_sound (hpos.trans_le (ha.trans hlast)).ne').2
  have h50 : (0 : ℝ) ≤ 50 := by norm_num only
  have hlo :=
    (quarter_cell_left_tick h.2.2.2.2.1).trans
      (by simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left hL h50)
  have hhi :=
    (mul_le_mul_of_nonneg_left hU h50).trans
      (by
        simpa only [mul_div_assoc, Nat.cast_add, Nat.cast_one] using
          quarter_cell_right_tick h.2.2.2.2.2.1)
  exact ⟨hlo, hhi⟩

/-- The even sixth partial sum of the binomial expansion of `(1+x)^(-1/2)`. -/
private noncomputable def reciprocalRoot6 (x : ℝ) : ℝ :=
  (1 - x / 2) + (3 / 8 - 5 * x / 16) * x ^ 2 + (35 / 128 - 63 * x / 256) * x ^ 4 +
    231 / 1024 * x ^ 6

private theorem reciprocal_root6_nonneg {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) :
    0 ≤ reciprocalRoot6 x := by
  unfold reciprocalRoot6
  have h₁ : 0 ≤ 1 - x / 2 := by linarith only [hx₁]
  have h₂ : 0 ≤ 3 / 8 - 5 * x / 16 := by linarith only [hx₁]
  have h₄ : 0 ≤ 35 / 128 - 63 * x / 256 := by linarith only [hx₁]
  exact
    add_nonneg
      (add_nonneg (add_nonneg h₁ (mul_nonneg h₂ (pow_nonneg hx₀ _)))
        (mul_nonneg h₄ (pow_nonneg hx₀ _)))
      (mul_nonneg (by norm_num only) (pow_nonneg hx₀ _))

private theorem reciprocal_root6_sq {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) :
    1 ≤ (reciprocalRoot6 x) ^ 2 * (1 + x) := by
  have h₇ : 0 ≤ 429 / 1024 - 3003 * x / 16384 := by linarith only [hx₁]
  have h₉ : 0 ≤ 1001 / 8192 - 3003 * x / 32768 := by linarith only [hx₁]
  have h₁₁ : 0 ≤ 9555 / 131072 - 63063 * x / 1048576 := by linarith only [hx₁]
  have h₁₃ : (0 : ℝ) ≤ 53361 / 1048576 := by norm_num only
  have h :=
    add_nonneg (add_nonneg (mul_nonneg h₇ (pow_nonneg hx₀ 7)) (mul_nonneg h₉ (pow_nonneg hx₀ 9)))
      (add_nonneg (mul_nonneg h₁₁ (pow_nonneg hx₀ 11)) (mul_nonneg h₁₃ (pow_nonneg hx₀ 13)))
  apply sub_nonneg.mp
  convert h using 1
  unfold reciprocalRoot6
  ring

/-- A sixth-degree rational polynomial bounds reciprocal square root for
the nonnegative relative offsets of a logarithmic staircase cell. -/
private theorem reciprocal_root6_upper {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) :
    (Real.sqrt (1 + x))⁻¹ ≤ reciprocalRoot6 x := by
  have hh : 0 < 1 + x := add_pos_of_pos_of_nonneg (by norm_num only) hx₀
  have hr := Real.sqrt_pos.mpr hh
  rw [inv_eq_one_div, div_le_iff₀ hr]
  apply (sq_le_sq₀ (by norm_num only) (mul_nonneg (reciprocal_root6_nonneg hx₀ hx₁) hr.le)).mp
  rw [one_pow, mul_pow, Real.sq_sqrt hh.le]
  exact reciprocal_root6_sq hx₀ hx₁

private def cellLogLower (a : ℕ) : List ℚ :=
  [((quarterLogTicks a).lower : ℚ) / quarterLogScale, 1, -1 / 2, 1 / 3, -1 / 4]

private def cellLogUpper (a : ℕ) : List ℚ :=
  [((quarterLogTicks a).upper : ℚ) / quarterLogScale, 1, -1 / 2, 1 / 3, -1 / 4, 1 / 5]

private def cellSlope (k : ℕ) : ℚ :=
  ((quarterLag (k + 1) : ℚ) - quarterLag k) / quarterLag 0

private def cellKernelPoly (k a : ℕ) : List ℚ :=
  let d := cellSlope k
  let log := if 0 ≤ d then cellLogUpper a else cellLogLower a
  momentPolyAdd [(quarterLag k : ℚ) / quarterLag 0 - k * d] (log.map ((50 * d) * ·))

private def cellRoot (a : ℕ) : ℕ :=
  quarterCheckedRoot (a * quarterLogScale.toNat ^ 2)

private def cellRootPoly : List ℚ :=
  [1, -1 / 2, 3 / 8, -5 / 16, 35 / 128, -63 / 256, 231 / 1024]

private def cellRawPoly (k a : ℕ) : List ℚ :=
  let scale := 2 * (quarterLogScale : ℚ) / cellRoot a
  (momentPolyMul (momentPolyMul (cellLogUpper a) (cellKernelPoly k a)) cellRootPoly).map (scale * ·)

private def cellRight (k : ℕ) : ℚ :=
  ((quarterCellStart (k + 1) - 1 - quarterCellStart k : ℕ) : ℚ) / quarterCellStart k

/-- Enclose the prime weight in cell `k` by a polynomial in its relative
offset from the first integer. The seven coefficients pair with the
seven integer moments of primes in that cell. -/
public def quarterCellPolynomial (k : ℕ) : List ℚ :=
  momentPolyClip (cellRawPoly k (quarterCellStart k)) 7 (cellRight k)

private noncomputable def cellOffset (a m : ℕ) : ℝ :=
  ((m - a : ℕ) : ℝ) / a

private theorem cell_offset_nonneg (a m : ℕ) : 0 ≤ cellOffset a m :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

private theorem cell_offset_mul {a m : ℕ} (ha : 0 < a) (ham : a ≤ m) :
    (a : ℝ) * (1 + cellOffset a m) = (m : ℝ) := by
  have hne : (a : ℝ) ≠ 0 := (Nat.cast_pos.mpr ha).ne'
  rw [cellOffset, Nat.cast_sub ham]
  rw [mul_add, mul_one, mul_div_cancel₀ _ hne]
  ring

private theorem cell_offset_log {a m : ℕ} (ha : 0 < a) (ham : a ≤ m) :
    Real.log m = Real.log a + Real.log (1 + cellOffset a m) := by
  have h₀ : (a : ℝ) ≠ 0 := (Nat.cast_pos.mpr ha).ne'
  have h₁ : 0 < 1 + cellOffset a m :=
    add_pos_of_pos_of_nonneg (by norm_num only) (cell_offset_nonneg a m)
  exact (congrArg Real.log (cell_offset_mul ha ham)).symm.trans (Real.log_mul h₀ h₁.ne')

private theorem cell_log_eval (a : ℕ) (x : ℝ) :
    Analysis.rationalHorner (cellLogLower a) x =
        ((quarterLogTicks a).lower : ℝ) / quarterLogScale + quarticLogResidual x ∧
      Analysis.rationalHorner (cellLogUpper a) x =
        ((quarterLogTicks a).upper : ℝ) / quarterLogScale + quarticLogResidual x + x ^ 5 / 5 := by
  constructor <;>
    simp only [cellLogLower, cellLogUpper, Analysis.rationalHorner, Rat.cast_intCast, Rat.cast_div,
      Rat.cast_neg, Rat.cast_ofNat, mul_zero, add_zero, quarticLogResidual] <;>
    ring

private theorem cell_log_bounds {a m : ℕ} (ha : 0 < a) (ham : a ≤ m) :
    Analysis.rationalHorner (cellLogLower a) (cellOffset a m) ≤ Real.log m ∧
      Real.log m ≤ Analysis.rationalHorner (cellLogUpper a) (cellOffset a m) := by
  obtain ⟨heL, heU⟩ := cell_log_eval a (cellOffset a m)
  obtain ⟨haL, haU⟩ := quarter_log_ticks_sound ha.ne'
  obtain ⟨hxL, hxU⟩ := quartic_log_residual_bounds (cell_offset_nonneg a m)
  rw [heL, heU, cell_offset_log ha ham, add_assoc]
  exact ⟨add_le_add haL hxL, add_le_add haU hxU⟩

private theorem cell_kernel_eval (k a : ℕ) (x : ℝ) :
    Analysis.rationalHorner (cellKernelPoly k a) x =
      ((quarterLag k : ℝ) / quarterLag 0 - k * (cellSlope k : ℝ)) +
        50 * (cellSlope k : ℝ) *
          Analysis.rationalHorner (if 0 ≤ cellSlope k then cellLogUpper a else cellLogLower a)
            x := by
  simp only [cellKernelPoly, moment_poly_add_eval, moment_poly_scale_eval, Analysis.rationalHorner,
    Rat.cast_sub, Rat.cast_div, Rat.cast_natCast, Rat.cast_mul, Rat.cast_ofNat, mul_zero, add_zero]

private theorem cell_kernel_upper {k a m : ℕ} (ha : 0 < a) (ham : a ≤ m) (hk : k < 700)
    (hl : (k : ℝ) ≤ 50 * Real.log m) (hu : 50 * Real.log m ≤ (k : ℝ) + 1) :
    quarterStairTest (Real.log m) ≤
      Analysis.rationalHorner (cellKernelPoly k a) (cellOffset a m) := by
  have hm :
    quarterStairTest (Real.log m) =
      ((quarterLag k : ℝ) / quarterLag 0 - k * (cellSlope k : ℝ)) +
        50 * (cellSlope k : ℝ) * Real.log m := by
    rw [quarter_affine_eq hk (sub_nonneg.mpr hl) (by linarith only [hu])]
    simp only [cellSlope, Rat.cast_div, Rat.cast_sub, Rat.cast_natCast]
    ring
  have ⟨hlo, hhi⟩ := cell_log_bounds ha ham
  rw [hm, cell_kernel_eval]
  refine add_le_add le_rfl ?_
  by_cases h : 0 ≤ cellSlope k
  · rw [ite_eq_left h]
    exact mul_le_mul_of_nonneg_left hhi (mul_nonneg (by norm_num only) (Rat.cast_nonneg.mpr h))
  · rw [ite_eq_right h]
    exact
      mul_le_mul_of_nonpos_left hlo
        (mul_nonpos_of_nonneg_of_nonpos (by norm_num only) (Rat.cast_nonpos.mpr (le_of_not_ge h)))

private theorem cell_root_tick_pos {a : ℕ} (ha : 0 < a) : 0 < cellRoot a := by
  have hG : 0 < quarterLogScale.toNat := by
    exact_mod_cast
      (show (0 : ℤ) < (quarterLogScale.toNat : ℤ) by
        rw [Int.toNat_of_nonneg quarter_log_scale_pos.le]; exact quarter_log_scale_pos)
  rw [cellRoot, quarter_checked_root_eq]
  exact Nat.sqrt_pos.mpr (mul_pos ha (pow_pos hG 2))

private theorem cell_root_lower (a : ℕ) : (cellRoot a : ℝ) / quarterLogScale ≤ Real.sqrt a := by
  have hcast : (quarterLogScale.toNat : ℝ) = (quarterLogScale : ℝ) := by
    exact_mod_cast (Int.toNat_of_nonneg quarter_log_scale_pos.le)
  have h := (quarter_sqrt_ticks quarterLogScale.toNat a).1
  rw [hcast] at h
  apply (div_le_iff₀ (Int.cast_pos.mpr quarter_log_scale_pos)).mpr
  rw [cellRoot, quarter_checked_root_eq, mul_comm (Real.sqrt (a : ℝ))]
  exact h

private theorem cell_root_eval (x : ℝ) :
    Analysis.rationalHorner cellRootPoly x = reciprocalRoot6 x := by
  simp only [cellRootPoly, Analysis.rationalHorner, Rat.cast_div, Rat.cast_neg, Rat.cast_ofNat,
    mul_zero, add_zero, reciprocalRoot6]
  ring

private theorem cell_inv_sqrt_upper {a m : ℕ} (ha : 0 < a) (ham : a ≤ m)
    (hx₁ : cellOffset a m ≤ 1) :
    (Real.sqrt m)⁻¹ ≤ ((quarterLogScale : ℝ) / cellRoot a) * reciprocalRoot6 (cellOffset a m) := by
  have hx := cell_offset_nonneg a m
  have hpos : (0 : ℝ) < (cellRoot a : ℝ) / quarterLogScale :=
    div_pos (Nat.cast_pos.mpr (cell_root_tick_pos ha)) (Int.cast_pos.mpr quarter_log_scale_pos)
  have hroot : (Real.sqrt a)⁻¹ ≤ (quarterLogScale : ℝ) / cellRoot a := by
    rw [← inv_div]
    exact inv_anti₀ hpos (cell_root_lower a)
  rw [← cell_offset_mul ha ham, Real.sqrt_mul (Nat.cast_nonneg _), mul_inv_rev]
  calc
    _ ≤ reciprocalRoot6 (cellOffset a m) * ((quarterLogScale : ℝ) / cellRoot a) :=
      mul_le_mul (reciprocal_root6_upper hx hx₁) hroot (inv_nonneg.mpr (Real.sqrt_nonneg _))
        (reciprocal_root6_nonneg hx hx₁)
    _ = _ := mul_comm _ _

private theorem cell_raw_upper {a m k : ℕ} (ha : 0 < a) (ham : a ≤ m) (hp : m.Prime) (hk : k < 700)
    (hl : (k : ℝ) ≤ 50 * Real.log m) (hu : 50 * Real.log m ≤ (k : ℝ) + 1)
    (hx₁ : cellOffset a m ≤ 1) :
    quarterStairWeight m ≤ Analysis.rationalHorner (cellRawPoly k a) (cellOffset a m) := by
  have hℓ := (cell_log_bounds ha ham).2
  have hℓ₀ := Real.log_nonneg (Nat.one_le_cast.mpr hp.pos)
  have hf := cell_kernel_upper ha ham hk hl hu
  have hf₀ := quarter_test_nonneg (Real.log m)
  have hi := cell_inv_sqrt_upper ha ham hx₁
  have hi₀ := inv_nonneg.mpr (Real.sqrt_nonneg (m : ℝ))
  have h :=
    mul_le_mul (mul_le_mul hℓ hf hf₀ (hℓ₀.trans hℓ)) hi hi₀
      (mul_nonneg (hℓ₀.trans hℓ) (hf₀.trans hf))
  have h₂ := mul_le_mul_of_nonneg_left h (by norm_num only : (0 : ℝ) ≤ 2)
  rw [quarterStairWeight, ArithmeticFunction.vonMangoldt_apply_prime hp, cellRawPoly,
    moment_poly_scale_eval, moment_poly_mul_eval, moment_poly_mul_eval, cell_root_eval]
  simp only [Rat.cast_div, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_intCast, Rat.cast_natCast]
  convert h₂ using 1 <;> rw [div_eq_mul_inv] <;> ring

private theorem cell_offset_right {k m : ℕ} (hl : 580 ≤ k) (hu : k < 700)
    (hm : m < quarterCellStart (k + 1)) :
    cellOffset (quarterCellStart k) m ≤ (cellRight k : ℝ) ∧ (cellRight k : ℝ) ≤ 1 := by
  have hw := quarter_cell_width hl hu
  have ha : 0 < quarterCellStart k := (by decide : 0 < 109893).trans_le hw.1
  have ha' : (0 : ℝ) < quarterCellStart k := Nat.cast_pos.mpr ha
  simp only [cellOffset, cellRight, Rat.cast_div, Rat.cast_natCast]
  refine
    ⟨div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le_sub_right (Nat.le_sub_one_of_lt hm) _))
        ha'.le,
      (div_le_one ha').mpr (Nat.cast_le.mpr ?_)⟩
  exact
    (Nat.sub_le_sub_right (Nat.sub_le _ _) _).trans
      (hw.2.2.trans ((by decide : 32768 ≤ 109893).trans hw.1))

/-- For a prime in a checked logarithmic cell, the clipped polynomial
majorizes its staircase weight at the cell's relative offset. -/
public theorem quarter_cell_weight_le {k m : ℕ} (hl : 580 ≤ k) (hu : k < 700)
    (ha : quarterCellStart k ≤ m) (hb : m < quarterCellStart (k + 1)) (hp : m.Prime) :
    quarterStairWeight m ≤
      Analysis.rationalHorner (quarterCellPolynomial k)
        (((m - quarterCellStart k : ℕ) : ℝ) / quarterCellStart k) := by
  have hw := quarter_cell_width hl hu
  have ha₀ : 0 < quarterCellStart k := (by decide : 0 < 109893).trans_le hw.1
  have ⟨hlo, hhi⟩ := quarter_cell_log_bounds hl hu ha hb
  have ⟨hr, hr₁⟩ := cell_offset_right hl hu hb
  exact
    (cell_raw_upper ha₀ ha hp hu hlo hhi (hr.trans hr₁)).trans
      (moment_poly_clip_upper _ _ (cell_offset_nonneg _ _) hr)

/-- The clipped cell polynomial fits exactly the seven computed moments. -/
public theorem quarter_cell_poly_length (k : ℕ) : (quarterCellPolynomial k).length ≤ 7 :=
  moment_poly_clip_length _ (by decide) _

/-- From 1202605 onward the logarithm lies beyond the support, so these
terms can be dropped when assembling the cell mass bound. -/
public theorem quarter_cell_tail_zero {m : ℕ} (hm : 1202605 ≤ m) : quarterStairWeight m = 0 := by
  have ht : 14 * quarterLogScale < (quarterLogTicks 1202605).lower := by decide +kernel
  have hL : (14 : ℝ) < ((quarterLogTicks 1202605).lower : ℝ) / quarterLogScale := by
    apply (lt_div_iff₀ (Int.cast_pos.mpr quarter_log_scale_pos)).mpr
    exact_mod_cast ht
  have hx :=
    hL.trans_le
      ((quarter_log_ticks_sound (by decide : 1202605 ≠ 0)).1.trans
        (Real.log_le_log (by norm_num only) (Nat.cast_le.mpr hm)))
  obtain ⟨_, _, _, _, _, hs, _⟩ := quarter_stair_test_regular
  rw [quarterStairWeight, hs _ (hx.trans_le (le_abs_self _)), mul_zero]

end PseudoPrime.PrimeTestBounds.MillerRabin
