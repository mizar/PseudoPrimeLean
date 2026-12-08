/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterStairMomentCells
public import Mathlib.Algebra.Order.Floor.Ring
import all PseudoPrime.PrimeTestBounds.MillerRabin.QuarterStairWeightCert
import all PseudoPrime.PrimeTestBounds.MillerRabin.SplineConvolution
import all PseudoPrime.AnalyticNumberTheory.Cert.Chebyshev.Joint.ExtendedSieve

/-! # Prime moments and cell mass bounds for the quarter staircase -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Pack seven successive powers of a nonnegative offset in base `B`.
The short product computes the same geometric polynomial. -/
private def momentPackedRow (B d : ℕ) : ℕ :=
  let x := d * B
  let x₂ := x * x
  let x₃ := x * x₂
  (1 + x + x₂) * (1 + x₃) + x₃ * x₃

private theorem moment_packed_row_eq (B d : ℕ) :
    momentPackedRow B d = ∑ j ∈ Finset.range 7, d ^ j * B ^ j := by
  simp only [momentPackedRow, Finset.sum_range_succ, Finset.sum_range_zero]
  ring

private theorem moment_packed_group_eq (M : Finset ℕ) (a B : ℕ) :
    (∑ m ∈ M, momentPackedRow B (m - a)) =
      ∑ j ∈ Finset.range 7, (∑ m ∈ M, (m - a) ^ j) * B ^ j := by
  simp only [moment_packed_row_eq, Finset.sum_mul]
  exact Finset.sum_comm

private theorem moment_digit_bound {M : Finset ℕ} {a b j : ℕ} (hM : M ⊆ Finset.Ico a b)
    (hw : b - a ≤ 32768) (hj : j < 7) : (∑ m ∈ M, (m - a) ^ j) < 2 ^ 128 := by
  have hc : M.card ≤ 32768 := (Finset.card_le_card hM).trans (by simpa only [Nat.card_Ico] using hw)
  have hs : (∑ m ∈ M, (m - a) ^ j) ≤ ∑ _m ∈ M, 32768 ^ j := by
    apply Finset.sum_le_sum
    intro m hm
    exact Nat.pow_le_pow_left ((Nat.sub_le_sub_right (Finset.mem_Ico.mp (hM hm)).2.le a).trans hw) _
  calc
    _ ≤ M.card * 32768 ^ j := by simpa only [Finset.sum_const, Nat.nsmul_eq_mul] using hs
    _ ≤ 32768 * 32768 ^ j := Nat.mul_le_mul_right _ hc
    _ = 32768 ^ (j + 1) := by rw [Nat.pow_succ']
    _ ≤ 32768 ^ 7 := Nat.pow_le_pow_right (by decide) (Nat.succ_le_of_lt hj)
    _ < 2 ^ 128 := by decide

/-- On a cell of width at most 32768, decode each of the seven moments
without carries from the single packed natural sum. -/
private theorem moment_packed_digit {M : Finset ℕ} {a b j : ℕ} (hM : M ⊆ Finset.Ico a b)
    (hw : b - a ≤ 32768) (hj : j < 7) :
    (∑ m ∈ M, momentPackedRow (2 ^ 128) (m - a)) / (2 ^ 128) ^ j % 2 ^ 128 =
      ∑ m ∈ M, (m - a) ^ j := by
  rw [moment_packed_group_eq]
  exact
    spline_packed_digit (fun i ↦ ∑ m ∈ M, (m - a) ^ i) (by decide) hj
      (fun _ hi ↦ moment_digit_bound hM hw hi)

private theorem quarter_sum_upper_eq (tick : ℕ → Analysis.IntegerInterval) (a n : ℕ) :
    (quarterSumTicks tick a n).upper = ∑ m ∈ Finset.Ico a (a + n), (tick m).upper := by
  induction n with
  | zero => simp only [Nat.add_zero, Finset.Ico_self, Finset.sum_empty, quarterSumTicks]
  | succ n ih =>
    simp only [quarterSumTicks, Analysis.IntegerInterval.add, ih, Nat.add_succ,
      Finset.sum_Ico_succ_top (Nat.le_add_right a n)]

private theorem quarter_split_upper_eq (tick : ℕ → Analysis.IntegerInterval) (fuel a n : ℕ) :
    (quarterSplitTicks tick fuel a n).upper = ∑ m ∈ Finset.Ico a (a + n), (tick m).upper := by
  induction fuel generalizing a n with
  | zero => exact quarter_sum_upper_eq tick a n
  | succ fuel ih =>
    let h := n / 2
    have hw : h ≤ n := Nat.div_le_self n 2
    have hend : a + h + (n - h) = a + n := by rw [Nat.add_assoc, Nat.add_sub_of_le hw]
    change
      (quarterSplitTicks tick fuel a h).upper +
          (quarterSplitTicks tick fuel (a + h) (n - h)).upper =
        _
    rw [ih, ih, hend,
      Finset.sum_Ico_consecutive _ (Nat.le_add_right _ _) (Nat.add_le_add_left hw _)]

private def quarterMomentWord (a b : ℕ) : ℕ :=
  let flag := AnalyticNumberTheory.Cert.Chebyshev.Joint.extendedPrimeFlag a b
  let n := b - a
  (quarterSplitTicks (fun m ↦ ⟨0, if flag m then momentPackedRow (2 ^ 128) (m - a) else 0⟩)
      (n.log2 - 7) a n).upper.toNat

private theorem quarter_moment_word_eq {a b : ℕ} (hab : a ≤ b) (hb : b ≤ 1600000) :
    quarterMomentWord a b =
      ∑ m ∈ (Finset.Ico a b).filter Nat.Prime, momentPackedRow (2 ^ 128) (m - a) := by
  unfold quarterMomentWord
  dsimp only
  rw [quarter_split_upper_eq, Nat.add_sub_of_le hab, Finset.sum_filter]
  have h :
    (∑ m ∈ Finset.Ico a b,
        if AnalyticNumberTheory.Cert.Chebyshev.Joint.extendedPrimeFlag a b m then
          (momentPackedRow (2 ^ 128) (m - a) : ℤ)
        else 0) =
      ((∑ m ∈ Finset.Ico a b, if m.Prime then momentPackedRow (2 ^ 128) (m - a) else 0 : ℕ) :
        ℤ) := by
    rw [Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro m hm
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hm
    simp only [AnalyticNumberTheory.Cert.Chebyshev.Joint.extended_prime_flag_iff hlo hhi
          (hhi.le.trans hb)]
    split <;> rfl
  rw [h]
  rfl

private def quarterCellValue (k : ℕ) : ℚ :=
  let a := quarterCellStart k
  let b := quarterCellStart (k + 1)
  let w := quarterMomentWord a b
  let p := quarterCellPolynomial k
  ∑ j ∈ Finset.range 7, p.getD j 0 * ((w / (2 ^ 128) ^ j % 2 ^ 128 : ℕ) : ℚ) / (a : ℚ) ^ j

/-- Round the rational prime moment bound for one logarithmic cell up
to an integer tick at the shared scale. -/
public def quarterCellUpperTicks (k : ℕ) : ℤ :=
  Int.ceil (quarterCellValue k * (quarterLogScale : ℚ))

private theorem quarter_cell_value_le_ticks (k : ℕ) :
    (quarterCellValue k : ℝ) ≤ (quarterCellUpperTicks k : ℝ) / quarterLogScale := by
  apply (le_div_iff₀ (Int.cast_pos.mpr quarter_log_scale_pos)).mpr
  unfold quarterCellUpperTicks
  exact_mod_cast (Int.le_ceil (quarterCellValue k * (quarterLogScale : ℚ)))

private theorem quarter_cell_moment_eval {k : ℕ} (hl : 580 ≤ k) (hu : k < 700)
    (hb : quarterCellStart (k + 1) ≤ 1600000) :
    (∑ m ∈ (Finset.Ico (quarterCellStart k) (quarterCellStart (k + 1))).filter Nat.Prime,
        Analysis.rationalHorner (quarterCellPolynomial k)
          (((m - quarterCellStart k : ℕ) : ℝ) / quarterCellStart k)) =
      (quarterCellValue k : ℝ) := by
  let a := quarterCellStart k
  let b := quarterCellStart (k + 1)
  let M := (Finset.Ico a b).filter Nat.Prime
  let p := quarterCellPolynomial k
  have hw := quarter_cell_width hl hu
  have hall : M ⊆ Finset.Ico a b := Finset.filter_subset _ _
  change (∑ m ∈ M, Analysis.rationalHorner p (((m - a : ℕ) : ℝ) / a)) = _
  simp only [moment_poly_eval_sum p _ 7 (quarter_cell_poly_length k)]
  rw [Finset.sum_comm]
  simp only [quarterCellValue, Rat.cast_sum, Rat.cast_div, Rat.cast_mul, Rat.cast_natCast,
    Rat.cast_pow]
  apply Finset.sum_congr rfl
  intro j hj
  rw [quarter_moment_word_eq hw.2.1.le hb, moment_packed_digit hall hw.2.2 (Finset.mem_range.mp hj)]
  simp only [Nat.cast_sum, Finset.mul_sum, div_eq_mul_inv, Finset.sum_mul, Nat.cast_pow, mul_pow,
    inv_pow, mul_assoc, p, a]

/-- The prime terms in a checked cell sum to at most the rounded bound
obtained from its integer moments. -/
public theorem quarter_cell_mass_le {k : ℕ} (hl : 580 ≤ k) (hu : k < 700)
    (hb : quarterCellStart (k + 1) ≤ 1600000) :
    (∑ m ∈ Finset.Ico (quarterCellStart k) (quarterCellStart (k + 1)),
        if m.Prime then quarterStairWeight m else 0) ≤
      (quarterCellUpperTicks k : ℝ) / quarterLogScale := by
  rw [← Finset.sum_filter]
  apply le_trans _ (quarter_cell_value_le_ticks k)
  rw [← quarter_cell_moment_eval hl hu hb]
  apply Finset.sum_le_sum
  intro m hm
  obtain ⟨hm, hp⟩ := Finset.mem_filter.mp hm
  exact quarter_cell_weight_le hl hu (Finset.mem_Ico.mp hm).1 (Finset.mem_Ico.mp hm).2 hp

private theorem quarter_prime_mass_prefix (n : ℕ) (hn : n ≤ 120) :
    (∑ m ∈ Finset.Ico 109893 (quarterCellStart (580 + n)),
        if m.Prime then quarterStairWeight m else 0) ≤
      ((∑ k ∈ Finset.Ico 580 (580 + n), quarterCellUpperTicks k : ℤ) : ℝ) / quarterLogScale := by
  induction n with
  | zero =>
    simp only [Nat.add_zero, quarter_cell_outer_endpoints.1, Finset.Ico_self, Finset.sum_empty,
      Int.cast_zero, zero_div, le_refl]
  | succ n ih =>
    have hl : 580 ≤ 580 + n := Nat.le_add_right _ _
    have hu : 580 + n < 700 := Nat.add_lt_add_left (Nat.lt_of_succ_le hn) _
    obtain ⟨ha, hab, _⟩ := quarter_cell_width hl hu
    have hb := quarter_cell_end_le hl hu
    rw [Nat.add_succ, ← Finset.sum_Ico_consecutive _ ha hab.le, Finset.sum_Ico_succ_top hl,
      Int.cast_add, add_div]
    exact
      add_le_add (ih (Nat.le_of_succ_le hn))
        (quarter_cell_mass_le hl hu (hb.trans (by decide : 1202610 ≤ 1600000)))

/-- The sum of the 120 cell bounds covers every prime term after the
first crossing, including the vanishing tail beyond the last cell. -/
public theorem quarter_prime_mass_le_ticks :
    (∑ m ∈ Finset.Ico 109893 1202610, if m.Prime then quarterStairWeight m else 0) ≤
      ((∑ k ∈ Finset.Ico 580 700, quarterCellUpperTicks k : ℤ) : ℝ) / quarterLogScale := by
  have h := quarter_prime_mass_prefix 120 (Nat.le_refl _)
  change
    (∑ m ∈ Finset.Ico 109893 (quarterCellStart 700), if m.Prime then quarterStairWeight m else 0) ≤
      _ at h
  rw [quarter_cell_outer_endpoints.2] at h
  have ht :
    (∑ m ∈ Finset.Ico 1202605 1202610, if m.Prime then quarterStairWeight m else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro m hm
    rw [quarter_cell_tail_zero (Finset.mem_Ico.mp hm).1, ite_self]
  rw [← Finset.sum_Ico_consecutive _ (by decide : 109893 ≤ 1202605) (by decide : 1202605 ≤ 1202610),
    ht, add_zero]
  exact h

/-- Combine the exact tick sums of two adjacent certificate ranges. -/
public theorem quarter_moment_ticks_join {a b c : ℕ} {l r : ℤ} (hab : a ≤ b) (hbc : b ≤ c)
    (hl : (∑ k ∈ Finset.Ico a b, quarterCellUpperTicks k) = l)
    (hr : (∑ k ∈ Finset.Ico b c, quarterCellUpperTicks k) = r) :
    (∑ k ∈ Finset.Ico a c, quarterCellUpperTicks k) = l + r := by
  rw [← Finset.sum_Ico_consecutive _ hab hbc, hl, hr]

end PseudoPrime.PrimeTestBounds.MillerRabin
