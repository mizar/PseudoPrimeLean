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
import all PseudoPrime.AnalyticNumberTheory.JointChebyshev.ExtendedSieve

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

/-- In a nonempty cell of width `w = b - a` each of the first seven
moments sums at most `w` terms of size at most `w ^ 6`. Hence the base
`w ^ 7 + 1` separates the digits without rounding. -/
private theorem moment_digit_bound {M : Finset ℕ} {a b j : ℕ} (hM : M ⊆ Finset.Ico a b) (hw : a < b)
    (hj : j < 7) : (∑ m ∈ M, (m - a) ^ j) < (b - a) ^ 7 + 1 := by
  have hc : M.card ≤ b - a := (Finset.card_le_card hM).trans_eq (Nat.card_Ico a b)
  have hs : (∑ m ∈ M, (m - a) ^ j) ≤ ∑ _m ∈ M, (b - a) ^ j := by
    apply Finset.sum_le_sum
    intro m hm
    exact Nat.pow_le_pow_left (Nat.sub_le_sub_right (Finset.mem_Ico.mp (hM hm)).2.le a) _
  apply Nat.lt_succ_of_le
  calc
    _ ≤ M.card * (b - a) ^ j := by simpa only [Finset.sum_const, Nat.nsmul_eq_mul] using hs
    _ ≤ (b - a) * (b - a) ^ j := Nat.mul_le_mul_right _ hc
    _ = (b - a) ^ (j + 1) := by rw [Nat.pow_succ']
    _ ≤ _ := Nat.pow_le_pow_right (Nat.sub_pos_of_lt hw) (Nat.succ_le_of_lt hj)

/-- The width-dependent base lets us recover all seven prime moments
from a single natural sum on the cell. -/
private theorem moment_packed_digit {M : Finset ℕ} {a b j : ℕ} (hM : M ⊆ Finset.Ico a b)
    (hw : a < b) (hj : j < 7) :
    (∑ m ∈ M, momentPackedRow ((b - a) ^ 7 + 1) (m - a)) / ((b - a) ^ 7 + 1) ^ j %
        ((b - a) ^ 7 + 1) =
      ∑ m ∈ M, (m - a) ^ j := by
  rw [moment_packed_group_eq]
  exact
    spline_packed_digit (fun i ↦ ∑ m ∈ M, (m - a) ^ i) (Nat.succ_pos _) hj
      (fun _ hi ↦ moment_digit_bound hM hw hi)

/-- Sum the contributions of `n` odd indices starting at index `u`.
Each leaf of the split sum uses one natural number per moment word. -/
private def momentNatSum (f : ℕ → ℕ) (u : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => momentNatSum f u n + f (u + n)

/-- Add a block of `n` terms in two halves while fuel remains.
At zero fuel, the leaf sum handles the entire remaining block. -/
private def momentNatSplit (f : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, u, n => momentNatSum f u n
  | fuel + 1, u, n =>
    let h := n / 2
    momentNatSplit f fuel u h + momentNatSplit f fuel (u + h) (n - h)

/-- For `a > 2` only the odd indices in the cell can contribute.
Use the seventh power of its width plus one to separate the seven moments. -/
private def quarterMomentWord (a b : ℕ) : ℕ :=
  let flag := AnalyticNumberTheory.JointChebyshev.extendedPrimeFlag a b
  let n := b / 2 - a / 2
  momentNatSplit
    (fun i ↦
      let m := 2 * i + 1
      if flag m then momentPackedRow ((b - a) ^ 7 + 1) (m - a) else 0)
    (n.log2 - 7) (a / 2) n

/-- A leaf sums the `n` natural contributions indexed by `[u,u+n)`.
This supplies the base case for the balanced sum. -/
private theorem moment_nat_sum_eq (f : ℕ → ℕ) (u n : ℕ) :
    momentNatSum f u n = ∑ i ∈ Finset.Ico u (u + n), f i := by
  induction n with
  | zero => simp only [Nat.add_zero, Finset.Ico_self, Finset.sum_empty, momentNatSum]
  | succ n ih =>
    simp only [momentNatSum, ih, Nat.add_succ, Finset.sum_Ico_succ_top (Nat.le_add_right u n)]

/-- Splitting preserves the exact sum for arbitrary depths, including
a final uneven division of the block. -/
private theorem moment_nat_split_eq (f : ℕ → ℕ) (fuel u n : ℕ) :
    momentNatSplit f fuel u n = ∑ i ∈ Finset.Ico u (u + n), f i := by
  induction fuel generalizing u n with
  | zero => exact moment_nat_sum_eq f u n
  | succ fuel ih =>
    let h := n / 2
    have hw : h ≤ n := Nat.div_le_self n 2
    have hend : u + h + (n - h) = u + n := by rw [Nat.add_assoc, Nat.add_sub_of_le hw]
    change momentNatSplit f fuel u h + momentNatSplit f fuel (u + h) (n - h) = _
    rw [ih, ih, hend,
      Finset.sum_Ico_consecutive _ (Nat.le_add_right _ _) (Nat.add_le_add_left hw _)]

/-- The odd integer `2*i + 1` lies above the lower endpoint `m` exactly
when the index reaches `m / 2`. The same test determines the other endpoint. -/
private theorem half_index_le_iff (m i : ℕ) : m / 2 ≤ i ↔ m ≤ 2 * i + 1 := by
  rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul (by decide : 0 < 2), Nat.succ_mul, Nat.mul_comm i]
  exact Nat.lt_succ_iff

/-- Halving both endpoints of a cell selects exactly its odd integers,
for either parity of each endpoint. -/
private theorem odd_index_mem (a b i : ℕ) :
    i ∈ Finset.Ico (a / 2) (b / 2) ↔ 2 * i + 1 ∈ Finset.Ico a b := by
  rw [Finset.mem_Ico, Finset.mem_Ico, half_index_le_iff, ← not_le, half_index_le_iff, not_le]

/-- Every prime in a cell starting above 2 is recovered by its half index. -/
private theorem odd_index_prime {a b p : ℕ} (ha : 2 < a)
    (hp : p ∈ (Finset.Ico a b).filter Nat.Prime) : 2 * (p / 2) + 1 = p := by
  obtain ⟨h, hprime⟩ := Finset.mem_filter.mp hp
  have hne := (ha.trans_le (Finset.mem_Ico.mp h).1).ne'
  rw [← hprime.mod_two_eq_one_iff_ne_two.mpr hne, Nat.div_add_mod]

/-- The odd-index enumeration visits each prime once. Its inverse is
division by two, so any natural contribution `f` yields the same sum. -/
private theorem odd_prime_sum {a b : ℕ} (ha : 2 < a) (f : ℕ → ℕ) :
    (∑ i ∈ Finset.Ico (a / 2) (b / 2), if (2 * i + 1).Prime then f (2 * i + 1) else 0) =
      ∑ p ∈ (Finset.Ico a b).filter Nat.Prime, f p := by
  rw [← Finset.sum_filter]
  refine Finset.sum_bij' (fun i _ ↦ 2 * i + 1) (fun p _ ↦ p / 2) ?_ ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro i hi
    obtain ⟨h, hp⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨(odd_index_mem a b i).mp h, hp⟩
  · intro p hp
    rw [Finset.mem_filter, odd_index_mem, odd_index_prime ha hp]
    exact Finset.mem_filter.mp hp
  · intro i _
    rw [Nat.mul_add_div (by decide : 0 < 2), Nat.div_eq_of_lt (by decide : 1 < 2), Nat.add_zero]
  · exact fun _ hp ↦ odd_index_prime ha hp

/-- The prime flag is exact in the checked range. Together with the
odd enumeration this identifies the integer fed to the digit decoder. -/
private theorem quarter_moment_word_eq {a b : ℕ} (ha : 2 < a) (hab : a ≤ b) (hb : b ≤ 1600000) :
    quarterMomentWord a b =
      ∑ m ∈ (Finset.Ico a b).filter Nat.Prime, momentPackedRow ((b - a) ^ 7 + 1) (m - a) := by
  unfold quarterMomentWord
  dsimp only
  rw [moment_nat_split_eq, Nat.add_sub_of_le (Nat.div_le_div_right hab), ←
    odd_prime_sum ha (fun m ↦ momentPackedRow ((b - a) ^ 7 + 1) (m - a))]
  apply Finset.sum_congr rfl
  intro i hi
  obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp ((odd_index_mem a b i).mp hi)
  simp only [AnalyticNumberTheory.JointChebyshev.extended_prime_flag_iff hlo hhi (hhi.le.trans hb)]

private def quarterCellValue (k : ℕ) : ℚ :=
  let a := quarterCellStart k
  let b := quarterCellStart (k + 1)
  let B := (b - a) ^ 7 + 1
  let w := quarterMomentWord a b
  let p := quarterCellPolynomial k
  ∑ j ∈ Finset.range 7, p.getD j 0 * ((w / B ^ j % B : ℕ) : ℚ) / (a : ℚ) ^ j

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
  have ha := (by decide : 2 < 109893).trans_le hw.1
  rw [quarter_moment_word_eq ha hw.2.1.le hb,
    moment_packed_digit hall hw.2.1 (Finset.mem_range.mp hj)]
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
