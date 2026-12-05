/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.SplineSamples
public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineSamples
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith

/-! # Integral convolution of the fixed staircase -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- One half-open cell of width `h` and height `c` starting at `a`. -/
private noncomputable def splineBox (h a c : ℝ) (v : ℝ) : ℝ :=
  (Set.Ico a (a + h)).indicator (fun _ ↦ c) v

/-- The product of a cell and a reflected cell is constant on their intersection. -/
private theorem box_product (h a b c d u : ℝ) :
    (fun v ↦ splineBox h a c v * splineBox h b d (u - v)) =
      (Set.Ico a (a + h) ∩ Set.Ioc (u - b - h) (u - b)).indicator (fun _ ↦ c * d) := by
  funext v
  have he : u - v ∈ Set.Ico b (b + h) ↔ v ∈ Set.Ioc (u - b - h) (u - b) := by
    rw [Set.mem_Ico, Set.mem_Ioc]
    exact
      ⟨fun ⟨h₁, h₂⟩ ↦ ⟨by linarith only [h₂], by linarith only [h₁]⟩, fun ⟨h₁, h₂⟩ ↦
        ⟨by linarith only [h₂], by linarith only [h₁]⟩⟩
  simp only [splineBox, Set.indicator_apply, Set.mem_inter_iff, he]
  by_cases ha : v ∈ Set.Ico a (a + h) <;> by_cases hb : v ∈ Set.Ioc (u - b - h) (u - b) <;>
    simp only [ha, hb, true_and, false_and, and_false, ite_true, ite_false, mul_zero, zero_mul]

/-- The product of two cells, one reflected, is integrable because the
intersection is measurable and is contained in a bounded interval. -/
private theorem integrable_box_product (h a b c d u : ℝ) :
    MeasureTheory.Integrable (fun v ↦ splineBox h a c v * splineBox h b d (u - v)) := by
  rw [box_product]
  apply MeasureTheory.integrable_indicator_iff (measurableSet_Ico.inter measurableSet_Ioc) |>.2
  have hfinite : MeasureTheory.volume (Set.Ico a (a + h) ∩ Set.Ioc (u - b - h) (u - b)) < ⊤ :=
    (MeasureTheory.measure_mono Set.inter_subset_left).trans_lt
      (by
        rw [Real.volume_Ico]
        exact ENNReal.ofReal_lt_top)
  exact MeasureTheory.integrableOn_const hfinite.ne

/-- Removing the endpoints of the overlap interval does not affect its volume.
The resulting real measure is the nonnegative length of the intersection. -/
private theorem overlap_real_volume (h a b u : ℝ) :
    MeasureTheory.volume.real (Set.Ico a (a + h) ∩ Set.Ioc (u - b - h) (u - b)) =
      max 0 (min (a + h) (u - b) - max a (u - b - h)) := by
  have he :
    Set.Ico a (a + h) ∩ Set.Ioc (u - b - h) (u - b) =ᵐ[MeasureTheory.volume]
      Set.Icc a (a + h) ∩ Set.Icc (u - b - h) (u - b) :=
    Filter.EventuallyEqSet.inter MeasureTheory.Ico_ae_eq_Icc MeasureTheory.Ioc_ae_eq_Icc
  rw [MeasureTheory.measureReal_def, MeasureTheory.measure_congr he, Set.Icc_inter_Icc,
    Real.volume_Icc, ENNReal.toReal_ofReal']
  exact max_comm _ _

/-- The integral of the overlap is the product of the heights times the
cell width and a unit triangular hat centered at the sum of the cell centers. -/
private theorem integral_box_product {h : ℝ} (hh : 0 < h) (a b c d u : ℝ) :
    (∫ v : ℝ, splineBox h a c v * splineBox h b d (u - v)) =
      c * d * h * splineGridHat ((u - a - b) / h - 1) := by
  rw [box_product,
    MeasureTheory.integral_indicator_const _ (measurableSet_Ico.inter measurableSet_Ioc),
    smul_eq_mul, overlap_real_volume]
  have hlen :
    max 0 (min (a + h) (u - b) - max a (u - b - h)) = h * splineGridHat ((u - a - b) / h - 1) := by
    rw [splineGridHat]
    rcases le_total (u - b) (a + h) with he | he
    · have ha : u - b - h ≤ a := by linarith only [he]
      have hz : (u - a - b) / h - 1 ≤ 0 := by
        rw [sub_nonpos, div_le_iff₀ hh, one_mul]
        linarith only [he]
      rw [min_eq_right he, max_eq_left ha, abs_of_nonpos hz, mul_max_of_nonneg _ _ hh.le, mul_zero]
      congr 1
      rw [mul_sub, mul_one, mul_neg, mul_sub, mul_one, mul_div_cancel₀ _ hh.ne']
      ring
    · have ha : a ≤ u - b - h := by linarith only [he]
      have hz : 0 ≤ (u - a - b) / h - 1 := by
        rw [sub_nonneg, le_div_iff₀ hh, one_mul]
        linarith only [he]
      rw [min_eq_left he, max_eq_right ha, abs_of_nonneg hz, mul_max_of_nonneg _ _ hh.le, mul_zero]
      congr 1
      rw [mul_sub, mul_one, mul_sub, mul_one, mul_div_cancel₀ _ hh.ne']
      ring
  rw [hlen]
  ring

/-- A finite prefix of the sampled staircase, expressed as individual cells. -/
private noncomputable def splineStaircase (N : ℕ) (v : ℝ) : ℝ :=
  ∑ i ∈ Finset.range N,
    splineBox (1 / 1280) ((i : ℝ) / 1280 - 13 / 4) ((splineSample i : ℝ) / 10 ^ 15) v

/-- The fixed staircase used in the spline test function. The height is
constant on each half-open cell and zero outside the sampled region. -/
noncomputable def fixedSplineStaircase (v : ℝ) : ℝ :=
  splineStaircase 36160 v

/-- Expand the staircase product and integrate each pair of cells.
The product finset retains both cell indices for grouping by their sum. -/
private theorem spline_integral_as_pairs (N : ℕ) (u : ℝ) :
    (∫ v : ℝ, splineStaircase N v * splineStaircase N (u - v)) =
      ∑ ij ∈ Finset.range N ×ˢ Finset.range N,
        ((splineSample ij.1 * splineSample ij.2 : ℤ) : ℝ) / (1280 * (10 ^ 15 : ℝ) ^ 2) *
          splineGridHat (1280 * (u + 13 / 2) - ((ij.1 + ij.2 + 1 : ℕ) : ℝ)) := by
  let box (i : ℕ) := splineBox (1 / 1280) ((i : ℝ) / 1280 - 13 / 4) ((splineSample i : ℝ) / 10 ^ 15)
  have hexpand (v : ℝ) :
    splineStaircase N v * splineStaircase N (u - v) =
      ∑ ij ∈ Finset.range N ×ˢ Finset.range N, box ij.1 v * box ij.2 (u - v) := by
    rw [splineStaircase, splineStaircase, Finset.sum_product, Finset.sum_mul]
    simp only [box, Finset.mul_sum]
  simp only [hexpand]
  rw [MeasureTheory.integral_finsetSum _ (fun _ _ ↦ integrable_box_product _ _ _ _ _ _)]
  apply Finset.sum_congr rfl
  intro ij _
  rw [integral_box_product (by norm_num only : (0 : ℝ) < 1 / 1280), Int.cast_mul]
  congr 1
  · ring
  · congr 1
    simp only [Nat.cast_add, Nat.cast_one]
    ring

/-- Grouping ordered cells by the sum of their indices gives exactly the
integer convolution coefficient. For a fixed sum, the first index ranges
over the interval in the coefficient definition. -/
private theorem spline_fiber_coeff {R : Type*} [CommSemiring R] (a : ℕ → R) (n k : ℕ) :
    (∑ ij ∈ (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter (fun ij ↦ ij.1 + ij.2 = k),
        a ij.1 * a ij.2) =
      ∑ i ∈ Finset.Icc (k - n) (min k n), a i * a (k - i) := by
  refine Finset.sum_bij (fun ij _ ↦ ij.1) ?_ ?_ ?_ ?_
  · intro ij hij
    obtain ⟨hm, he⟩ := Finset.mem_filter.mp hij
    obtain ⟨hi, hj⟩ := Finset.mem_product.mp hm
    have hi' : ij.1 ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have hj' : ij.2 ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    exact
      Finset.mem_Icc.mpr
        ⟨Nat.sub_le_of_le_add (he ▸ Nat.add_le_add_left hj' ij.1),
          le_min (he ▸ Nat.le_add_right ij.1 ij.2) hi'⟩
  · intro ij hij kl hkl h
    have hi := (Finset.mem_filter.mp hij).2
    have hk := (Finset.mem_filter.mp hkl).2
    exact Prod.ext h (Nat.add_left_cancel (h ▸ hi.trans hk.symm))
  · intro i hi
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hi
    have hk : i ≤ k := (le_min_iff.mp hhi).1
    have hni : i + (k - i) = k := Nat.add_sub_of_le hk
    exact
      ⟨(i, k - i),
        Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr
              ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (le_min_iff.mp hhi).2),
                Finset.mem_range.mpr
                  (Nat.lt_succ_of_le
                    (Nat.sub_le_of_le_add
                      (by exact (Nat.sub_le_iff_le_add.mp hlo).trans_eq (Nat.add_comm i n))))⟩,
            hni⟩,
        rfl⟩
  · intro ij hij
    rw [← (Finset.mem_filter.mp hij).2, Nat.add_sub_cancel_left]

/-- Squaring a base expansion groups products of digits by the sum of their
indices. The formula holds before any assumption about carries. -/
private theorem spline_packed_square (a : ℕ → ℕ) (B n : ℕ) :
    (∑ i ∈ Finset.range (n + 1), a i * B ^ i) ^ 2 =
      ∑ k ∈ Finset.range (2 * n + 1),
        (∑ i ∈ Finset.Icc (k - n) (min k n), a i * a (k - i)) * B ^ k := by
  let P := Finset.range (n + 1) ×ˢ Finset.range (n + 1)
  let f (ij : ℕ × ℕ) := ij.1 + ij.2
  have hm : (↑P : Set (ℕ × ℕ)).MapsTo f (Finset.range (2 * n + 1)) := by
    intro ij hij
    obtain ⟨hi, hj⟩ := Finset.mem_product.mp hij
    exact
      Finset.mem_range.mpr
        (Nat.lt_succ_of_le
          (two_mul n ▸
            Nat.add_le_add (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
              (Nat.le_of_lt_succ (Finset.mem_range.mp hj))))
  rw [sq, Finset.sum_mul]
  simp only [Finset.mul_sum, ← Finset.sum_product']
  calc
    _ = ∑ ij ∈ P, (a ij.1 * a ij.2) * B ^ f ij := by
      apply Finset.sum_congr rfl
      intro ij _
      dsimp only [f]
      rw [pow_add]
      ac_rfl
    _ = _ := by
      rw [← Finset.sum_fiberwise_of_maps_to hm]
      apply Finset.sum_congr rfl
      intro k _
      calc
        _ = ∑ ij ∈ P.filter (fun ij ↦ f ij = k), a ij.1 * a ij.2 * B ^ k := by
          apply Finset.sum_congr rfl
          intro ij hij
          rw [(Finset.mem_filter.mp hij).2]
        _ = _ := by rw [← Finset.sum_mul, spline_fiber_coeff a]

/-- A carry-free base expansion exposes its coefficient by division and
remainder. This proof does not need to evaluate the digit list. -/
private theorem spline_packed_digit (d : ℕ → ℕ) {B n k : ℕ} (hB : 0 < B) (hk : k < n)
    (hd : ∀ i < n, d i < B) : (∑ i ∈ Finset.range n, d i * B ^ i) / B ^ k % B = d k := by
  induction n generalizing d k with
  | zero => exact (Nat.not_lt_zero _ hk).elim
  | succ n ih =>
    have hzero := hd 0 (Nat.zero_lt_succ _)
    have hstep :
      (∑ i ∈ Finset.range (n + 1), d i * B ^ i) =
        d 0 + B * ∑ i ∈ Finset.range n, d (i + 1) * B ^ i := by
      rw [Finset.sum_range_succ', pow_zero, mul_one, add_comm, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [pow_succ]
      ac_rfl
    rw [hstep]
    cases k with
    | zero => rw [pow_zero, Nat.div_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hzero]
    | succ
      k =>
      rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt hzero,
        zero_add]
      exact
        ih (fun i ↦ d (i + 1)) (Nat.lt_of_succ_lt_succ hk)
          (fun i hi ↦ hd (i + 1) (Nat.succ_lt_succ hi))

/-- Extract the unsigned convolution coefficient from the packed square
whenever the products summed into each digit fit in the base. -/
private theorem spline_packed_conv (a : ℕ → ℕ) {B n k : ℕ} (hB : 0 < B) (hk : k < 2 * n + 1)
    (hcarry : ∀ j < 2 * n + 1, (∑ i ∈ Finset.Icc (j - n) (min j n), a i * a (j - i)) < B) :
    (∑ i ∈ Finset.range (n + 1), a i * B ^ i) ^ 2 / B ^ k % B =
      ∑ i ∈ Finset.Icc (k - n) (min k n), a i * a (k - i) := by
  rw [spline_packed_square]
  exact spline_packed_digit _ hB hk hcarry

/-- If all input digits are bounded by `M`, every convolution digit is at
most `(n + 1) * M²`, since a fiber uses at most one term per first index. -/
private theorem spline_packed_carry (a : ℕ → ℕ) {n M k : ℕ} (ha : ∀ i ≤ n, a i ≤ M) :
    (∑ i ∈ Finset.Icc (k - n) (min k n), a i * a (k - i)) ≤ (n + 1) * M ^ 2 := by
  let S := Finset.Icc (k - n) (min k n)
  have hs : S ⊆ Finset.range (n + 1) := fun i hi ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le ((le_min_iff.mp (Finset.mem_Icc.mp hi).2).2))
  have hc := Finset.card_le_card hs
  rw [Finset.card_range] at hc
  calc
    _ ≤ ∑ _i ∈ S, M ^ 2 := by
      apply Finset.sum_le_sum
      intro i hi
      obtain ⟨hl, hr⟩ := Finset.mem_Icc.mp hi
      rw [sq]
      exact
        Nat.mul_le_mul (ha i (le_min_iff.mp hr).2)
          (ha (k - i)
            (Nat.sub_le_of_le_add ((Nat.sub_le_iff_le_add.mp hl).trans_eq (Nat.add_comm i n))))
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact Nat.mul_le_mul_right _ hc

/-- Unpack the signed convolution from the square of an offset sample
encoding. The two offset cross terms are removed by an integer sum. -/
private theorem signed_conv_from_packed (sample : ℕ → ℤ) {B M n k : ℕ} {offset : ℤ}
    (hk : k < 2 * n + 1) (hB : (n + 1) * M ^ 2 < B) (hlo : ∀ i < (n + 1), 0 ≤ sample i + offset)
    (hhi : ∀ i < (n + 1), (sample i + offset).toNat ≤ M) :
    let packed := ∑ i ∈ Finset.range (n + 1), (sample i + offset).toNat * B ^ i
    (∑ i ∈ Finset.Icc (k - n) (min k n), sample i * sample (k - i)) =
      ((packed ^ 2 / B ^ k % B : ℕ) : ℤ) -
        ∑ i ∈ Finset.Icc (k - n) (min k n),
          (offset * (sample i + sample (k - i)) + offset ^ 2) := by
  let a (i : ℕ) := (sample i + offset).toNat
  have hcarry (j : ℕ) (_ : j < 2 * n + 1) :
    (∑ i ∈ Finset.Icc (j - n) (min j n), a i * a (j - i)) < B :=
    (spline_packed_carry a (fun i hi ↦ hhi i (Nat.lt_succ_of_le hi))).trans_lt hB
  have hd := spline_packed_conv a ((Nat.zero_le _).trans_lt hB) hk hcarry
  dsimp only
  change
    (∑ i ∈ Finset.Icc (k - n) (min k n), sample i * sample (k - i)) =
      (((∑ i ∈ Finset.range (n + 1), a i * B ^ i) ^ 2 / B ^ k % B : ℕ) : ℤ) - _
  rw [hd, Nat.cast_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  obtain ⟨hl, hr⟩ := Finset.mem_Icc.mp hi
  have hi' := Nat.lt_succ_of_le (le_min_iff.mp hr).2
  have hj' :=
    Nat.lt_succ_of_le
      (Nat.sub_le_of_le_add ((Nat.sub_le_iff_le_add.mp hl).trans_eq (Nat.add_comm i n)))
  dsimp only [a]
  rw [Nat.cast_mul, Int.toNat_of_nonneg (hlo i hi'), Int.toNat_of_nonneg (hlo (k - i) hj')]
  ring

/-- The involution exchanging the factors of a convolution preserves its
index interval. Thus both offset cross terms have the same sum. -/
private theorem spline_conv_reverse_sum (sample : ℕ → ℤ) (n k : ℕ) :
    (∑ i ∈ Finset.Icc (k - n) (min k n), sample (k - i)) =
      ∑ i ∈ Finset.Icc (k - n) (min k n), sample i := by
  let S := Finset.Icc (k - n) (min k n)
  have hmem (i : ℕ) (hi : i ∈ S) : k - i ∈ S := by
    obtain ⟨hl, hr⟩ := Finset.mem_Icc.mp hi
    apply Finset.mem_Icc.mpr
    refine ⟨Nat.sub_le_sub_left (le_min_iff.mp hr).2 _, le_min (Nat.sub_le _ _) ?_⟩
    exact Nat.sub_le_of_le_add ((Nat.sub_le_iff_le_add.mp hl).trans_eq (Nat.add_comm i n))
  have hinv (i : ℕ) (hi : i ∈ S) : k - (k - i) = i :=
    Nat.sub_sub_self ((le_min_iff.mp (Finset.mem_Icc.mp hi).2).1)
  exact Finset.sum_bij' (fun i _ ↦ k - i) (fun i _ ↦ k - i) hmem hmem hinv hinv (fun _ _ ↦ rfl)

/-- The sum over a closed sample interval equals the difference of the two
prefix sums ending immediately after its last and before its first index. -/
private theorem spline_sample_sum_prefix (sample : ℕ → ℤ) {l h : ℕ} (hl : l ≤ h + 1) :
    (∑ i ∈ Finset.Icc l h, sample i) =
      (∑ i ∈ Finset.range (h + 1), sample i) - ∑ i ∈ Finset.range l, sample i := by
  have he : Finset.range (h + 1) \ Finset.range l = Finset.Icc l h := by
    ext i
    simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_Icc, not_lt, Nat.lt_succ_iff]
    exact and_comm
  rw [← he, eq_sub_iff_add_eq]
  exact Finset.sum_sdiff (Finset.range_mono hl)

/-- Recover a signed coefficient from the packed square with just two
prefix sum queries. Each ordered pair contributes the same offset square,
and the two linear offset terms agree by the exchange of its factors. -/
theorem signed_conv_from_packed_prefix (sample : ℕ → ℤ) {B M n k : ℕ} {offset : ℤ}
    (hk : k < 2 * n + 1) (hB : (n + 1) * M ^ 2 < B) (hlo : ∀ i < (n + 1), 0 ≤ sample i + offset)
    (hhi : ∀ i < (n + 1), (sample i + offset).toNat ≤ M) :
    let packed := ∑ i ∈ Finset.range (n + 1), (sample i + offset).toNat * B ^ i
    let l := k - n
    let h := min k n + 1
    (∑ i ∈ Finset.Icc (k - n) (min k n), sample i * sample (k - i)) =
      ((packed ^ 2 / B ^ k % B : ℕ) : ℤ) -
        (2 * offset * ((∑ i ∈ Finset.range h, sample i) - ∑ i ∈ Finset.range l, sample i) +
          ((h - l : ℕ) : ℤ) * offset ^ 2) := by
  have hl : k - n ≤ min k n + 1 := by
    refine (le_min (Nat.sub_le _ _) ?_).trans (Nat.le_succ _)
    apply Nat.sub_le_of_le_add
    exact (Nat.le_of_lt_succ hk).trans_eq (Nat.two_mul n)
  dsimp only
  rw [signed_conv_from_packed sample hk hB hlo hhi, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_add_distrib, spline_conv_reverse_sum sample n k, spline_sample_sum_prefix sample hl,
    Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]
  ring

/-- Unpack the signed convolution from the square of an offset sample
encoding. The two offset cross terms are removed by an integer sum. -/
theorem spline_conv_from_packed {B M k : ℕ} {offset : ℤ} (hk : k < 72319) (hB : 36160 * M ^ 2 < B)
    (hlo : ∀ i < 36160, 0 ≤ splineSample i + offset)
    (hhi : ∀ i < 36160, (splineSample i + offset).toNat ≤ M) :
    let packed := ∑ i ∈ Finset.range 36160, (splineSample i + offset).toNat * B ^ i
    splineConvCoeff k =
      ((packed ^ 2 / B ^ k % B : ℕ) : ℤ) -
        ∑ i ∈ Finset.Icc (k - 36159) (min k 36159),
          (offset * (splineSample i + splineSample (k - i)) + offset ^ 2) := by
  exact signed_conv_from_packed splineSample (n := 36159) hk hB hlo hhi

/-- Recover a signed coefficient from the packed square with just two
prefix sum queries. Each ordered pair contributes the same offset square,
and the two linear offset terms agree by the exchange of its factors. -/
theorem spline_conv_from_packed_prefix {B M k : ℕ} {offset : ℤ} (hk : k < 72319)
    (hB : 36160 * M ^ 2 < B) (hlo : ∀ i < 36160, 0 ≤ splineSample i + offset)
    (hhi : ∀ i < 36160, (splineSample i + offset).toNat ≤ M) :
    let packed := ∑ i ∈ Finset.range 36160, (splineSample i + offset).toNat * B ^ i
    let l := k - 36159
    let h := min k 36159 + 1
    splineConvCoeff k =
      ((packed ^ 2 / B ^ k % B : ℕ) : ℤ) -
        (2 * offset *
            ((∑ i ∈ Finset.range h, splineSample i) - ∑ i ∈ Finset.range l, splineSample i) +
          ((h - l : ℕ) : ℤ) * offset ^ 2) := by
  exact signed_conv_from_packed_prefix splineSample (n := 36159) hk hB hlo hhi

/-- Decode a refined-grid convolution coefficient from a packed square.
The two prefix sums cancel the offset terms, and the base bound prevents carries. -/
theorem refined_conv_from_packed {B M k : ℕ} {offset : ℤ} (hk : k < 578557)
    (hB : 289279 * M ^ 2 < B) (hlo : ∀ i < 289279, 0 ≤ refinedSplineSample (i + 1) + offset)
    (hhi : ∀ i < 289279, (refinedSplineSample (i + 1) + offset).toNat ≤ M) :
    let packed := ∑ i ∈ Finset.range 289279, (refinedSplineSample (i + 1) + offset).toNat * B ^ i
    let l := k - 289278
    let h := min k 289278 + 1
    refinedSplineConvCoeff k =
      ((packed ^ 2 / B ^ k % B : ℕ) : ℤ) -
        (2 * offset *
            ((∑ i ∈ Finset.range h, refinedSplineSample (i + 1)) -
              ∑ i ∈ Finset.range l, refinedSplineSample (i + 1)) +
          ((h - l : ℕ) : ℤ) * offset ^ 2) := by
  rw [refinedSplineConvCoeff]
  exact
    signed_conv_from_packed_prefix (fun i ↦ refinedSplineSample (i + 1)) (n := 289278) hk hB hlo hhi

/-- With offset `10^27` and base `2^200`, the refined sample encoding
is carry-free. Thus the packed formula applies to every interior coefficient. -/
theorem refined_conv_base200 {k : ℕ} (hk : k < 578557) :
    let packed :=
      ∑ i ∈ Finset.range 289279, (refinedSplineSample (i + 1) + 10 ^ 27).toNat * (2 ^ 200 : ℕ) ^ i
    let l := k - 289278
    let h := min k 289278 + 1
    refinedSplineConvCoeff k =
      ((packed ^ 2 / (2 ^ 200 : ℕ) ^ k % (2 ^ 200) : ℕ) : ℤ) -
        (2 * 10 ^ 27 *
            ((∑ i ∈ Finset.range h, refinedSplineSample (i + 1)) -
              ∑ i ∈ Finset.range l, refinedSplineSample (i + 1)) +
          ((h - l : ℕ) : ℤ) * (10 ^ 27) ^ 2) := by
  apply refined_conv_from_packed hk (M := 2 * 10 ^ 27) (by norm_num only)
  · intro i _
    exact neg_le_iff_add_nonneg.mp (abs_le.mp (refined_spline_sample_abs_le (i + 1))).1
  · intro i _
    apply Int.toNat_le.mpr
    have h := (abs_le.mp (refined_spline_sample_abs_le (i + 1))).2
    norm_num only at h ⊢
    linarith only [h]

/-- Reindex the pair sum by the center node of each triangular hat.
All terms in a fiber share their weight and sum to the convolution coefficient. -/
private theorem spline_regroup (sample : ℕ → ℤ) (n : ℕ) (W : ℕ → ℝ) :
    (∑ ij ∈ Finset.range (n + 1) ×ˢ Finset.range (n + 1),
        ((sample ij.1 * sample ij.2 : ℤ) : ℝ) * W (ij.1 + ij.2 + 1)) =
      ∑ k ∈ Finset.range (2 * n + 3),
        (if k = 0 then 0
          else
            ((∑ i ∈ Finset.Icc (k - 1 - n) (min (k - 1) n),
                  sample i * sample (k - 1 - i) :
                ℤ) :
              ℝ)) *
          W k := by
  let P := Finset.range (n + 1) ×ˢ Finset.range (n + 1)
  let K := Finset.range (2 * n + 3)
  let node (ij : ℕ × ℕ) := ij.1 + ij.2 + 1
  have hm : (↑P : Set (ℕ × ℕ)).MapsTo node K := by
    intro ij hij
    obtain ⟨hi, hj⟩ := Finset.mem_product.mp hij
    have h :=
      Nat.add_le_add (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
        (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
    apply Finset.mem_range.mpr
    change ij.1 + ij.2 + 1 < 2 * n + 3
    rw [two_mul]
    exact (Nat.add_le_add_right h 1).trans_lt (Nat.add_lt_add_left (by decide) _)
  rw [← Finset.sum_fiberwise_of_maps_to hm]
  apply Finset.sum_congr rfl
  intro k _
  calc
    _ =
        (∑ ij ∈ P.filter (fun ij ↦ node ij = k),
            ((sample ij.1 * sample ij.2 : ℤ) : ℝ)) *
          W k :=
      by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro ij hij
      rw [show ij.1 + ij.2 + 1 = k from (Finset.mem_filter.mp hij).2]
    _ = _ := by
      cases k with
      | zero =>
        rw [ite_eq_left rfl, zero_mul]
        have hsum :
          (∑ ij ∈ P.filter (fun ij ↦ node ij = 0),
              ((sample ij.1 * sample ij.2 : ℤ) : ℝ)) =
            0 := by
          apply Finset.sum_eq_zero
          intro ij hij
          exact (Nat.succ_ne_zero _ (Finset.mem_filter.mp hij).2).elim
        rw [hsum, zero_mul]
      | succ k =>
        rw [ite_eq_right (Nat.succ_ne_zero k), Nat.succ_sub_one, ← Int.cast_sum]
        have hf : P.filter (fun ij ↦ node ij = k.succ) = P.filter (fun ij ↦ ij.1 + ij.2 = k) :=
          Finset.filter_congr (fun _ _ ↦ Nat.succ_inj)
        rw [hf, spline_fiber_coeff sample]

/-- Group pairs of interior refined samples by their sum of indices.
The physical grid indices start at one, so their sum is two greater
than the convolution coefficient index. -/
theorem refined_spline_regroup (W : ℕ → ℝ) :
    (∑ i ∈ Finset.range 289279, ∑ j ∈ Finset.range 289279,
        ((refinedSplineSample (i + 1) * refinedSplineSample (j + 1) : ℤ) : ℝ) *
          W (i + j + 2)) =
      ∑ k ∈ Finset.range 578559,
        (if k = 0 then 0 else (refinedSplineConvCoeff (k - 1) : ℝ)) * W (k + 1) := by
  rw [← Finset.sum_product _ _ (fun ij : ℕ × ℕ ↦
    ((refinedSplineSample (ij.1 + 1) * refinedSplineSample (ij.2 + 1) : ℤ) : ℝ) *
      W (ij.1 + ij.2 + 2))]
  exact spline_regroup (fun i ↦ refinedSplineSample (i + 1)) 289278 (fun k ↦ W (k + 1))

/-- The appendix's fixed grid spline is the integral convolution of the
fixed staircase with itself, including at grid knots. -/
theorem fixed_spline_eq_integral (u : ℝ) :
    fixedSpline u = ∫ v : ℝ, fixedSplineStaircase v * fixedSplineStaircase (u - v) := by
  let W (k : ℕ) := splineGridHat (1280 * (u + 13 / 2) - k)
  let C : ℝ := 1280 * (10 ^ 15 : ℝ) ^ 2
  have h := spline_regroup splineSample 36159 W
  change _ = ∑ k ∈ Finset.range 72321, _ at h
  have hf (k : ℕ) :
    ((if k = 0 then 0 else (splineConvCoeff (k - 1) : ℝ)) * W k) / C = splineGridValue k * W k := by
    by_cases hk : k = 0
    · rw [ite_eq_left hk, zero_mul, zero_div, splineGridValue, ite_eq_left hk, zero_mul]
    · rw [ite_eq_right hk, splineGridValue, ite_eq_right hk, mul_div_right_comm]
  simp only [fixedSplineStaircase, spline_integral_as_pairs, fixedSpline]
  change
    (∑ k ∈ Finset.range 72321, splineGridValue k * W k) =
      ∑ ij ∈ Finset.range 36160 ×ˢ Finset.range 36160,
        ((splineSample ij.1 * splineSample ij.2 : ℤ) : ℝ) / C * W (ij.1 + ij.2 + 1)
  simp only [← mul_div_right_comm, ← Finset.sum_div]
  rw [h, Finset.sum_div]
  exact Finset.sum_congr rfl (fun k _ ↦ (hf k).symm)

/-- Two grid cells with different indices are disjoint. The half-open
convention ensures disjointness even when the cells share a grid knot. -/
private theorem spline_cells_disjoint {i j : ℕ} (hne : i ≠ j) :
    Disjoint (Set.Ico ((i : ℝ) / 1280 - 13 / 4) ((i : ℝ) / 1280 - 13 / 4 + 1 / 1280))
      (Set.Ico ((j : ℝ) / 1280 - 13 / 4) ((j : ℝ) / 1280 - 13 / 4 + 1 / 1280)) := by
  refine Set.disjoint_left.mpr (fun v hi hj ↦ ?_)
  rcases lt_or_gt_of_ne hne with hij | hji
  · have h : (i : ℝ) + 1 ≤ j := by exact_mod_cast Nat.succ_le_of_lt hij
    exact (not_lt_of_ge hj.1) (hi.2.trans_le (by linarith only [h]))
  · have h : (j : ℝ) + 1 ≤ i := by exact_mod_cast Nat.succ_le_of_lt hji
    exact (not_lt_of_ge hi.1) (hj.2.trans_le (by linarith only [h]))

/-- The square of a finite staircase is the staircase of the squared heights.
Integrating cell by cell gives the sample square sum times the cell width. -/
private theorem integral_staircase_sq (N : ℕ) :
    (∫ v : ℝ, splineStaircase N v ^ 2) =
      ∑ i ∈ Finset.range N, (splineSample i : ℝ) ^ 2 / (1280 * (10 ^ 15 : ℝ) ^ 2) := by
  let box (i : ℕ) := splineBox (1 / 1280) ((i : ℝ) / 1280 - 13 / 4) ((splineSample i : ℝ) / 10 ^ 15)
  have hsq (v : ℝ) : splineStaircase N v ^ 2 = ∑ i ∈ Finset.range N, box i v ^ 2 := by
    rw [splineStaircase, sq, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    change box i v * (∑ j ∈ Finset.range N, box j v) = box i v ^ 2
    rw [Finset.mul_sum, Finset.sum_eq_single_of_mem i hi (fun j _ hji ↦ ?_), sq]
    have hd := spline_cells_disjoint hji.symm
    dsimp only [box, splineBox]
    by_cases hi : v ∈ Set.Ico ((i : ℝ) / 1280 - 13 / 4) ((i : ℝ) / 1280 - 13 / 4 + 1 / 1280)
    · have hj := fun hj ↦ Set.disjoint_left.mp hd hi hj
      rw [Set.indicator_of_notMem hj, mul_zero]
    · rw [Set.indicator_of_notMem hi, zero_mul]
  have hbox (i : ℕ) :
    (fun v ↦ box i v ^ 2) =
      (Set.Ico ((i : ℝ) / 1280 - 13 / 4) ((i : ℝ) / 1280 - 13 / 4 + 1 / 1280)).indicator
        (fun _ ↦ ((splineSample i : ℝ) / 10 ^ 15) ^ 2) := by
    ext v
    simp only [box, splineBox, Set.indicator_apply]
    split
    · rfl
    · rw [zero_pow (by decide : (2 : ℕ) ≠ 0)]
  have hint (i : ℕ) : MeasureTheory.Integrable (fun v ↦ box i v ^ 2) := by
    rw [hbox]
    apply MeasureTheory.integrable_indicator_iff measurableSet_Ico |>.2
    exact
      MeasureTheory.integrableOn_const
        (by
          rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)
  simp only [hsq]
  rw [MeasureTheory.integral_finsetSum _ (fun i _ ↦ hint i)]
  apply Finset.sum_congr rfl
  intro i _
  rw [hbox, MeasureTheory.integral_indicator_const _ measurableSet_Ico,
    MeasureTheory.measureReal_def, Real.volume_Ico, add_sub_cancel_left,
    ENNReal.toReal_ofReal (by norm_num only), smul_eq_mul]
  ring

/-- The squared integral norm of the fixed staircase is an exact scaled
integer sample sum. This identifies the normalization in the spline estimates. -/
theorem fixed_spline_norm_sq :
    (∫ v : ℝ, fixedSplineStaircase v ^ 2) =
      ((∑ i ∈ Finset.range 36160, splineSample i ^ 2 : ℤ) : ℝ) / (1280 * (10 ^ 15 : ℝ) ^ 2) := by
  simp only [fixedSplineStaircase, integral_staircase_sq, Int.cast_sum, Int.cast_pow,
    Finset.sum_div]

/-- The squared integral norm of the staircase, used in the conductor term. -/
@[expose]
noncomputable def fixedSplineNormSq : ℝ :=
  ∫ v : ℝ, fixedSplineStaircase v ^ 2

/-- The first 8192 cells alone give more than 2.03 in the squared integral
norm. Further cells can only add nonnegative mass. -/
theorem fixed_spline_norm_sq_gt : 2.03 < fixedSplineNormSq := by
  have hprefix :
    (∑ i ∈ Finset.range 8192, splineSample i ^ 2) ≤ ∑ i ∈ Finset.range 36160, splineSample i ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by decide))
      (fun i _ _ ↦ sq_nonneg (splineSample i))
  rw [spline_prefix_square_sum] at hprefix
  have hreal :
    (2603041683031632791118235272098254 : ℝ) ≤
      ((∑ i ∈ Finset.range 36160, splineSample i ^ 2 : ℤ) : ℝ) := by
    exact_mod_cast hprefix
  rw [fixedSplineNormSq, fixed_spline_norm_sq]
  calc
    _ < (2603041683031632791118235272098254 : ℝ) / (1280 * (10 ^ 15 : ℝ) ^ 2) := by norm_num only
    _ ≤ _ := div_le_div_of_nonneg_right hreal (by norm_num only)

/-- The Laplace-weighted mass of the signed envelope at exponent (-1/2).
This is the main-term coefficient of the envelope prime sum. -/
@[expose]
noncomputable def fixedSplineMass : ℝ :=
  ∫ u : ℝ, Real.exp (-u / 2) * fixedSplineEnvelope u

/-- Append the next staircase sample. In the decay region, use the previous
array entry so that evaluating a prefix does not restart the recurrence. -/
private def pushSplineSample (xs : Array ℤ) (i : ℕ) : Array ℤ :=
  xs.push (if i ≤ 8320 then splineSample i else (5119 * xs[i - 1]?.getD 0 + 2560) / 5121)

/-- Generate a prefix by traversing the sample indices once in order. -/
private def splineSamplePrefix (n : ℕ) : Array ℤ :=
  (List.range n).foldl pushSplineSample #[]

/-- Appending one index extends the cached prefix by one sample. -/
private theorem spline_sample_prefix_succ (n : ℕ) :
    splineSamplePrefix (n + 1) = pushSplineSample (splineSamplePrefix n) n := by
  rw [splineSamplePrefix, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rfl

/-- The prefix has one entry for every processed grid index. -/
private theorem spline_sample_prefix_size (n : ℕ) : (splineSamplePrefix n).size = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [spline_sample_prefix_succ, pushSplineSample, Array.size_push, ih]

/-- Every cached entry agrees with the original sample, including the first
decay step from the final cubic knot. -/
private theorem spline_sample_prefix_get {n i : ℕ} (hn : n ≤ 36160) (hi : i < n) :
    (splineSamplePrefix n)[i]? = some (splineSample i) := by
  induction n generalizing i with
  | zero => exact (Nat.not_lt_zero _ hi).elim
  | succ n ih =>
    have hn' : n ≤ 36160 := (Nat.le_succ n).trans hn
    rw [spline_sample_prefix_succ, pushSplineSample, Array.getElem?_push, spline_sample_prefix_size]
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
    · rw [ite_eq_right hlt.ne, ih hn' hlt]
    · rw [ite_eq_left rfl]
      by_cases h : i ≤ 8320
      · rw [ite_eq_left h]
      · have hdec : 8320 ≤ i - 1 := Nat.le_sub_of_add_le (Nat.lt_of_not_ge h)
        have hi₀ := (by decide : 0 < 8320).trans (Nat.lt_of_not_ge h)
        have hlt : i - 1 < i := Nat.sub_lt hi₀ Nat.one_pos
        have hs : i - 1 + 1 = i := Nat.sub_add_cancel hi₀
        rw [ite_eq_right h, ih hn' hlt, Option.getD_some]
        have hstep : i - 1 + 1 < 36160 := hs.trans_lt ((Nat.lt_succ_self i).trans_le hn)
        rw [← spline_sample_decay hdec hstep, hs]

/-- The fixed table of all staircase numerators, shared by coefficient
evaluations and the square sum. -/
private def fixedSplineSampleCache : Array ℤ :=
  splineSamplePrefix 36160

/-- Evaluate one convolution coefficient with the staircase sampled once,
using array lookups for both factors in each summand. -/
def splineCachedConvCoeff (k : ℕ) : ℤ :=
  let xs := fixedSplineSampleCache
  ∑ i ∈ Finset.Icc (k - 36159) (min k 36159), xs[i]?.getD 0 * xs[k - i]?.getD 0

/-- Cached convolution computes the same integer as the mathematical
convolution. Both indices of every summand lie in the cached range. -/
theorem spline_cached_conv_eq (k : ℕ) : splineCachedConvCoeff k = splineConvCoeff k := by
  rw [splineCachedConvCoeff, fixedSplineSampleCache, splineConvCoeff]
  apply Finset.sum_congr rfl
  intro i hi
  obtain ⟨hl, hr⟩ := Finset.mem_Icc.mp hi
  have hi' := Nat.lt_succ_of_le ((le_min_iff.mp hr).2)
  have hk : k ≤ 36159 + i := by
    rw [Nat.add_comm]; exact Nat.sub_le_iff_le_add.mp hl
  have hj' := Nat.lt_succ_of_le (Nat.sub_le_iff_le_add.mpr hk)
  rw [spline_sample_prefix_get le_rfl hi', spline_sample_prefix_get le_rfl hj', Option.getD_some,
    Option.getD_some]

/-- Append the sum of the first `i + 1` samples to the prefix table. -/
private def pushSplineTotal (totals : Array ℤ) (i : ℕ) : Array ℤ :=
  totals.push (totals[i]?.getD 0 + fixedSplineSampleCache[i]?.getD 0)

/-- Cache the sample prefix sums, including the empty sum at index zero. -/
private def splinePrefixTotals (n : ℕ) : Array ℤ :=
  (List.range n).foldl pushSplineTotal #[0]

/-- A prefix table extends by one new sum when one sample is processed. -/
private theorem spline_prefix_totals_succ (n : ℕ) :
    splinePrefixTotals (n + 1) = pushSplineTotal (splinePrefixTotals n) n := by
  rw [splinePrefixTotals, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rfl

/-- Each prefix length from zero to `n` is stored in the table. -/
private theorem spline_prefix_totals_size (n : ℕ) : (splinePrefixTotals n).size = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [spline_prefix_totals_succ, pushSplineTotal, Array.size_push, ih]

/-- Read a prefix sum from the table. The result agrees with the sum of
the mathematical samples up to that prefix length. -/
private theorem spline_prefix_totals_get {n i : ℕ} (hn : n ≤ 36160) (hi : i ≤ n) :
    (splinePrefixTotals n)[i]? = some (∑ j ∈ Finset.range i, splineSample j) := by
  induction n generalizing i with
  | zero =>
    rw [Nat.le_zero.mp hi, Finset.sum_range_zero]
    rfl
  | succ n ih =>
    have hn' : n ≤ 36160 := (Nat.le_succ n).trans hn
    rw [spline_prefix_totals_succ, pushSplineTotal, Array.getElem?_push, spline_prefix_totals_size]
    rcases lt_or_eq_of_le hi with hl | rfl
    · rw [ite_eq_right hl.ne, ih hn' (Nat.le_of_lt_succ hl)]
    · rw [ite_eq_left rfl, ih hn' le_rfl, fixedSplineSampleCache,
        spline_sample_prefix_get le_rfl ((Nat.lt_succ_self n).trans_le hn), Option.getD_some,
        Option.getD_some, Finset.sum_range_succ]

/-- Encode a finite sample prefix by Horner evaluation in ascending digit
order. The fold avoids computing a separate power of the base for each digit. -/
private def packSplineDigits (B n : ℕ) (d : ℕ → ℕ) : ℕ :=
  (List.range n).foldr (fun i acc ↦ d i + B * acc) 0

/-- The Horner encoding equals the finite sum of digits times base powers. -/
private theorem pack_spline_digits_eq (B n : ℕ) (d : ℕ → ℕ) :
    packSplineDigits B n d = ∑ i ∈ Finset.range n, d i * B ^ i := by
  induction n generalizing d with
  | zero => rfl
  | succ n ih =>
    rw [packSplineDigits, List.range_succ_eq_map, List.foldr_cons, List.foldr_map]
    change d 0 + B * packSplineDigits B n (fun i ↦ d (i + 1)) = _
    rw [ih, Finset.sum_range_succ', pow_zero, mul_one, add_comm (d 0), Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [pow_succ]
    ac_rfl

/-- Pack the shifted fixed samples using the shared sample table. -/
private def splinePackedSamples (B : ℕ) (offset : ℤ) : ℕ :=
  packSplineDigits B 36160 (fun i ↦ (fixedSplineSampleCache[i]?.getD 0 + offset).toNat)

/-- Concatenate two little-endian sample blocks, shifting only the block
with larger indices. This lets checked packed blocks be combined arithmetically. -/
private theorem pack_spline_digits_append (B m n : ℕ) (d : ℕ → ℕ) :
    packSplineDigits B (m + n) d =
      packSplineDigits B m d + B ^ m * packSplineDigits B n (fun j ↦ d (m + j)) := by
  simp only [pack_spline_digits_eq]
  rw [Finset.sum_range_add, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [pow_add]
  ac_rfl

/-- Pack base-`2^w` digits in a balanced tree. Leaves use Horner
evaluation, and each internal node shifts its upper half as one block. -/
private def packSplineTree (w : ℕ) : ℕ → ℕ → (ℕ → ℕ) → ℕ
  | 0, n, digit => packSplineDigits (2 ^ w) n digit
  | fuel + 1, n, digit =>
    let m := n / 2
    packSplineTree w fuel m digit +
      (packSplineTree w fuel (n - m) (fun i ↦ digit (m + i)) <<< (w * m))

/-- Balanced packing preserves the little-endian digit representation. -/
private theorem pack_spline_tree_eq (w fuel n : ℕ) (digit : ℕ → ℕ) :
    packSplineTree w fuel n digit = packSplineDigits (2 ^ w) n digit := by
  induction fuel generalizing n digit with
  | zero => rfl
  | succ fuel ih =>
    let m := n / 2
    have hm : m ≤ n := Nat.div_le_self _ _
    rw [packSplineTree]
    change
      packSplineTree w fuel m digit +
          (packSplineTree w fuel (n - m) (fun i ↦ digit (m + i)) <<< (w * m)) =
        _
    rw [ih, ih, Nat.shiftLeft_eq, pow_mul]
    rw [mul_comm (packSplineDigits (2 ^ w) (n - m) _), ← pack_spline_digits_append,
      Nat.add_sub_of_le hm]

/-- Encode the fixed refined grid with the certified 200-bit digits.
Twelve tree levels keep the Horner blocks short. -/
@[irreducible]
private def refinedPackedWord : ℕ :=
  packSplineTree 200 12 289279 (fun i ↦ (refinedSplineCachedSample i + 10 ^ 27).toNat)

/-- The executable word encodes exactly the declared refined sample sequence. -/
private theorem refined_packed_word_eq :
    refinedPackedWord =
      ∑ i ∈ Finset.range 289279,
        (refinedSplineSample (i + 1) + 10 ^ 27).toNat * (2 ^ 200 : ℕ) ^ i := by
  unfold refinedPackedWord
  exact
    (pack_spline_tree_eq _ _ _ _).trans
      ((pack_spline_digits_eq _ _ _).trans
        (Finset.sum_congr rfl
          (fun i hi ↦ by rw [refined_spline_cached_sample_eq (Finset.mem_range.mp hi)])))

/-- Append the sum of the first `i + 1` samples to the prefix table. -/
private def pushRefinedTotal (totals : Array ℤ) (i : ℕ) : Array ℤ :=
  totals.push (totals[i]?.getD 0 + refinedSplineCachedSample i)

/-- Cache the sample prefix sums, including the empty sum at index zero. -/
private def refinedPrefixTotals (n : ℕ) : Array ℤ :=
  (List.range n).foldl pushRefinedTotal #[0]

/-- A prefix table extends by one new sum when one sample is processed. -/
private theorem refined_prefix_totals_succ (n : ℕ) :
    refinedPrefixTotals (n + 1) = pushRefinedTotal (refinedPrefixTotals n) n := by
  rw [refinedPrefixTotals, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rfl

/-- Each prefix length from zero to `n` is stored in the table. -/
private theorem refined_prefix_totals_size (n : ℕ) : (refinedPrefixTotals n).size = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [refined_prefix_totals_succ, pushRefinedTotal, Array.size_push, ih]

/-- Read a prefix sum from the table. The result agrees with the sum of
the mathematical samples up to that prefix length. -/
private theorem refined_prefix_totals_get {n i : ℕ} (hn : n ≤ 289279) (hi : i ≤ n) :
    (refinedPrefixTotals n)[i]? = some (∑ j ∈ Finset.range i, refinedSplineSample (j + 1)) := by
  induction n generalizing i with
  | zero =>
    rw [Nat.le_zero.mp hi, Finset.sum_range_zero]
    rfl
  | succ n ih =>
    have hn' : n ≤ 289279 := (Nat.le_succ n).trans hn
    rw [refined_prefix_totals_succ, pushRefinedTotal, Array.getElem?_push,
      refined_prefix_totals_size]
    rcases lt_or_eq_of_le hi with hl | rfl
    · rw [ite_eq_right hl.ne, ih hn' (Nat.le_of_lt_succ hl)]
    · rw [ite_eq_left rfl, ih hn' le_rfl,
        refined_spline_cached_sample_eq ((Nat.lt_succ_self n).trans_le hn), Option.getD_some,
        Finset.sum_range_succ]

/-- The shared packed square, computed once before extracting its digits. -/
@[irreducible]
private def refinedPackedSquare : { n : ℕ // n = refinedPackedWord ^ 2 } :=
  ⟨_, rfl⟩

/-- The executable square equals the square of the packed digit sum. -/
private theorem refined_packed_square_eq :
    refinedPackedSquare.val =
      (∑ i ∈ Finset.range 289279,
          (refinedSplineSample (i + 1) + 10 ^ 27).toNat * (2 ^ 200 : ℕ) ^ i) ^
        2 := by
  exact refinedPackedSquare.property.trans (congrArg (fun n : ℕ ↦ n ^ 2) refined_packed_word_eq)

/-- Look up a partial sum in the one-pass table. -/
@[irreducible]
private def refinedPrefixSum (i : ℕ) : ℤ :=
  (refinedPrefixTotals 289279)[i]?.getD 0

/-- Each in-range partial sum agrees with the specification. -/
private theorem refined_prefix_sum_eq {i : ℕ} (hi : i ≤ 289279) :
    refinedPrefixSum i = ∑ j ∈ Finset.range i, refinedSplineSample (j + 1) := by
  unfold refinedPrefixSum
  exact congrArg (fun a : Option ℤ ↦ a.getD 0) (refined_prefix_totals_get le_rfl hi)

/-- Read an interior convolution coefficient with one digit extraction
and two prefix lookups. Out-of-range indices have value zero. -/
def refinedSplinePackedCoeff (k : ℕ) : ℤ :=
  if k < 578557 then
    let l := k - 289278
    let h := min k 289278 + 1
    let digit : ℕ := (refinedPackedSquare.val >>> (200 * k)) &&& (2 ^ 200 - 1)
    (digit : ℤ) -
      (2 * 10 ^ 27 * (refinedPrefixSum h - refinedPrefixSum l) + ((h - l : ℕ) : ℤ) * (10 ^ 27) ^ 2)
  else 0

/-- The executable extraction agrees with the signed convolution
throughout the entire grid of interior coefficients. -/
theorem refined_spline_packed_coeff_eq {k : ℕ} (hk : k < 578557) :
    refinedSplinePackedCoeff k = refinedSplineConvCoeff k := by
  have hh : min k 289278 + 1 ≤ 289279 := Nat.succ_le_succ (min_le_right _ _)
  have hl : k - 289278 ≤ 289279 := Nat.sub_le_of_le_add ((Nat.le_of_lt_succ hk).trans (by decide))
  have h := refined_conv_base200 hk
  dsimp only at h
  rw [← refined_packed_square_eq, ← refined_prefix_sum_eq hh, ← refined_prefix_sum_eq hl] at h
  rw [refinedSplinePackedCoeff, ite_eq_left hk, Nat.and_two_pow_sub_one_eq_mod,
    Nat.shiftRight_eq_div_pow, pow_mul]
  exact h.symm

/-- Both the packed and direct convolutions vanish past the final digit. -/
theorem refined_spline_packed_eq (k : ℕ) :
    refinedSplinePackedCoeff k = refinedSplineConvCoeff k := by
  by_cases hk : k < 578557
  · exact refined_spline_packed_coeff_eq hk
  · have h : min k 289278 < k - 289278 :=
      (min_le_right _ _).trans_lt
        ((Nat.lt_sub_iff_add_lt).mpr
          (lt_of_lt_of_le (by decide : 289278 + 289278 < 578557) (Nat.le_of_not_gt hk)))
    rw [refinedSplinePackedCoeff, ite_eq_right hk, refinedSplineConvCoeff,
      Finset.Icc_eq_empty_of_lt h, Finset.sum_empty]

/-- Compute the four cell controls using the shared packed square. -/
def refinedSplinePackedControls (j : ℕ) : ℤ × ℤ × ℤ × ℤ :=
  let coeff (i : ℕ) := if i < 3 then 0 else refinedSplinePackedCoeff (i - 3)
  let u := coeff j
  let v := coeff (j + 1)
  let w := coeff (j + 2)
  let z := coeff (j + 3)
  (u + 4 * v + w, 4 * v + 2 * w, 2 * v + 4 * w, v + 4 * w + z)

/-- Packed evaluation returns the exact Bernstein controls of every cell,
including the leading and trailing zero padding. -/
theorem refined_spline_packed_controls_eq (j : ℕ) :
    refinedSplinePackedControls j = refinedSplineControls j := by
  rw [refined_spline_controls_eq]
  simp only [refinedSplinePackedControls, refined_spline_packed_eq]

/-- Replace the cached digits by the mathematical samples in the packed word. -/
private theorem spline_packed_samples_eq (B : ℕ) (offset : ℤ) :
    splinePackedSamples B offset =
      packSplineDigits B 36160 (fun i ↦ (splineSample i + offset).toNat) := by
  simp only [splinePackedSamples, pack_spline_digits_eq]
  apply Finset.sum_congr rfl
  intro i hi
  rw [fixedSplineSampleCache, spline_sample_prefix_get le_rfl (Finset.mem_range.mp hi),
    Option.getD_some]

/-- Subtract the offset terms from an extracted digit using the prefix table. -/
private def splineCorrectDigit (offset : ℤ) (digit k : ℕ) : ℤ :=
  let totals := splinePrefixTotals 36160
  let l := k - 36159
  let h := min k 36159 + 1
  (digit : ℤ) -
    (2 * offset * (totals[h]?.getD 0 - totals[l]?.getD 0) + ((h - l : ℕ) : ℤ) * offset ^ 2)

/-- For carry-free shifted input, the executable coefficient decoder agrees
with the signed convolution. -/
private theorem spline_decode_coeff_eq {B M k square : ℕ} {offset : ℤ} (hk : k < 72319)
    (hB : 36160 * M ^ 2 < B) (hlo : ∀ i < 36160, 0 ≤ splineSample i + offset)
    (hhi : ∀ i < 36160, (splineSample i + offset).toNat ≤ M)
    (hsq : square = splinePackedSamples B offset ^ 2) :
    splineCorrectDigit offset (square / B ^ k % B) k = splineConvCoeff k := by
  have hl : k - 36159 ≤ 36160 := Nat.sub_le_of_le_add ((Nat.le_of_lt_succ hk).trans (by decide))
  rw [splineCorrectDigit, hsq, spline_packed_samples_eq, pack_spline_digits_eq]
  dsimp only
  rw [spline_prefix_totals_get le_rfl (Nat.succ_le_succ (min_le_right k 36159)),
    spline_prefix_totals_get le_rfl hl, Option.getD_some, Option.getD_some]
  exact (spline_conv_from_packed_prefix hk hB hlo hhi).symm

/-- Sum the squares of the cached staircase numerators. This evaluates the
integer numerator in the squared integral norm. -/
def splineCachedSquareSum : ℤ :=
  ∑ i ∈ Finset.range 36160, (fixedSplineSampleCache[i]?.getD 0) ^ 2

/-- The squared integral norm is the cached square sum over the same scale
as the original staircase normalization. -/
theorem fixed_spline_norm_cached :
    fixedSplineNormSq = (splineCachedSquareSum : ℝ) / (1280 * (10 ^ 15 : ℝ) ^ 2) := by
  have hsum : splineCachedSquareSum = ∑ i ∈ Finset.range 36160, splineSample i ^ 2 := by
    rw [splineCachedSquareSum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [fixedSplineSampleCache, spline_sample_prefix_get le_rfl (Finset.mem_range.mp hi),
      Option.getD_some]
  rw [fixedSplineNormSq, fixed_spline_norm_sq, hsum]

/-- Run a bounded block of the decay recurrence. The result contains the
sum of squares of the visited heights and the first height after the block. -/
private def splineDecayBlock : ℕ → ℤ → ℤ × ℤ
  | 0, a => (0, a)
  | n + 1, a =>
    let tail := splineDecayBlock n ((5119 * a + 2560) / 5121)
    (a ^ 2 + tail.1, tail.2)

/-- Two adjacent runs give the same sum and ending height as one longer run. -/
private theorem spline_decay_block_append (m n : ℕ) (a : ℤ) :
    splineDecayBlock (m + n) a =
      let first := splineDecayBlock m a
      let second := splineDecayBlock n first.2
      (first.1 + second.1, second.2) := by
  induction m generalizing a with
  | zero => simp only [splineDecayBlock, zero_add, Prod.eta]
  | succ m ih =>
    rw [Nat.succ_add]
    simp only [splineDecayBlock, ih, add_assoc]

/-- For a decay block that ends at a valid sample, the recurrence evaluates
the mathematical square sum and returns that ending sample. -/
private theorem spline_decay_block_spec {m n : ℕ} (hm : 8320 ≤ m) (hn : m + n < 36160) :
    splineDecayBlock n (splineSample m) =
      ((∑ j ∈ Finset.range n, splineSample (m + j) ^ 2), splineSample (m + n)) := by
  induction n generalizing m with
  | zero => simp only [splineDecayBlock, Finset.range_zero, Finset.sum_empty, Nat.add_zero]
  | succ n
    ih =>
    have hnext : m + 1 + n < 36160 := by
      rw [Nat.add_right_comm]; exact hn
    have hm' : 8320 ≤ m + 1 := hm.trans (Nat.le_succ m)
    rw [splineDecayBlock, ← spline_sample_decay hm ((Nat.le_add_right _ _).trans_lt hnext),
      ih hm' hnext]
    simp only [Finset.sum_range_succ', Nat.add_zero, Nat.add_assoc, Nat.add_comm 1]
    rw [add_comm (splineSample m ^ 2)]

/-- Pack a decay block from a starting height, applying the rounded
recurrence only between digits of this block. -/
private def packSplineDecay (B : ℕ) (offset : ℤ) : ℕ → ℤ → ℕ
  | 0, _ => 0
  | n + 1, a => (a + offset).toNat + B * packSplineDecay B offset n ((5119 * a + 2560) / 5121)

/-- In the decay region, packing from the starting height agrees with
packing the corresponding mathematical samples. -/
private theorem pack_spline_decay_eq (B : ℕ) (offset : ℤ) {m n : ℕ} (hm : 8320 ≤ m)
    (hn : m + n ≤ 36160) :
    packSplineDecay B offset n (splineSample m) =
      packSplineDigits B n (fun i ↦ (splineSample (m + i) + offset).toNat) := by
  induction n generalizing m with
  | zero => rfl
  | succ n
    ih =>
    rw [packSplineDecay, packSplineDigits, List.range_succ_eq_map, List.foldr_cons, List.foldr_map]
    simp only [Nat.add_zero]
    cases n with
    | zero => rfl
    | succ
      n =>
      have hn' : m + 1 + (n + 1) ≤ 36160 := by
        rw [Nat.add_right_comm]; exact hn
      have hstep : m + 1 < 36160 := (Nat.lt_add_of_pos_right (Nat.zero_lt_succ n)).trans_le hn'
      rw [← spline_sample_decay hm hstep, ih (hm.trans (Nat.le_succ m)) hn']
      simp only [packSplineDigits, Nat.succ_add, Nat.add_succ]

/-- Combine checked packed decay blocks using the next height from the first
block. This preserves the packed digits as well as the starting index. -/
private theorem pack_spline_decay_append (B : ℕ) (offset : ℤ) (m n : ℕ) (a : ℤ) :
    packSplineDecay B offset (m + n) a =
      packSplineDecay B offset m a +
        B ^ m * packSplineDecay B offset n (splineDecayBlock m a).2 := by
  induction m generalizing a with
  | zero => simp only [packSplineDecay, splineDecayBlock, zero_add, pow_zero, one_mul]
  | succ m ih =>
    rw [Nat.succ_add, packSplineDecay, ih, pow_succ]
    simp only [packSplineDecay, splineDecayBlock]
    ring

/-- Check the first packed decay digits and the next starting height.
The short computation avoids reducing the full cached sample table. -/
private theorem spline_packed_decay_first :
    packSplineDecay (2 ^ 136) (10 ^ 17) 2 304665448000000 =
        0x1645a741d2eb11500000000000000000001645a8fd157aa00 ∧
      (splineDecayBlock 2 304665448000000).2 = 304427521068034 := by
  decide +kernel

/-- Split the cached packed word at the cubic-to-decay transition. The
decay part may now be checked independently in blocks with explicit seeds. -/
private theorem spline_packed_word_split (B : ℕ) (offset : ℤ) :
    splinePackedSamples B offset =
      packSplineDigits B 8320 (fun i ↦ (splineSample i + offset).toNat) +
        B ^ 8320 * packSplineDecay B offset 27840 304665448000000 := by
  have h := pack_spline_decay_eq B offset (m := 8320) (n := 27840) le_rfl (by decide)
  rw [spline_sample_last_knot] at h
  rw [spline_packed_samples_eq, show (36160 : ℕ) = 8320 + 27840 from rfl, pack_spline_digits_append,
    ← h]

/-- Combine two checked runs while keeping their numeric endpoint
equalities separate from reduction of the recurrence. -/
private theorem spline_decay_block_join {m n : ℕ} {a b c x y : ℤ}
    (h₁ : splineDecayBlock m a = (x, b)) (h₂ : splineDecayBlock n b = (y, c)) :
    splineDecayBlock (m + n) a = (x + y, c) := by
  rw [spline_decay_block_append, h₁]
  dsimp only
  rw [h₂]

/-- Checked square sum and endpoint for 2048 consecutive decay steps. -/
private theorem spline_decay_certificate_0 :
    splineDecayBlock 2048 304665448000000 =
      (94860457493758413736287382191873, 136895008759578) := by
  have h0 :
    splineDecayBlock 256 304665448000000 = (21545180780793445443148564916452, 275672696982544) := by
    decide +kernel
  have h1 :
    splineDecayBlock 256 275672696982544 = (17639702040999377035527272773636, 249438971043515) := by
    decide +kernel
  have h2 :
    splineDecayBlock 256 249438971043515 = (14442166499370105003472225231555, 225701714229567) := by
    decide +kernel
  have h3 :
    splineDecayBlock 256 225701714229567 = (11824245824036806013815188814133, 204223356090091) := by
    decide +kernel
  have h4 :
    splineDecayBlock 256 204223356090091 = (9680873663473488680747610876533, 184788933992226) := by
    decide +kernel
  have h5 :
    splineDecayBlock 256 184788933992226 = (7926028964791236849274345042678, 167203941702530) := by
    decide +kernel
  have h6 :
    splineDecayBlock 256 167203941702530 = (6489283646758274530824614656432, 151292382703179) := by
    decide +kernel
  have h7 :
    splineDecayBlock 256 151292382703179 = (5312976073535680179477559880454, 136895008759578) := by
    decide +kernel
  have hjoin :=
    spline_decay_block_join h0
      (spline_decay_block_join h1
        (spline_decay_block_join h2
          (spline_decay_block_join h3
            (spline_decay_block_join h4
              (spline_decay_block_join h5 (spline_decay_block_join h6 (h7)))))))
  simpa only [Nat.reduceAdd, Int.reduceAdd] using hjoin

/-- Checked square sum and endpoint for 2048 consecutive decay steps. -/
private theorem spline_decay_certificate_1 :
    splineDecayBlock 2048 136895008759578 = (19151995673722718085603534495239, 61510891853042) := by
  have h0 :
    splineDecayBlock 256 136895008759578 = (4349896890708800434815106409260, 123867726110524) := by
    decide +kernel
  have h1 :
    splineDecayBlock 256 123867726110524 = (3561394348084534395314056005809, 112080153329313) := by
    decide +kernel
  have h2 :
    splineDecayBlock 256 112080153329313 = (2915823069199521476320606359220, 101414316422615) := by
    decide +kernel
  have h3 :
    splineDecayBlock 256 101414316422615 = (2387274011216693024305055360179, 91763468107035) := by
    decide +kernel
  have h4 :
    splineDecayBlock 256 91763468107035 = (1954534644036228805973239140426, 83031019446421) := by
    decide +kernel
  have h5 :
    splineDecayBlock 256 83031019446421 = (1600237616959502740132882517933, 75129573157268) := by
    decide +kernel
  have h6 :
    splineDecayBlock 256 75129573157268 = (1310163745905130894924897699583, 67980048907321) := by
    decide +kernel
  have h7 :
    splineDecayBlock 256 67980048907321 = (1072671347612306313817691002829, 61510891853042) := by
    decide +kernel
  have hjoin :=
    spline_decay_block_join h0
      (spline_decay_block_join h1
        (spline_decay_block_join h2
          (spline_decay_block_join h3
            (spline_decay_block_join h4
              (spline_decay_block_join h5 (spline_decay_block_join h6 (h7)))))))
  simpa only [Nat.reduceAdd, Int.reduceAdd] using hjoin

/-- Checked square sum and endpoint for 2048 consecutive decay steps. -/
private theorem spline_decay_certificate_2 :
    splineDecayBlock 2048 61510891853042 = (3866721160504180671028698633994, 27638625037086) := by
  have h0 :
    splineDecayBlock 256 61510891853042 = (878229018002357903069132341948, 55657356494624) := by
    decide +kernel
  have h1 :
    splineDecayBlock 256 55657356494624 = (719033103455368366647088285327, 50360858681263) := by
    decide +kernel
  have h2 :
    splineDecayBlock 256 50360858681263 = (588694512782883131764780060284, 45568389281286) := by
    decide +kernel
  have h3 :
    splineDecayBlock 256 45568389281286 = (481982300557878004063185772851, 41231983648907) := by
    decide +kernel
  have h4 :
    splineDecayBlock 256 41231983648907 = (394613730902351768279945853393, 37308241577929) := by
    decide +kernel
  have h5 :
    splineDecayBlock 256 37308241577929 = (323082396254839538458046755623, 33757892937903) := by
    decide +kernel
  have h6 :
    splineDecayBlock 256 33757892937903 = (264517492919196267844193755263, 30545404645429) := by
    decide +kernel
  have h7 :
    splineDecayBlock 256 30545404645429 = (216568605629305690902325809305, 27638625037086) := by
    decide +kernel
  have hjoin :=
    spline_decay_block_join h0
      (spline_decay_block_join h1
        (spline_decay_block_join h2
          (spline_decay_block_join h3
            (spline_decay_block_join h4
              (spline_decay_block_join h5 (spline_decay_block_join h6 (h7)))))))
  simpa only [Nat.reduceAdd, Int.reduceAdd] using hjoin

/-- Checked square sum and endpoint for 2048 consecutive decay steps. -/
private theorem spline_decay_certificate_3 :
    splineDecayBlock 2048 27638625037086 = (780677522478587974012836593217, 12418834631209) := by
  have h0 :
    splineDecayBlock 256 27638625037086 = (177311377128963270220350932601, 25008462084820) := by
    decide +kernel
  have h1 :
    splineDecayBlock 256 25008462084820 = (145170276956884801582786570886, 22628592233104) := by
    decide +kernel
  have h2 :
    splineDecayBlock 256 22628592233104 = (118855369875191485219262055306, 20475196943960) := by
    decide +kernel
  have h3 :
    splineDecayBlock 256 20475196943960 = (97310546237831578695573224084, 18526724312995) := by
    decide +kernel
  have h4 :
    splineDecayBlock 256 18526724312995 = (79671136601116693001618063898, 16763673370716) := by
    decide +kernel
  have h5 :
    splineDecayBlock 256 16763673370716 = (65229209502104717717869261929, 15168398910270) := by
    decide +kernel
  have h6 :
    splineDecayBlock 256 15168398910270 = (53405159682558234312672930144, 13724934888256) := by
    decide +kernel
  have h7 :
    splineDecayBlock 256 13724934888256 = (43724446493937193262703554369, 12418834631209) := by
    decide +kernel
  have hjoin :=
    spline_decay_block_join h0
      (spline_decay_block_join h1
        (spline_decay_block_join h2
          (spline_decay_block_join h3
            (spline_decay_block_join h4
              (spline_decay_block_join h5 (spline_decay_block_join h6 (h7)))))))
  simpa only [Nat.reduceAdd, Int.reduceAdd] using hjoin

/-- Checked square sum and endpoint for 2048 consecutive decay steps. -/
private theorem spline_decay_certificate_4 :
    splineDecayBlock 2048 12418834631209 = (157616070258293170259892632984, 5580142043613) := by
  have h0 :
    splineDecayBlock 256 12418834631209 = (35798548914857907650227615498, 11237026248428) := by
    decide +kernel
  have h1 :
    splineDecayBlock 256 11237026248428 = (29309372837603850551407762191, 10167681804097) := by
    decide +kernel
  have h2 :
    splineDecayBlock 256 10167681804097 = (23996484834535026574428508058, 9200098939330) := by
    decide +kernel
  have h3 :
    splineDecayBlock 256 9200098939330 = (19646660049827586455712826440, 8324593759351) := by
    decide +kernel
  have h4 :
    splineDecayBlock 256 8324593759351 = (16085324737148401279570984630, 7532403913833) := by
    decide +kernel
  have h5 :
    splineDecayBlock 256 7532403913833 = (13169550002075579303743694893, 6815600900335) := by
    decide +kernel
  have h6 :
    splineDecayBlock 256 6815600900335 = (10782315563483946878845610157, 6167010713183) := by
    decide +kernel
  have h7 : splineDecayBlock 256 6167010713183 = (8827813318760871565955631117, 5580142043613) := by
    decide +kernel
  have hjoin :=
    spline_decay_block_join h0
      (spline_decay_block_join h1
        (spline_decay_block_join h2
          (spline_decay_block_join h3
            (spline_decay_block_join h4
              (spline_decay_block_join h5 (spline_decay_block_join h6 (h7)))))))
  simpa only [Nat.reduceAdd, Int.reduceAdd] using hjoin

/-- Checked square sum and endpoint for 2048 consecutive decay steps. -/
private theorem spline_decay_certificate_5 :
    splineDecayBlock 2048 5580142043613 = (31822135117662200839878356448, 2507319418585) := by
  have h0 : splineDecayBlock 256 5580142043613 = (7227602228099194001955412781, 5049121312595) := by
    decide +kernel
  have h1 : splineDecayBlock 256 5049121312595 = (5917460200111714446446818182, 4568633886025) := by
    decide +kernel
  have h2 : splineDecayBlock 256 4568633886025 = (4844806633620524011906643227, 4133870884127) := by
    decide +kernel
  have h3 : splineDecayBlock 256 4133870884127 = (3966592173576973562620065026, 3740481052532) := by
    decide +kernel
  have h4 : splineDecayBlock 256 3740481052532 = (3247570989164660462377264954, 3384527213481) := by
    decide +kernel
  have h5 : splineDecayBlock 256 3384527213481 = (2658886234878873741918458793, 3062446861231) := by
    decide +kernel
  have h6 : splineDecayBlock 256 3062446861231 = (2176911923902635298050942314, 2771016507272) := by
    decide +kernel
  have h7 : splineDecayBlock 256 2771016507272 = (1782304734307625314602751171, 2507319418585) := by
    decide +kernel
  have hjoin :=
    spline_decay_block_join h0
      (spline_decay_block_join h1
        (spline_decay_block_join h2
          (spline_decay_block_join h3
            (spline_decay_block_join h4
              (spline_decay_block_join h5 (spline_decay_block_join h6 (h7)))))))
  simpa only [Nat.reduceAdd, Int.reduceAdd] using hjoin

/-- Checked square sum and endpoint for 2048 consecutive decay steps. -/
private theorem spline_decay_certificate_6 :
    splineDecayBlock 2048 2507319418585 = (6424778144733754465882286412, 1126611225607) := by
  have h0 : splineDecayBlock 256 2507319418585 = (1459227693629540332740303701, 2268716426022) := by
    decide +kernel
  have h1 : splineDecayBlock 256 2268716426022 = (1194714585476179114470199093, 2052819510565) := by
    decide +kernel
  have h2 : splineDecayBlock 256 2052819510565 = (978149569790650560048695558, 1857467903269) := by
    decide +kernel
  have h3 : splineDecayBlock 256 1857467903269 = (800841131861364054095725016, 1680706459538) := by
    decide +kernel
  have h4 : splineDecayBlock 256 1680706459538 = (655673261314690597263884580, 1520766091392) := by
    decide +kernel
  have h5 : splineDecayBlock 256 1520766091392 = (536819861643493341724031911, 1376046061822) := by
    decide +kernel
  have h6 : splineDecayBlock 256 1376046061822 = (439510928475356943475691656, 1245097964099) := by
    decide +kernel
  have h7 : splineDecayBlock 256 1245097964099 = (359841112542479522063754897, 1126611225607) := by
    decide +kernel
  have hjoin :=
    spline_decay_block_join h0
      (spline_decay_block_join h1
        (spline_decay_block_join h2
          (spline_decay_block_join h3
            (spline_decay_block_join h4
              (spline_decay_block_join h5 (spline_decay_block_join h6 (h7)))))))
  simpa only [Nat.reduceAdd, Int.reduceAdd] using hjoin

/-- Checked square sum and endpoint for 2048 consecutive decay steps. -/
private theorem spline_decay_certificate_7 :
    splineDecayBlock 2048 1126611225607 = (1297140309937042721427620795, 506219049811) := by
  have h0 : splineDecayBlock 256 1126611225607 = (294612984313731121495431589, 1019399991219) := by
    decide +kernel
  have h1 : splineDecayBlock 256 1019399991219 = (241208709900444153221944086, 922391254822) := by
    decide +kernel
  have h2 : splineDecayBlock 256 922391254822 = (197484988202194029842586678, 834614120370) := by
    decide +kernel
  have h3 : splineDecayBlock 256 834614120370 = (161687032701994736755557604, 755190084778) := by
    decide +kernel
  have h4 : splineDecayBlock 256 755190084778 = (132378145712205474591482145, 683324245569) := by
    decide +kernel
  have h5 : splineDecayBlock 256 683324245569 = (108382058654736228792525795, 618297345252) := by
    decide +kernel
  have h6 : splineDecayBlock 256 618297345252 = (88735724276199419701516790, 559458572747) := by
    decide +kernel
  have h7 : splineDecayBlock 256 559458572747 = (72650666175537557026576108, 506219049811) := by
    decide +kernel
  have hjoin :=
    spline_decay_block_join h0
      (spline_decay_block_join h1
        (spline_decay_block_join h2
          (spline_decay_block_join h3
            (spline_decay_block_join h4
              (spline_decay_block_join h5 (spline_decay_block_join h6 (h7)))))))
  simpa only [Nat.reduceAdd, Int.reduceAdd] using hjoin

/-- Checked square sum and endpoint for 2048 consecutive decay steps. -/
private theorem spline_decay_certificate_8 :
    splineDecayBlock 2048 506219049811 = (261888106595072927062709482, 227458878954) := by
  have h0 : splineDecayBlock 256 506219049811 = (59481334477271183247446293, 458045937408) := by
    decide +kernel
  have h1 : splineDecayBlock 256 458045937408 = (48699197646960132310185116, 414457102820) := by
    decide +kernel
  have h2 : splineDecayBlock 256 414457102820 = (39871530662964923567400960, 375016294330) := by
    decide +kernel
  have h3 : splineDecayBlock 256 375016294330 = (32644048243625408557826685, 339328775048) := by
    decide +kernel
  have h4 : splineDecayBlock 256 339328775048 = (26726686133331307060450090, 307037372291) := by
    decide +kernel
  have h5 : splineDecayBlock 256 307037372291 = (21881959810016194204588931, 277818902832) := by
    decide +kernel
  have h6 : splineDecayBlock 256 277818902832 = (17915433388536358262257641, 251380938399) := by
    decide +kernel
  have h7 : splineDecayBlock 256 251380938399 = (14667916232367419852553766, 227458878954) := by
    decide +kernel
  have hjoin :=
    spline_decay_block_join h0
      (spline_decay_block_join h1
        (spline_decay_block_join h2
          (spline_decay_block_join h3
            (spline_decay_block_join h4
              (spline_decay_block_join h5 (spline_decay_block_join h6 (h7)))))))
  simpa only [Nat.reduceAdd, Int.reduceAdd] using hjoin

/-- Checked square sum and endpoint for 2048 consecutive decay steps. -/
private theorem spline_decay_certificate_9 :
    splineDecayBlock 2048 227458878954 = (52874295744974162252416140, 102203861407) := by
  have h0 : splineDecayBlock 256 227458878954 = (12009074072292153730535486, 205813304479) := by
    decide +kernel
  have h1 : splineDecayBlock 256 205813304479 = (9832198233527018164969246, 186227578777) := by
    decide +kernel
  have h2 : splineDecayBlock 256 186227578777 = (8049923042963247235424532, 168505681327) := by
    decide +kernel
  have h3 : splineDecayBlock 256 168505681327 = (6590719538343010338214707, 152470245425) := by
    decide +kernel
  have h4 : splineDecayBlock 256 152470245425 = (5396024757608715192245171, 137960783028) := by
    decide +kernel
  have h5 : splineDecayBlock 256 137960783028 = (4417891402026353696736615, 124832078544) := by
    decide +kernel
  have h6 : splineDecayBlock 256 124832078544 = (3617063545439714860580020, 112952735491) := by
    decide +kernel
  have h7 : splineDecayBlock 256 112952735491 = (2961401152773949033710363, 102203861407) := by
    decide +kernel
  have hjoin :=
    spline_decay_block_join h0
      (spline_decay_block_join h1
        (spline_decay_block_join h2
          (spline_decay_block_join h3
            (spline_decay_block_join h4
              (spline_decay_block_join h5 (spline_decay_block_join h6 (h7)))))))
  simpa only [Nat.reduceAdd, Int.reduceAdd] using hjoin

/-- Checked square sum and endpoint for 2048 consecutive decay steps. -/
private theorem spline_decay_certificate_10 :
    splineDecayBlock 2048 102203861407 = (10675135984482217367284912, 45923154716) := by
  have h0 : splineDecayBlock 256 102203861407 = (2424590189739859400190929, 92477877954) := by
    decide +kernel
  have h1 : splineDecayBlock 256 92477877954 = (1985086546906180807527792, 83677444207) := by
    decide +kernel
  have h2 : splineDecayBlock 256 83677444207 = (1625251399533433559747417, 75714482475) := by
    decide +kernel
  have h3 : splineDecayBlock 256 75714482475 = (1330643298994158037776795, 68509296744) := by
    decide +kernel
  have h4 : splineDecayBlock 256 68509296744 = (1089438587297737933895432, 61989775087) := by
    decide +kernel
  have h5 : splineDecayBlock 256 61989775087 = (891956872585422743528785, 56090667964) := by
    decide +kernel
  have h6 : splineDecayBlock 256 56090667964 = (730272520325948505884456, 50752935123) := by
    decide +kernel
  have h7 : splineDecayBlock 256 50752935123 = (597896569099476378733306, 45923154716) := by
    decide +kernel
  have hjoin :=
    spline_decay_block_join h0
      (spline_decay_block_join h1
        (spline_decay_block_join h2
          (spline_decay_block_join h3
            (spline_decay_block_join h4
              (spline_decay_block_join h5 (spline_decay_block_join h6 (h7)))))))
  simpa only [Nat.reduceAdd, Int.reduceAdd] using hjoin

/-- Checked square sum and endpoint for 2048 consecutive decay steps. -/
private theorem spline_decay_certificate_11 :
    splineDecayBlock 2048 45923154716 = (2155272742209068507252112, 20634603330) := by
  have h0 : splineDecayBlock 256 45923154716 = (489516307128677720413721, 41552988692) := by
    decide +kernel
  have h1 : splineDecayBlock 256 41552988692 = (400782053813362912340500, 37598698958) := by
    decide +kernel
  have h2 : splineDecayBlock 256 37598698958 = (328132591987472123181325, 34020709644) := by
    decide +kernel
  have h3 : splineDecayBlock 256 34020709644 = (268652243517632810423713, 30783211038) := by
    decide +kernel
  have h4 : splineDecayBlock 256 30783211038 = (219953853123329952256391, 27853801162) := by
    decide +kernel
  have h5 : splineDecayBlock 256 27853801162 = (180082983374956359698662, 25203161498) := by
    decide +kernel
  have h6 : splineDecayBlock 256 25203161498 = (147439476226037129166345, 22804763541) := by
    decide +kernel
  have h7 : splineDecayBlock 256 22804763541 = (120713233037599499771455, 20634603330) := by
    decide +kernel
  have hjoin :=
    spline_decay_block_join h0
      (spline_decay_block_join h1
        (spline_decay_block_join h2
          (spline_decay_block_join h3
            (spline_decay_block_join h4
              (spline_decay_block_join h5 (spline_decay_block_join h6 (h7)))))))
  simpa only [Nat.reduceAdd, Int.reduceAdd] using hjoin

/-- Checked square sum and endpoint for 2048 consecutive decay steps. -/
private theorem spline_decay_certificate_12 :
    splineDecayBlock 2048 20634603330 = (435142052848485537311679, 9271724847) := by
  have h0 : splineDecayBlock 256 20634603330 = (98831635906440367905334, 18670961177) := by
    decide +kernel
  have h1 : splineDecayBlock 256 18670961177 = (80916499496733702810335, 16894184282) := by
    decide +kernel
  have h2 : splineDecayBlock 256 16894184282 = (66248826388344054011516, 15286490065) := by
    decide +kernel
  have h3 : splineDecayBlock 256 15286490065 = (54239951342192936340420, 13831788174) := by
    decide +kernel
  have h4 : splineDecayBlock 256 13831788174 = (44407916088593389423546, 12515519487) := by
    decide +kernel
  have h5 : splineDecayBlock 256 12515519487 = (36358126500419585214326, 11324510323) := by
    decide +kernel
  have h6 : splineDecayBlock 256 11324510323 = (29767516213447656227621, 10246840669) := by
    decide +kernel
  have h7 : splineDecayBlock 256 10246840669 = (24371580912313845378581, 9271724847) := by
    decide +kernel
  have hjoin :=
    spline_decay_block_join h0
      (spline_decay_block_join h1
        (spline_decay_block_join h2
          (spline_decay_block_join h3
            (spline_decay_block_join h4
              (spline_decay_block_join h5 (spline_decay_block_join h6 (h7)))))))
  simpa only [Nat.reduceAdd, Int.reduceAdd] using hjoin

/-- Checked square sum and endpoint for 1215 consecutive decay steps. -/
private theorem spline_decay_certificate_13 :
    splineDecayBlock 1215 9271724847 = (67473071654292158414603, 5768199869) := by
  have h0 : splineDecayBlock 256 9271724847 = (19953762777106384750041, 8389403564) := by
    decide +kernel
  have h1 : splineDecayBlock 256 8389403564 = (16336759189393094360651, 7591046252) := by
    decide +kernel
  have h2 : splineDecayBlock 256 7591046252 = (13375407123215847663633, 6868662682) := by
    decide +kernel
  have h3 : splineDecayBlock 256 6868662682 = (10950857127747595766678, 6215023006) := by
    decide +kernel
  have h4 : splineDecayBlock 191 6215023006 = (6856285436829235873600, 5768199869) := by
    decide +kernel
  have hjoin :=
    spline_decay_block_join h0
      (spline_decay_block_join h1 (spline_decay_block_join h2 (spline_decay_block_join h3 (h4))))
  simpa only [Nat.reduceAdd, Int.reduceAdd] using hjoin

/-- Checked square sum and endpoint for 27839 consecutive decay steps. -/
private theorem spline_decay_certificate :
    splineDecayBlock 27839 304665448000000 = (118857340069720717876372418199890, 5768199869) := by
  have hjoin :=
    spline_decay_block_join spline_decay_certificate_0
      (spline_decay_block_join spline_decay_certificate_1
        (spline_decay_block_join spline_decay_certificate_2
          (spline_decay_block_join spline_decay_certificate_3
            (spline_decay_block_join spline_decay_certificate_4
              (spline_decay_block_join spline_decay_certificate_5
                (spline_decay_block_join spline_decay_certificate_6
                  (spline_decay_block_join spline_decay_certificate_7
                    (spline_decay_block_join spline_decay_certificate_8
                      (spline_decay_block_join spline_decay_certificate_9
                        (spline_decay_block_join spline_decay_certificate_10
                          (spline_decay_block_join spline_decay_certificate_11
                            (spline_decay_block_join spline_decay_certificate_12
                              (spline_decay_certificate_13)))))))))))))
  simpa only [Nat.reduceAdd, Int.reduceAdd] using hjoin

/-- The exact staircase square sum combines the cubic and decay blocks. -/
private theorem spline_full_square_sum :
    (∑ i ∈ Finset.range 36160, splineSample i ^ 2) = 2734399360079530143296644541580700 := by
  have hd := spline_decay_block_spec (m := 8320) (n := 27839) le_rfl (by decide)
  rw [spline_sample_last_knot, spline_decay_certificate] at hd
  have hs :
    (∑ j ∈ Finset.range 27839, splineSample (8320 + j) ^ 2) = 118857340069720717876372418199890 :=
    (Prod.mk.inj hd).1.symm
  have he : splineSample 36159 = 5768199869 := (Prod.mk.inj hd).2.symm
  rw [Finset.sum_range_succ (n := 36159), he, show (36159 : ℕ) = 8320 + 27839 from rfl,
    Finset.sum_range_add, hs, show (8320 : ℕ) = 8192 + 128 from rfl, Finset.sum_range_add,
    spline_prefix_square_sum, spline_cubic_suffix_sq]
  norm_num only

/-- The full squared integral norm of the fixed staircase is an exact
rational number, as required for the tail coefficient comparison. -/
theorem fixed_spline_norm_exact :
    fixedSplineNormSq = (2734399360079530143296644541580700 : ℝ) / (1280 * (10 ^ 15) ^ 2) := by
  rw [fixedSplineNormSq, fixed_spline_norm_sq, spline_full_square_sum, Int.cast_ofNat]

/-- The last nonzero convolution index pairs the final sample with itself.
The ending height is supplied by the checked decay recurrence. -/
theorem spline_conv_last : splineConvCoeff 72318 = 5768199869 ^ 2 := by
  have hd := spline_decay_block_spec (m := 8320) (n := 27839) le_rfl (by decide)
  rw [spline_sample_last_knot, spline_decay_certificate] at hd
  have he : splineSample 36159 = 5768199869 := (Prod.mk.inj hd).2.symm
  unfold splineConvCoeff
  change (∑ i ∈ Finset.Icc 36159 36159, splineSample i * splineSample (72318 - i)) = _
  rw [Finset.Icc_self, Finset.sum_singleton, show (72318 : ℕ) - 36159 = 36159 from rfl, he, sq]

/-- A bound for each sample follows from the exact full square sum and
nonnegativity of the other squares. The bound allows a common positive offset. -/
private theorem spline_sample_abs_bound {i : ℕ} (hi : i < 36160) : |splineSample i| ≤ 10 ^ 17 := by
  have hsq :=
    Finset.single_le_sum (f := fun j ↦ splineSample j ^ 2) (fun j _ ↦ sq_nonneg (splineSample j))
      (Finset.mem_range.mpr hi)
  rw [spline_full_square_sum] at hsq
  apply (sq_le_sq₀ (abs_nonneg _) (by norm_num only)).mp
  rw [sq_abs]
  exact hsq.trans (by norm_num only)

/-- Square the fixed encoded digits once for all coefficient queries. -/
@[irreducible]
private def fixedSplinePackedSquare :
    { n : ℕ // n = splinePackedSamples (2 ^ 136) (10 ^ 17) ^ 2 } :=
  ⟨_, rfl⟩

/-- Decode the fixed convolution at base `2^136`, using an offset of
`10^17` to make the input digits nonnegative. Beyond the last digit the
coefficient is zero. -/
def fixedSplinePackedCoeff (k : ℕ) : ℤ :=
  if k < 72319 then
    splineCorrectDigit (10 ^ 17) ((fixedSplinePackedSquare.val >>> (136 * k)) &&& (2 ^ 136 - 1)) k
  else 0

/-- The exact norm bounds all shifted digits, so the chosen base has no
carries and the packed decoder computes the signed coefficient. -/
theorem fixed_spline_packed_coeff_eq (k : ℕ) : fixedSplinePackedCoeff k = splineConvCoeff k := by
  by_cases hk : k < 72319
  · have hlo (i : ℕ) (hi : i < 36160) : 0 ≤ splineSample i + 10 ^ 17 :=
      neg_le_iff_add_nonneg.mp (abs_le.mp (spline_sample_abs_bound hi)).1
    have hhi (i : ℕ) (hi : i < 36160) : (splineSample i + 10 ^ 17).toNat ≤ 2 * 10 ^ 17 := by
      apply Int.toNat_le.mpr
      have hu := (abs_le.mp (spline_sample_abs_bound hi)).2
      norm_num only at hu ⊢
      linarith only [hu]
    have hbase : (36160 : ℕ) * (2 * 10 ^ 17) ^ 2 < 2 ^ 136 := by norm_num only
    rw [fixedSplinePackedCoeff, ite_eq_left hk, Nat.and_two_pow_sub_one_eq_mod,
      Nat.shiftRight_eq_div_pow, pow_mul]
    exact spline_decode_coeff_eq hk hbase hlo hhi fixedSplinePackedSquare.property
  · have he : min k 36159 < k - 36159 :=
      (min_le_right _ _).trans_lt
        (Nat.lt_sub_of_add_lt ((by decide : 36159 + 36159 < 72319).trans_le (Nat.le_of_not_gt hk)))
    rw [fixedSplinePackedCoeff, ite_eq_right hk, splineConvCoeff, Finset.Icc_eq_empty_of_lt he,
      Finset.sum_empty]

/-- Integrate an affine cell against the exponential weight used in the
spline mass. The two endpoint evaluations give the cell's contribution. -/
theorem integral_exp_neg_half_affine (x y a b : ℝ) :
    (∫ u in x..y, Real.exp (-u / 2) * (a + b * (u - x))) =
      2 * (Real.exp (-x / 2) * (a + 2 * b) - Real.exp (-y / 2) * (a + b * (y - x) + 2 * b)) := by
  have hd (u : ℝ) :
    HasDerivAt (fun v ↦ -2 * (Real.exp (-v / 2) * (a + b * (v - x) + 2 * b)))
      (Real.exp (-u / 2) * (a + b * (u - x))) u := by
    have he : HasDerivAt (fun v : ℝ ↦ Real.exp (-v / 2)) (Real.exp (-u / 2) * (-1 / 2)) u :=
      ((hasDerivAt_id u).neg.div_const 2).exp
    have hf : HasDerivAt (fun v : ℝ ↦ b * (v - x)) (b * 1) u :=
      ((hasDerivAt_id u).sub_const x).const_mul b
    convert (he.mul ((hf.const_add a).add_const (2 * b))).const_mul (-2) using 1; ring
  have hc : Continuous (fun u : ℝ ↦ Real.exp (-u / 2) * (a + b * (u - x))) :=
    (Real.continuous_exp.comp (continuous_id.neg.div_const 2)).mul
      (continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const)))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hd u) (hc.intervalIntegrable x y)]
  ring

/-- The signed envelope uses ordinary knot values to the right of zero and
the smaller trace multiple to its left. Use the same side at both endpoints
of a cell, because changing the value at the origin does not affect the mass. -/
@[expose]
noncomputable def splineMassKnot (k j : ℕ) : ℝ :=
  if k < 8320 then min (splineGridValue j) (-splineGridValue j / 3) else splineGridValue j

/-- On the open grid cell, the signed envelope interpolates the corresponding
one-sided knot values. The cutoff at zero is itself a grid node. -/
private theorem spline_mass_cell_value {k : ℕ} (hk : k < 72320) {t : ℝ} (ht₀ : 0 < t)
    (ht₁ : t < 1) :
    fixedSplineEnvelope (((k : ℝ) + t) / 1280 - 13 / 2) =
      (1 - t) * splineMassKnot k k + t * splineMassKnot k (k + 1) := by
  by_cases hneg : k < 8320
  · have hcast : (k : ℝ) + 1 ≤ 8320 := by exact_mod_cast Nat.succ_le_of_lt hneg
    have hu : ((k : ℝ) + t) / 1280 - 13 / 2 < 0 := by linarith only [hcast, ht₁]
    rw [fixedSplineEnvelope, ite_eq_right (not_le.mpr hu),
      show 1280 * (((k : ℝ) + t) / 1280 - 13 / 2 + 13 / 2) = (k : ℝ) + t by ring]
    simpa only [splineMassKnot, hneg, ite_true] using
      spline_grid_interpolate _ _ (Finset.mem_range.mpr (hk.trans (by decide)))
        (Finset.mem_range.mpr (Nat.succ_lt_succ hk)) ht₀.le ht₁.le
  · have hcast : (8320 : ℝ) ≤ k := by exact_mod_cast le_of_not_gt hneg
    have hu : 0 ≤ ((k : ℝ) + t) / 1280 - 13 / 2 := by linarith only [hcast, ht₀]
    simpa only [splineMassKnot, hneg, ite_false, fixed_spline_envelope_nonneg hu] using
      fixed_spline_interpolate hk ht₀.le ht₁.le

/-- Evaluate the weighted contribution of one cell to the signed spline
mass. The interval integral is insensitive to the cutoff jump at zero. -/
theorem spline_mass_cell {k : ℕ} (hk : k < 72320) :
    let x := (k : ℝ) / 1280 - 13 / 2
    let y := x + 1 / 1280
    let a := splineMassKnot k k
    let b := 1280 * (splineMassKnot k (k + 1) - a)
    (∫ u in x..y, Real.exp (-u / 2) * fixedSplineEnvelope u) =
      2 * (Real.exp (-x / 2) * (a + 2 * b) - Real.exp (-y / 2) * (a + b * (y - x) + 2 * b)) := by
  dsimp only
  rw [← integral_exp_neg_half_affine]
  apply intervalIntegral.integral_congr_Ioo_of_le (le_add_of_nonneg_right (by norm_num only))
  intro u hu
  have hlo := hu.1
  have hhi := hu.2
  let t := 1280 * (u - ((k : ℝ) / 1280 - 13 / 2))
  have ht₀ : 0 < t := by
    dsimp only [t]; linarith only [hlo]
  have ht₁ : t < 1 := by
    dsimp only [t]; linarith only [hhi]
  have he : ((k : ℝ) + t) / 1280 - 13 / 2 = u := by
    dsimp only [t]; ring
  have hvalue := spline_mass_cell_value hk ht₀ ht₁
  rw [he] at hvalue
  dsimp only
  rw [hvalue]
  dsimp only [t]
  ring

end PseudoPrime.PrimeTestBounds.MillerRabin
