/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.Finite027Staircase
import all PseudoPrime.PrimeTestBounds.MillerRabin.Finite027Staircase

/-! # Signed prefixes of the cubic staircase for coefficient 0.27 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Downward and upward integer ticks for the same exponential weight,
on the fixed scale 10^16. -/
private structure PrefixWeight where
  lower : ℕ
  upper : ℕ

/-- Advance the two ticks with outward rounding using the rational
lower and upper multipliers for the exponential at one sample. -/
private def prefixNextWeight (w : PrefixWeight) : PrefixWeight :=
  ⟨(9996094512840121 * w.lower) / 10000000000000000,
    (9996094512840122 * w.upper + 9999999999999999) / 10000000000000000⟩

/-- The recursively rounded weight bounds at grid index i. -/
private def prefixWeight : ℕ → PrefixWeight
  | 0 => ⟨10000000000000000, 10000000000000000⟩
  | i + 1 => prefixNextWeight (prefixWeight i)

private theorem prefix_exp_ratio :
    (9996094512840121 / 10000000000000000 : ℝ) ≤ Real.exp (-(1 / 2560 : ℝ)) ∧
      Real.exp (-(1 / 2560 : ℝ)) ≤ (9996094512840122 / 10000000000000000 : ℝ) := by
  have hl :=
    Analysis.gamma_exp_taylor_lower_valid (t := (1 / 2560 : ℚ)) (n := 12) (by norm_num only)
      (by norm_num only)
  have hu := Analysis.gamma_exp_taylor_upper_valid (t := (1 / 2560 : ℚ)) (by norm_num only)
  have hq₁ :
    (9996094512840121 / 10000000000000000 : ℚ) ≤ Analysis.gammaExpTaylorLower (1 / 2560) 12 := by
    decide +kernel
  have hq₂ :
    Analysis.gammaExpTaylorUpper (1 / 2560) ≤ (9996094512840122 / 10000000000000000 : ℚ) := by
    decide +kernel
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one] using
    And.intro (((Rat.cast_le (K := ℝ)).mpr hq₁).trans hl)
      (hu.trans ((Rat.cast_le (K := ℝ)).mpr hq₂))

private theorem prefix_weight_step (w : PrefixWeight) :
    ((prefixNextWeight w).lower : ℝ) ≤ (9996094512840121 / 10000000000000000 : ℝ) * w.lower ∧
      (9996094512840122 / 10000000000000000 : ℝ) * w.upper ≤ (prefixNextWeight w).upper := by
  let d := 10000000000000000
  let a := 9996094512840122 * w.upper + 9999999999999999
  have hl := Nat.div_mul_le_self (9996094512840121 * w.lower) d
  have hu :
    (d : ℝ) * (a / d : ℕ) + (a % d : ℕ) = 9996094512840122 * (w.upper : ℝ) + 9999999999999999 := by
    exact_mod_cast Nat.div_add_mod a d
  have hrem : ((a % d : ℕ) : ℝ) ≤ 9999999999999999 := by
    exact_mod_cast Nat.le_of_lt_succ (Nat.mod_lt a (by decide : 0 < d))
  have hl' : (d : ℝ) * (9996094512840121 * w.lower / d : ℕ) ≤ 9996094512840121 * (w.lower : ℝ) := by
    rw [mul_comm (d : ℝ)]
    exact_mod_cast hl
  constructor <;> dsimp only [prefixNextWeight]
  · norm_num only [d, Nat.cast_ofNat] at hl'
    linarith only [hl']
  · norm_num only [d, a, Nat.cast_ofNat] at hu
    dsimp only [a, d] at hrem
    linarith only [hu, hrem]

private theorem prefix_weight_bounds (i : ℕ) :
    ((prefixWeight i).lower : ℝ) / 10000000000000000 ≤ Real.exp (-(i : ℝ) / 2560) ∧
      Real.exp (-(i : ℝ) / 2560) ≤ ((prefixWeight i).upper : ℝ) / 10000000000000000 := by
  induction i with
  | zero =>
    simp only [prefixWeight, Nat.cast_zero, neg_zero, zero_div, Real.exp_zero, Nat.cast_ofNat]
    norm_num only [and_self]
  | succ i ih =>
    have h := prefix_weight_step (prefixWeight i)
    have hl :=
      mul_le_mul prefix_exp_ratio.1 ih.1 (div_nonneg (Nat.cast_nonneg _) (by norm_num only))
        (Real.exp_pos _).le
    have hu := mul_le_mul prefix_exp_ratio.2 ih.2 (Real.exp_pos _).le (by norm_num only)
    rw [Nat.cast_succ, neg_add_rev, add_div, Real.exp_add, prefixWeight]
    constructor
    · linarith only [h.1, hl]
    · linarith only [h.2, hu]

/-- Signed tick contribution, using the lower weight for a nonnegative
height and the upper weight for a negative height. -/
private def prefixSignedTick (c : ℤ) (w : PrefixWeight) : ℤ :=
  if 0 ≤ c then c * (w.lower : ℤ) else c * (w.upper : ℤ)

private theorem prefix_signed_tick_le (i : ℕ) (c : ℤ) :
    (prefixSignedTick c (prefixWeight i) : ℝ) / 10000000000000000 ≤
      (c : ℝ) * Real.exp (-(i : ℝ) / 2560) := by
  unfold prefixSignedTick
  by_cases h : 0 ≤ c
  · rw [ite_eq_left h, Int.cast_mul, Int.cast_natCast, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (prefix_weight_bounds i).1 (by exact_mod_cast h)
  · rw [ite_eq_right h, Int.cast_mul, Int.cast_natCast, mul_div_assoc]
    exact mul_le_mul_of_nonpos_left (prefix_weight_bounds i).2 (by exact_mod_cast le_of_not_ge h)

/-- Accumulator for a cubic slice. It stores the next weight, the
signed weighted sum, the absolute mass, and the negative mass after
index 6720. The last field supports monotonicity of longer prefixes. -/
private structure PrefixScan where
  weight : PrefixWeight
  signed : ℤ
  mass : ℕ
  lateNegative : ℕ

private def prefixLateNegative (i : ℕ) : ℕ :=
  if 6720 ≤ i then (-staircaseCubic i).toNat else 0

/-- Traverse n consecutive cubic samples from index a, sharing the two
weight recurrences with the mass and signed-sum checks. -/
private def prefixScan (a : ℕ) : ℕ → PrefixScan
  | 0 => ⟨prefixWeight a, 0, 0, 0⟩
  | n + 1 =>
    let s := prefixScan a n
    let c := staircaseCubic (a + n)
    ⟨prefixNextWeight s.weight, s.signed + prefixSignedTick c s.weight, s.mass + c.natAbs,
      s.lateNegative + prefixLateNegative (a + n)⟩

private theorem prefix_scan_eq (a n : ℕ) :
    prefixScan a n =
      ⟨prefixWeight (a + n),
        ∑ i ∈ Finset.range n, prefixSignedTick (staircaseCubic (a + i)) (prefixWeight (a + i)),
        ∑ i ∈ Finset.range n, (staircaseCubic (a + i)).natAbs,
        ∑ i ∈ Finset.range n, prefixLateNegative (a + i)⟩ := by
  induction n with
  | zero => simp only [prefixScan, Nat.add_zero, Finset.sum_range_zero]
  | succ n ih =>
    rw [prefixScan, ih, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]; rfl

/-- Certified signed ticks and absolute mass for each 320-sample slice.
The slice identities are checked independently by kernel reduction. -/
private def prefixSliceData (j : ℕ) : ℤ × ℕ :=
  (#[(-577922758766572653105124209, 291589507603), (-792456042956914814362932618, 578612115370),
          (115776145248579370644007797, 1279792609717),
          (29687326724714840931762907703, 7541342925298),
          (125113529468450556590096615223, 22558985683594),
          (244771590958340822667399651040, 71820385701811),
          (1663457785481185612923475166621, 614601010972162),
          (-11828022073136738978273282590434, 3026492131203129),
          (50378301649831170914893901444273, 15052549803338985),
          (222707477163237231310879963880422, 73708038461425780),
          (385673766776900430790855113742038, 143859903282988284),
          (484627547818685799651165293121574, 204443212453550787),
          (532923194180744433237889021356469, 254486108606109369),
          (538987848765857308328777845202102, 291437390832960934),
          (511723256562852429298617389113093, 313349065567691404),
          (460160225040714297854960121787239, 319118709703902345),
          (392335563256585299819779847789405, 308132739415171876),
          (316997194279356086581399865788878, 281968888029386720),
          (247499670481349311825578511439367, 249420504282894535),
          (192458070393807407485508279073241, 219785586544230464),
          (149950298775241206284144676496993, 194041478230476561),
          (116785868728842009351889452975195, 171247545564566405),
          (90954190859400199338873423264391, 151127489697359376),
          (70835376040176336312431162439433, 133369876613476565),
          (55166644298265978608003788146220, 117698498923023439),
          (42963825889056334002877308213035, 103868560968249998)])[j]?.getD
    (0, 0)

/-- A slice has the recorded signed and absolute totals and contains
no negative contribution at indices 6720 and above. -/
private def prefixSliceMatches (j : ℕ) : Prop :=
  let s := prefixScan (320 * j) 320
  (s.signed, s.mass, s.lateNegative) = ((prefixSliceData j).1, (prefixSliceData j).2, 0)

private instance (j : ℕ) : Decidable (prefixSliceMatches j) :=
  inferInstanceAs (Decidable (_ = _))

private theorem prefix_check_0 : prefixSliceMatches 0 := by decide +kernel

private theorem prefix_check_1 : prefixSliceMatches 1 := by decide +kernel

private theorem prefix_check_2 : prefixSliceMatches 2 := by decide +kernel

private theorem prefix_check_3 : prefixSliceMatches 3 := by decide +kernel

private theorem prefix_check_4 : prefixSliceMatches 4 := by decide +kernel

private theorem prefix_check_5 : prefixSliceMatches 5 := by decide +kernel

private theorem prefix_check_6 : prefixSliceMatches 6 := by decide +kernel

private theorem prefix_check_7 : prefixSliceMatches 7 := by decide +kernel

private theorem prefix_check_8 : prefixSliceMatches 8 := by decide +kernel

private theorem prefix_check_9 : prefixSliceMatches 9 := by decide +kernel

private theorem prefix_check_10 : prefixSliceMatches 10 := by decide +kernel

private theorem prefix_check_11 : prefixSliceMatches 11 := by decide +kernel

private theorem prefix_check_12 : prefixSliceMatches 12 := by decide +kernel

private theorem prefix_check_13 : prefixSliceMatches 13 := by decide +kernel

private theorem prefix_check_14 : prefixSliceMatches 14 := by decide +kernel

private theorem prefix_check_15 : prefixSliceMatches 15 := by decide +kernel

private theorem prefix_check_16 : prefixSliceMatches 16 := by decide +kernel

private theorem prefix_check_17 : prefixSliceMatches 17 := by decide +kernel

private theorem prefix_check_18 : prefixSliceMatches 18 := by decide +kernel

private theorem prefix_check_19 : prefixSliceMatches 19 := by decide +kernel

private theorem prefix_check_20 : prefixSliceMatches 20 := by decide +kernel

private theorem prefix_check_21 : prefixSliceMatches 21 := by decide +kernel

private theorem prefix_check_22 : prefixSliceMatches 22 := by decide +kernel

private theorem prefix_check_23 : prefixSliceMatches 23 := by decide +kernel

private theorem prefix_check_24 : prefixSliceMatches 24 := by decide +kernel

private theorem prefix_check_25 : prefixSliceMatches 25 := by decide +kernel

private theorem prefix_slice_matches (j : Fin 26) : prefixSliceMatches j := by
  fin_cases j
  · exact prefix_check_0
  · exact prefix_check_1
  · exact prefix_check_2
  · exact prefix_check_3
  · exact prefix_check_4
  · exact prefix_check_5
  · exact prefix_check_6
  · exact prefix_check_7
  · exact prefix_check_8
  · exact prefix_check_9
  · exact prefix_check_10
  · exact prefix_check_11
  · exact prefix_check_12
  · exact prefix_check_13
  · exact prefix_check_14
  · exact prefix_check_15
  · exact prefix_check_16
  · exact prefix_check_17
  · exact prefix_check_18
  · exact prefix_check_19
  · exact prefix_check_20
  · exact prefix_check_21
  · exact prefix_check_22
  · exact prefix_check_23
  · exact prefix_check_24
  · exact prefix_check_25

private theorem prefix_sum_blocks {α : Type*} [AddCommMonoid α] (f : ℕ → α) (m : ℕ) :
    ∑ i ∈ Finset.range (320 * m), f i =
      ∑ j ∈ Finset.range m, ∑ i ∈ Finset.range 320, f (320 * j + i) := by
  induction m with
  | zero => simp only [Nat.mul_zero, Finset.sum_range_zero]
  | succ m ih =>
    rw [Nat.mul_succ, Finset.sum_range_add,
      Finset.sum_range_succ (fun j ↦ ∑ i ∈ Finset.range 320, f (320 * j + i)) m, ih]

private theorem prefix_signed_sum_eq {m : ℕ} (hm : m ≤ 26) :
    (∑ i ∈ Finset.range (320 * m), prefixSignedTick (staircaseCubic i) (prefixWeight i)) =
      ∑ j ∈ Finset.range m, (prefixSliceData j).1 := by
  rw [prefix_sum_blocks]
  apply Finset.sum_congr rfl
  intro j hj
  have hmatch := prefix_slice_matches ⟨j, (Finset.mem_range.mp hj).trans_le hm⟩
  let u := prefixScan (320 * j) 320
  have he :
    (u.signed, u.mass, u.lateNegative) = ((prefixSliceData j).1, (prefixSliceData j).2, 0) := hmatch
  have hv := congrArg (fun p : ℤ × ℕ × ℕ ↦ p.1) he
  change u.signed = (prefixSliceData j).1 at hv
  exact (congrArg PrefixScan.signed (prefix_scan_eq (320 * j) 320)).symm.trans hv

private theorem prefix_mass_sum_eq {m : ℕ} (hm : m ≤ 26) :
    (∑ i ∈ Finset.range (320 * m), (staircaseCubic i).natAbs) =
      ∑ j ∈ Finset.range m, (prefixSliceData j).2 := by
  rw [prefix_sum_blocks]
  apply Finset.sum_congr rfl
  intro j hj
  have hmatch := prefix_slice_matches ⟨j, (Finset.mem_range.mp hj).trans_le hm⟩
  let u := prefixScan (320 * j) 320
  have he :
    (u.signed, u.mass, u.lateNegative) = ((prefixSliceData j).1, (prefixSliceData j).2, 0) := hmatch
  have hv := congrArg (fun p : ℤ × ℕ × ℕ ↦ p.2.1) he
  change u.mass = (prefixSliceData j).2 at hv
  exact (congrArg PrefixScan.mass (prefix_scan_eq (320 * j) 320)).symm.trans hv

private theorem prefix_late_negative_zero :
    ∑ i ∈ Finset.range (320 * 26), prefixLateNegative i = 0 := by
  rw [prefix_sum_blocks]
  apply Finset.sum_eq_zero
  intro j hj
  have hmatch := prefix_slice_matches ⟨j, Finset.mem_range.mp hj⟩
  let u := prefixScan (320 * j) 320
  have he :
    (u.signed, u.mass, u.lateNegative) = ((prefixSliceData j).1, (prefixSliceData j).2, 0) := hmatch
  have hv := congrArg (fun p : ℤ × ℕ × ℕ ↦ p.2.2) he
  change u.lateNegative = 0 at hv
  exact (congrArg PrefixScan.lateNegative (prefix_scan_eq (320 * j) 320)).symm.trans hv

private theorem prefix_cubic_signed_le {m : ℕ} (hm : m ≤ 26) :
    (((∑ j ∈ Finset.range m, (prefixSliceData j).1 : ℤ) : ℝ) / 10000000000000000) ≤
      ∑ i ∈ Finset.range (320 * m), (finite027StairSample i : ℝ) * Real.exp (-(i : ℝ) / 2560) := by
  rw [← prefix_signed_sum_eq hm, Int.cast_sum, Finset.sum_div]
  apply Finset.sum_le_sum
  intro i hi
  have hi' := (Finset.mem_range.mp hi).trans_le (Nat.mul_le_mul_left 320 hm)
  rw [finite027StairSample, ite_eq_left hi']
  exact prefix_signed_tick_le i (staircaseCubic i)

/-- Certified lower bounds on the signed exponential mass of the
cubic prefixes of lengths 6720, 8000, and 8320. The normalizing factor
is the sample spacing times its height scale. -/
public theorem finite027_cubic_signed_masses :
    (0.34973 : ℝ) * (1280 * 10 ^ 15) ≤
        (∑ i ∈ Finset.range 6720, (finite027StairSample i : ℝ) * Real.exp (-(i : ℝ) / 2560)) ∧
      (0.37580 : ℝ) * (1280 * 10 ^ 15) ≤
        (∑ i ∈ Finset.range 8000, (finite027StairSample i : ℝ) * Real.exp (-(i : ℝ) / 2560)) ∧
      (0.37916 : ℝ) * (1280 * 10 ^ 15) ≤
        ∑ i ∈ Finset.range 8320, (finite027StairSample i : ℝ) * Real.exp (-(i : ℝ) / 2560) := by
  have h₁ :
    (∑ j ∈ Finset.range 21, (prefixSliceData j).1) = 4476656168702001891331192457936217 := by
    decide +kernel
  have h₂ :
    (∑ j ∈ Finset.range 25, (prefixSliceData j).1) = 4810398248628686414942390284761456 := by
    decide +kernel
  have h₃ :
    (∑ j ∈ Finset.range 26, (prefixSliceData j).1) = 4853362074517742748945267592974491 := by
    decide +kernel
  have b₁ := prefix_cubic_signed_le (m := 21) (by decide)
  have b₂ := prefix_cubic_signed_le (m := 25) (by decide)
  have b₃ := prefix_cubic_signed_le (m := 26) (by decide)
  rw [h₁] at b₁
  rw [h₂] at b₂
  rw [h₃] at b₃
  refine ⟨?_, ?_, ?_⟩
  · exact
      (by norm_num only [Int.cast_ofNat] :
            (0.34973 : ℝ) * (1280 * 10 ^ 15) ≤
              (4476656168702001891331192457936217 : ℤ) / (10000000000000000 : ℝ)).trans
        b₁
  · exact
      (by norm_num only [Int.cast_ofNat] :
            (0.37580 : ℝ) * (1280 * 10 ^ 15) ≤
              (4810398248628686414942390284761456 : ℤ) / (10000000000000000 : ℝ)).trans
        b₂
  · exact
      (by norm_num only [Int.cast_ofNat] :
            (0.37916 : ℝ) * (1280 * 10 ^ 15) ≤
              (4853362074517742748945267592974491 : ℤ) / (10000000000000000 : ℝ)).trans
        b₃

/-- The absolute mass of the cubic samples, before dividing by
the grid density and the integer height scale. -/
public theorem finite027_cubic_abs_mass :
    ∑ i ∈ Finset.range 8320, (finite027StairSample i).natAbs = 3549861310831522511 := by
  have h : (∑ j ∈ Finset.range 26, (prefixSliceData j).2) = 3549861310831522511 := by decide +kernel
  rw [← h, ← prefix_mass_sum_eq (by decide : 26 ≤ 26)]
  exact
    Finset.sum_congr rfl fun i hi ↦ by
      rw [finite027StairSample, ite_eq_left (Finset.mem_range.mp hi)]

/-- The staircase is nonnegative from index 6720 onward. The cubic
part is checked by slices and the rounded exponential part is natural. -/
public theorem finite027_stair_nonneg_after {i : ℕ} (hi : 6720 ≤ i) :
    0 ≤ finite027StairSample i := by
  by_cases h : i < 8320
  · have hz :=
      Finset.single_le_sum (s := Finset.range (320 * 26)) (f := prefixLateNegative)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr h)
    rw [prefix_late_negative_zero, prefixLateNegative, ite_eq_left hi] at hz
    rw [finite027StairSample, ite_eq_left h]
    exact neg_nonpos.mp (Int.toNat_eq_zero.mp (Nat.eq_zero_of_le_zero hz))
  exact (finite027_stair_tail_bound (le_of_not_gt h)).1

end PseudoPrime.PrimeTestBounds.MillerRabin
