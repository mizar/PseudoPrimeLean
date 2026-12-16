/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.SincPairSum
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.LowZero100Bounds
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.LowZero100Bounds
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.LowZero100Numerics
import Mathlib.Analysis.Real.Pi.Bounds

/-! # Integer certificates for the phase gaps of the first 29 ordinates -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Numerators of the left endpoints with denominator 1024. The kernel
checks this encoding against the existing rational brackets. -/
private def bracketNum : Fin 29 → ℕ :=
  ![14473, 21526, 25611, 31155, 33725, 38488, 41900, 44366, 49157, 50968, 54241, 57800, 60771,
    62291, 66675, 68689, 71215, 73796, 77521, 78996, 81241, 84900, 86769, 89523, 90940, 94711,
    96922, 98171, 101203]

/-- Replace the stored rational endpoint by its dyadic representation. -/
private theorem bracket_link : ∀ i : Fin 29, lowZero100Lower i = (bracketNum i : ℚ) / 1024 := by
  decide +kernel

/-- The two real bounds for an ordinate in the certified interval.
Rewrite the endpoints before applying the integer gap tests. -/
private theorem bracket_real {g : Fin 29 → ℝ} (hl : LowZero100LowerBounds g)
    (hu : LowZero100UpperBounds g) (i : Fin 29) :
    bracketNum i / (1024 : ℝ) ≤ g i ∧ g i ≤ bracketNum i / (1024 : ℝ) + 1 / 100 := by
  simpa only [bracket_link, Rat.cast_div, Rat.cast_ofNat, Rat.cast_natCast] using
    And.intro (hl i) (hu i)

/-- A candidate half-turn uses indices i and j, a positive odd multiplier m
and an angular tolerance w in hundredths. The cell test checks the ordering,
parity, width and endpoint inequalities before the pair can contribute. -/
private structure GapPair where
  i : Fin 29
  j : Fin 29
  m : ℕ
  w : ℕ

/-- Check an ordered pair on the interval [a/100,b/100]. Clear all
denominators and round π outwards. The positivity test justifies subtraction. -/
private def validPair (a b : ℕ) (p : GapPair) : Bool :=
  let d := bracketNum p.j - bracketNum p.i
  decide
    (p.i < p.j ∧
      bracketNum p.i ≤ bracketNum p.j ∧
      1024 < 100 * d ∧
      p.m % 2 = 1 ∧
      p.w ≤ 200 ∧
      a * (100 * d - 1024) + 1024 * 100 * p.w ≥ 1024 * 31416 * p.m ∧
      b * (100 * d + 1024) ≤ 1024 * (31415 * p.m + 100 * p.w))

/-- The guaranteed saving in units of 1/10000, rounded down separately
for this pair using the upper bracket of the second ordinate. -/
private def pairCredit (p : GapPair) : ℕ :=
  20000 * (200 - p.w) * 1024 / (100 * bracketNum p.j + 1024)

/-- The dyadic upper bracket and the floor inequality for the integer
quotient transfer the credit to a real saving for positive g. -/
private theorem pair_credit_le {g : Fin 29 → ℝ} (p : GapPair) (hw : p.w ≤ 200) (hp : 0 < g p.j)
    (hu : g p.j ≤ bracketNum p.j / (1024 : ℝ) + 1 / 100) :
    pairCredit p / (10000 : ℝ) ≤ 2 * (2 - p.w / (100 : ℝ)) / g p.j := by
  have h : pairCredit p * (100 * bracketNum p.j + 1024) ≤ 20000 * (200 - p.w) * 1024 :=
    Nat.div_mul_le_self _ _
  have hc := (Nat.cast_le (α := ℝ)).mpr h
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_sub hw, Nat.cast_ofNat] at hc
  apply (le_div_iff₀ hp).mpr
  linarith only [hc, mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) (pairCredit p))]

/-- The endpoint tests bound the phase difference throughout the cell.
Use the smaller gap at the left endpoint and the larger gap at the right. -/
private theorem pair_angle {a b : ℕ} {v : ℝ} (ha : a / (100 : ℝ) ≤ v) (hb : v ≤ b / (100 : ℝ))
    {g : Fin 29 → ℝ} (hl : LowZero100LowerBounds g) (hu : LowZero100UpperBounds g) (p : GapPair)
    (h : validPair a b p = true) : |(g p.j - g p.i) * v - p.m * Real.pi| ≤ p.w / (100 : ℝ) := by
  obtain ⟨_, hn, hd, _, _, h₁, h₂⟩ := of_decide_eq_true h
  have hL := (Nat.cast_le (α := ℝ)).mpr h₁
  have hR := (Nat.cast_le (α := ℝ)).mpr h₂
  have hD := (Nat.cast_lt (α := ℝ)).mpr hd
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hd.le, Nat.cast_sub hn,
    Nat.cast_ofNat] at hL hR hD
  obtain ⟨hi, hi'⟩ := bracket_real hl hu p.i
  obtain ⟨hj, hj'⟩ := bracket_real hl hu p.j
  have hv := (div_nonneg (Nat.cast_nonneg a) (by norm_num only : (0 : ℝ) ≤ 100)).trans ha
  have hg : 0 ≤ g p.j - g p.i := by linarith only [hj, hi', hD]
  apply abs_le.mpr
  constructor
  · linarith only [hL, mul_le_mul_of_nonneg_right (sub_le_sub hj hi') hv,
      mul_le_mul_of_nonneg_left ha
        (show 0 ≤ (bracketNum p.j : ℝ) / 1024 - ((bracketNum p.i : ℝ) / 1024 + 1 / 100) by
          linarith only [hD]),
      mul_le_mul_of_nonneg_left Real.pi_lt_d4.le (Nat.cast_nonneg (α := ℝ) p.m)]
  · linarith only [hR, mul_le_mul_of_nonneg_left hb hg,
      mul_le_mul_of_nonneg_right (sub_le_sub hj' hi)
        (div_nonneg (Nat.cast_nonneg b) (by norm_num only : (0 : ℝ) ≤ 100)),
      mul_le_mul_of_nonneg_left Real.pi_gt_d4.le (Nat.cast_nonneg (α := ℝ) p.m)]

/-- The Boolean test checks all angular bounds, distinctness across the
flattened list and the total integer saving required on [a/100,b/100]. -/
private def pairCheck (a b k : ℕ) (ps : List GapPair) : Bool :=
  ps.all (validPair a b) &&
    decide ((ps.flatMap fun p => [p.i, p.j]).Nodup ∧ k ≤ (ps.map pairCredit).sum)

/-- Combine a checked phase gap with its rounded credit. Strict monotonicity
of the ordinate tuple supplies the ordering needed by the analytic estimate. -/
private theorem pair_bound {a b : ℕ} {v : ℝ} (ha : a / (100 : ℝ) ≤ v) (hb : v ≤ b / (100 : ℝ))
    {g : Fin 29 → ℝ} (hm : StrictMono g) (hp : ∀ i, 0 < g i) (hl : LowZero100LowerBounds g)
    (hu : LowZero100UpperBounds g) (p : GapPair) (h : validPair a b p = true) :
    |ordinateTerm v (g p.i) + ordinateTerm v (g p.j)| ≤
      2 / g p.i + 2 / g p.j - pairCredit p / (10000 : ℝ) := by
  obtain ⟨hi, _, _, hodd, hw, _⟩ := of_decide_eq_true h
  have hr :=
    abs_ordinate_pair_le (hp p.i) (hm hi) (Nat.odd_iff.mpr hodd) (pair_angle ha hb hl hu p h)
  exact hr.trans (sub_le_sub_left (pair_credit_le p hw (hp p.j) (bracket_real hl hu p.j).2) _)

/-- Convert the sum of the separately floored credits to real units.
Casting the integer sum commutes with division by the common scale. -/
private theorem sum_credit (ps : List GapPair) :
    (ps.map fun p => pairCredit p / (10000 : ℝ)).sum = ((ps.map pairCredit).sum : ℝ) / 10000 := by
  simp only [div_eq_mul_inv, List.sum_map_mul_right, Nat.cast_list_sum, List.map_map,
    Function.comp_def]

/-- For a checked cell, subtract the credit from the sharp bound for the
sum of 29 reciprocals. No phase estimates for unused indices are required. -/
private theorem pairCheck_sound {a b k : ℕ} (ps : List GapPair) (h : pairCheck a b k ps = true)
    {g : Fin 29 → ℝ} (hm : StrictMono g) (hp : ∀ i, 0 < g i) (hl : LowZero100LowerBounds g)
    (hu : LowZero100UpperBounds g) {v : ℝ} (ha : a / (100 : ℝ) ≤ v) (hb : v ≤ b / (100 : ℝ)) :
    |zeroHeadPhase g v| ≤ 11846 / 10000 - k / (10000 : ℝ) := by
  obtain ⟨hv, hd⟩ := Bool.and_eq_true _ _ |>.mp h
  obtain ⟨hn, hk⟩ := of_decide_eq_true hd
  have hsum :=
    zeroHeadPhase_le_of_pairs ps GapPair.i GapPair.j (fun p => pairCredit p / (10000 : ℝ)) g v hp hn
      (fun p hmem => pair_bound ha hb hm hp hl hu p (List.all_eq_true.mp hv p hmem))
  rw [sum_credit] at hsum
  exact
    hsum.trans
      (sub_le_sub (lowZero100_reciprocal_sharp g hl).le
        (div_le_div_of_nonneg_right (Nat.cast_le.mpr hk) (by norm_num only)))

/-- On [1381/100, 1404/100] the disjoint pairs save at least 2520/10000.
The kernel checks the integer tests before transfer to the real sum. -/
private theorem cell1381 {g : Fin 29 → ℝ} (hm : StrictMono g) (hp : ∀ i, 0 < g i)
    (hl : LowZero100LowerBounds g) (hu : LowZero100UpperBounds g) {v : ℝ} (ha : 1381 / 100 ≤ v)
    (hb : v ≤ 1404 / 100) : |zeroHeadPhase g v| ≤ 11846 / 10000 - 2520 / 10000 := by
  exact
    pairCheck_sound (a := 1381) (b := 1404) (k := 2520)
      [⟨3, 4, 11, 83⟩, ⟨13, 14, 19, 71⟩, ⟨15, 16, 11, 63⟩, ⟨5, 6, 15, 125⟩, ⟨11, 12, 13, 92⟩,
        ⟨25, 27, 15, 60⟩]
      (by decide +kernel) hm hp hl hu ha hb

/-- On [1404/100, 1435/100] the disjoint pairs save at least 2407/10000.
The kernel checks the integer tests before transfer to the real sum. -/
private theorem cell1404 {g : Fin 29 → ℝ} (hm : StrictMono g) (hp : ∀ i, 0 < g i)
    (hl : LowZero100LowerBounds g) (hu : LowZero100UpperBounds g) {v : ℝ} (ha : 1404 / 100 ≤ v)
    (hb : v ≤ 1435 / 100) : |zeroHeadPhase g v| ≤ 11846 / 10000 - 2407 / 10000 := by
  exact
    pairCheck_sound (a := 1404) (b := 1435) (k := 2407)
      [⟨4, 5, 21, 92⟩, ⟨6, 7, 11, 89⟩, ⟨0, 1, 31, 160⟩, ⟨11, 12, 13, 94⟩, ⟨14, 15, 9, 81⟩,
        ⟨17, 19, 23, 111⟩]
      (by decide +kernel) hm hp hl hu ha hb

/-- On [1435/100, 1476/100] the disjoint pairs save at least 2398/10000.
The kernel checks the integer tests before transfer to the real sum. -/
private theorem cell1435 {g : Fin 29 → ℝ} (hm : StrictMono g) (hp : ∀ i, 0 < g i)
    (hl : LowZero100LowerBounds g) (hu : LowZero100UpperBounds g) {v : ℝ} (ha : 1435 / 100 ≤ v)
    (hb : v ≤ 1476 / 100) : |zeroHeadPhase g v| ≤ 11846 / 10000 - 2398 / 10000 := by
  exact
    pairCheck_sound (a := 1435) (b := 1476) (k := 2398)
      [⟨6, 7, 11, 114⟩, ⟨12, 13, 7, 84⟩, ⟨14, 15, 9, 91⟩, ⟨8, 10, 23, 118⟩, ⟨2, 3, 25, 153⟩,
        ⟨24, 25, 17, 110⟩, ⟨17, 18, 17, 135⟩, ⟨20, 22, 25, 130⟩, ⟨21, 23, 21, 134⟩]
      (by decide +kernel) hm hp hl hu ha hb

/-- On [1476/100, 1514/100] the disjoint pairs save at least 2418/10000.
The kernel checks the integer tests before transfer to the real sum. -/
private theorem cell1476 {g : Fin 29 → ℝ} (hm : StrictMono g) (hp : ∀ i, 0 < g i)
    (hl : LowZero100LowerBounds g) (hu : LowZero100UpperBounds g) {v : ℝ} (ha : 1476 / 100 ≤ v)
    (hb : v ≤ 1514 / 100) : |zeroHeadPhase g v| ≤ 11846 / 10000 - 2418 / 10000 := by
  exact
    pairCheck_sound (a := 1476) (b := 1514) (k := 2418)
      [⟨1, 2, 19, 96⟩, ⟨12, 13, 7, 64⟩, ⟨18, 19, 7, 88⟩, ⟨20, 21, 17, 85⟩, ⟨9, 10, 15, 143⟩,
        ⟨14, 16, 21, 131⟩, ⟨22, 23, 13, 130⟩]
      (by decide +kernel) hm hp hl hu ha hb

/-- On [1514/100, 1537/100] the disjoint pairs save at least 2466/10000.
The kernel checks the integer tests before transfer to the real sum. -/
private theorem cell1514 {g : Fin 29 → ℝ} (hm : StrictMono g) (hp : ∀ i, 0 < g i)
    (hl : LowZero100LowerBounds g) (hu : LowZero100UpperBounds g) {v : ℝ} (ha : 1514 / 100 ≤ v)
    (hb : v ≤ 1537 / 100) : |zeroHeadPhase g v| ≤ 11846 / 10000 - 2466 / 10000 := by
  exact
    pairCheck_sound (a := 1514) (b := 1537) (k := 2466)
      [⟨18, 19, 7, 34⟩, ⟨10, 11, 17, 94⟩, ⟨12, 13, 7, 98⟩, ⟨6, 9, 43, 118⟩, ⟨22, 23, 13, 66⟩,
        ⟨7, 8, 23, 158⟩, ⟨1, 2, 19, 179⟩, ⟨3, 5, 35, 169⟩, ⟨21, 26, 57, 154⟩, ⟨25, 28, 31, 156⟩]
      (by decide +kernel) hm hp hl hu ha hb

/-- On [1537/100, 1571/100] the disjoint pairs save at least 2435/10000.
The kernel checks the integer tests before transfer to the real sum. -/
private theorem cell1537 {g : Fin 29 → ℝ} (hm : StrictMono g) (hp : ∀ i, 0 < g i)
    (hl : LowZero100LowerBounds g) (hu : LowZero100UpperBounds g) {v : ℝ} (ha : 1537 / 100 ≤ v)
    (hb : v ≤ 1571 / 100) : |zeroHeadPhase g v| ≤ 11846 / 10000 - 2435 / 10000 := by
  exact
    pairCheck_sound (a := 1537) (b := 1571) (k := 2435)
      [⟨4, 5, 23, 98⟩, ⟨21, 22, 9, 56⟩, ⟨18, 19, 7, 80⟩, ⟨8, 9, 9, 125⟩, ⟨23, 24, 7, 88⟩,
        ⟨10, 11, 17, 136⟩, ⟨13, 14, 21, 145⟩, ⟨2, 3, 27, 177⟩, ⟨25, 26, 11, 153⟩, ⟨27, 28, 15, 177⟩]
      (by decide +kernel) hm hp hl hu ha hb

/-- On [1571/100, 1652/100] the disjoint pairs save at least 357/10000.
The kernel checks the integer tests before transfer to the real sum. -/
private theorem cell1571 {g : Fin 29 → ℝ} (hm : StrictMono g) (hp : ∀ i, 0 < g i)
    (hl : LowZero100LowerBounds g) (hu : LowZero100UpperBounds g) {v : ℝ} (ha : 1571 / 100 ≤ v)
    (hb : v ≤ 1652 / 100) : |zeroHeadPhase g v| ≤ 11846 / 10000 - 357 / 10000 := by
  exact
    pairCheck_sound (a := 1571) (b := 1652) (k := 357) [⟨8, 9, 9, 111⟩] (by decide +kernel) hm hp hl
      hu ha hb

/-- On [1652/100, 1703/100] the disjoint pairs save at least 355/10000.
The kernel checks the integer tests before transfer to the real sum. -/
private theorem cell1652 {g : Fin 29 → ℝ} (hm : StrictMono g) (hp : ∀ i, 0 < g i)
    (hl : LowZero100LowerBounds g) (hu : LowZero100UpperBounds g) {v : ℝ} (ha : 1652 / 100 ≤ v)
    (hb : v ≤ 1703 / 100) : |zeroHeadPhase g v| ≤ 11846 / 10000 - 355 / 10000 := by
  exact
    pairCheck_sound (a := 1652) (b := 1703) (k := 355) [⟨6, 7, 13, 123⟩] (by decide +kernel) hm hp
      hl hu ha hb

/-- On [1703/100, 1801/100] the disjoint pairs save at least 353/10000.
The kernel checks the integer tests before transfer to the real sum. -/
private theorem cell1703 {g : Fin 29 → ℝ} (hm : StrictMono g) (hp : ∀ i, 0 < g i)
    (hl : LowZero100LowerBounds g) (hu : LowZero100UpperBounds g) {v : ℝ} (ha : 1703 / 100 ≤ v)
    (hb : v ≤ 1801 / 100) : |zeroHeadPhase g v| ≤ 11846 / 10000 - 353 / 10000 := by
  exact
    pairCheck_sound (a := 1703) (b := 1801) (k := 353) [⟨14, 15, 11, 124⟩, ⟨26, 27, 7, 139⟩]
      (by decide +kernel) hm hp hl hu ha hb

/-- On [2199/100, 2226/100] the disjoint pairs save at least 609/10000.
The kernel checks the integer tests before transfer to the real sum. -/
private theorem cell2199 {g : Fin 29 → ℝ} (hm : StrictMono g) (hp : ∀ i, 0 < g i)
    (hl : LowZero100LowerBounds g) (hu : LowZero100UpperBounds g) {v : ℝ} (ha : 2199 / 100 ≤ v)
    (hb : v ≤ 2226 / 100) : |zeroHeadPhase g v| ≤ 11846 / 10000 - 609 / 10000 := by
  exact
    pairCheck_sound (a := 2199) (b := 2226) (k := 609) [⟨6, 7, 17, 68⟩] (by decide +kernel) hm hp hl
      hu ha hb

/-- Bound the absolute phase sum for 1381/100 ≤ v ≤ 1571/100.
The first six cells save at least 2398/10000 from the reciprocal bound. -/
theorem phase_le_9448 {g : Fin 29 → ℝ} (hm : StrictMono g) (hp : ∀ i, 0 < g i)
    (hl : LowZero100LowerBounds g) (hu : LowZero100UpperBounds g) {v : ℝ} (ha : 1381 / 100 ≤ v)
    (hb : v ≤ 1571 / 100) : |zeroHeadPhase g v| ≤ 9448 / 10000 := by
  rcases le_total v (1404 / 100) with h | h1404
  · exact (cell1381 hm hp hl hu ha h).trans (by norm_num only)
  rcases le_total v (1435 / 100) with h | h1435
  · exact (cell1404 hm hp hl hu h1404 h).trans (by norm_num only)
  rcases le_total v (1476 / 100) with h | h1476
  · exact (cell1435 hm hp hl hu h1435 h).trans (by norm_num only)
  rcases le_total v (1514 / 100) with h | h1514
  · exact (cell1476 hm hp hl hu h1476 h).trans (by norm_num only)
  rcases le_total v (1537 / 100) with h | h1537
  · exact (cell1514 hm hp hl hu h1514 h).trans (by norm_num only)
  exact (cell1537 hm hp hl hu h1537 hb).trans (by norm_num only)

/-- Bound the absolute phase sum for 1571/100 ≤ v ≤ 1801/100.
The next three cells save at least 350/10000 from the reciprocal bound. -/
private theorem phase_le_11496_late {g : Fin 29 → ℝ} (hm : StrictMono g) (hp : ∀ i, 0 < g i)
    (hl : LowZero100LowerBounds g) (hu : LowZero100UpperBounds g) {v : ℝ} (ha : 1571 / 100 ≤ v)
    (hb : v ≤ 1801 / 100) : |zeroHeadPhase g v| ≤ 11496 / 10000 := by
  rcases le_total v (1652 / 100) with h | h1652
  · exact (cell1571 hm hp hl hu ha h).trans (by norm_num only)
  rcases le_total v (1703 / 100) with h | h1703
  · exact (cell1652 hm hp hl hu h1652 h).trans (by norm_num only)
  exact (cell1703 hm hp hl hu h1703 hb).trans (by norm_num only)

/-- Bound the absolute phase sum for 2199/100 ≤ v ≤ 2226/100.
A single pair saves 609/10000 throughout the transition to the high theta bound. -/
theorem phase_le_11237 {g : Fin 29 → ℝ} (hm : StrictMono g) (hp : ∀ i, 0 < g i)
    (hl : LowZero100LowerBounds g) (hu : LowZero100UpperBounds g) {v : ℝ} (ha : 2199 / 100 ≤ v)
    (hb : v ≤ 2226 / 100) : |zeroHeadPhase g v| ≤ 11237 / 10000 := by
  exact (cell2199 hm hp hl hu ha hb).trans (by norm_num only)

/-- Across all nine contiguous psi cells, the normalized zero head has
absolute value at most 1.1496. Retain the stronger early bound separately. -/
theorem phase_le_11496 {g : Fin 29 → ℝ} (hm : StrictMono g) (hp : ∀ i, 0 < g i)
    (hl : LowZero100LowerBounds g) (hu : LowZero100UpperBounds g) {v : ℝ} (ha : 1381 / 100 ≤ v)
    (hb : v ≤ 1801 / 100) : |zeroHeadPhase g v| ≤ 11496 / 10000 := by
  rcases le_total v (1571 / 100) with h | h
  · exact (phase_le_9448 hm hp hl hu ha h).trans (by norm_num only)
  · exact phase_le_11496_late hm hp hl hu h hb

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
