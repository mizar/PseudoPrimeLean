/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineMassHorner
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineMassHorner
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedComputedInput
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedConvolutionWindow

/-! # Horner evaluation in short, consecutive sample groups -/

-- The implementation refers to the private candidate sample blocks.
set_option linter.privateModule false

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- A certified replacement for the rows in a block leaves its rounded
Horner interval unchanged. Rows outside the block are never visited. -/
theorem refined_mass_block_congr (G : ℤ) (r : Analysis.IntegerInterval)
    {row other : ℕ → Analysis.IntegerInterval} {start len : ℕ}
    (h : ∀ j, start ≤ j → j < start + len → row j = other j) (acc : Analysis.IntegerInterval) :
    refinedMassBlock G r row start len acc = refinedMassBlock G r other start len acc := by
  induction len generalizing start with
  | zero => simp only [refinedMassBlock, List.range'_zero, List.reverse_nil, List.foldl_nil]
  | succ n
    ih =>
    rw [show n + 1 = 1 + n from Nat.add_comm .., refined_mass_block_append,
      refined_mass_block_append]
    have htail : ∀ j, start + 1 ≤ j → j < start + 1 + n → row j = other j := fun j hlo hhi ↦
      h j ((Nat.le_add_right start 1).trans hlo)
        (by simpa only [Nat.add_assoc, Nat.add_comm 1 n] using hhi)
    rw [ih htail]
    simp only [refinedMassBlock, List.range'_succ, List.range'_zero, List.reverse_cons,
      List.reverse_nil, List.nil_append, List.foldl_cons, List.foldl_nil,
      h start le_rfl (Nat.lt_add_of_pos_right (Nat.succ_pos n))]

/-- Lift both nonnegative tick counts without changing their scale. -/
def tickInterval (t : ℕ × ℕ) : Analysis.IntegerInterval :=
  ⟨t.1, t.2⟩

/-- Round a product outwards at the positive scale G. The upper division adds
G - 1 before taking the floor, so an exact product gets no extra tick. -/
def tickProduct (G l u : ℕ) (t : ℕ × ℕ) : ℕ × ℕ :=
  (l * t.1 / G, (u * t.2 + (G - 1)) / G)

/-- For ordered nonnegative inputs the floor cannot exceed the ceiling.
This supplies the invariant at the next Horner step. -/
theorem tick_product_le {G l u : ℕ} {t : ℕ × ℕ} (hr : l ≤ u) (ht : t.1 ≤ t.2) :
    (tickProduct G l u t).1 ≤ (tickProduct G l u t).2 := by
  exact Nat.div_le_div_right ((Nat.mul_le_mul hr ht).trans (Nat.le_add_right _ _))

/-- The natural ceiling agrees with outward Euclidean rounding at every
positive scale. Use both inequalities defining the integer quotient. -/
private theorem tick_ceil_eq {G : ℕ} (hg : 0 < G) (x : ℕ) :
    (↑((x + (G - 1)) / G) : ℤ) = -(-(x : ℤ) / G) := by
  rw [Int.natCast_ediv, Int.natCast_add, Int.natCast_sub hg, Int.natCast_one]
  have hg' := Int.natCast_pos.mpr hg
  have h := (Int.ediv_eq_iff_of_pos hg').mp (rfl : ((x : ℤ) + (G - 1 : ℤ)) / G = _)
  apply neg_injective
  rw [neg_neg, eq_comm, Int.ediv_eq_iff_of_pos hg', neg_mul]
  exact ⟨by linarith only [Int.add_one_le_of_lt h.2], by linarith only [h.1]⟩

/-- The two diagonal products give exactly the original four-corner enclosure.
The order assumptions are established afresh at each Horner step. -/
theorem tick_product_eq {G l u : ℕ} {t : ℕ × ℕ} (hg : 0 < G) (hr : l ≤ u) (ht : t.1 ≤ t.2) :
    tickInterval (tickProduct G l u t) = Analysis.roundedProduct G ⟨l, u⟩ (tickInterval t) := by
  have hr' := Int.ofNat_le.mpr hr
  have ht' := Int.ofNat_le.mpr ht
  dsimp only [tickInterval, tickProduct, Analysis.roundedProduct, Analysis.roundInterval]
  rw [tick_ceil_eq hg]
  simp only [min_eq_left (mul_le_mul_of_nonneg_left ht' (Int.natCast_nonneg l)),
    min_eq_left (mul_le_mul_of_nonneg_left ht' (Int.natCast_nonneg u)),
    min_eq_left (mul_le_mul_of_nonneg_right hr' (Int.natCast_nonneg t.1)),
    max_eq_right (mul_le_mul_of_nonneg_left ht' (Int.natCast_nonneg l)),
    max_eq_right (mul_le_mul_of_nonneg_left ht' (Int.natCast_nonneg u)),
    max_eq_right (mul_le_mul_of_nonneg_right hr' (Int.natCast_nonneg t.2)), Int.natCast_ediv,
    Int.natCast_mul]

/-- Reinterpret a natural tick interval as an ordered integer interval.
Nonnegative input endpoints make this inverse exact. -/
theorem tick_interval_toNat {a : Analysis.IntegerInterval} (ha : 0 ≤ a.lower)
    (ha' : a.lower ≤ a.upper) : tickInterval (a.lower.toNat, a.upper.toNat) = a := by
  simp only [tickInterval, Int.toNat_of_nonneg ha, Int.toNat_of_nonneg (ha.trans ha')]

/-- Remove the stored offset at scale G. Both components represent the same
signed sample, for either the mass or the pole weighting. -/
private def samplePoint (G : ℤ) (d : ℕ) : Analysis.IntegerInterval :=
  let z := ((d : ℤ) - 2000000000000000) * G
  ⟨z, z⟩

/-- Add one shifted digit before cancelling the offset. Test the complete lower
endpoint, since a negative sample can still leave a nonnegative suffix. -/
private def addSample (G d : ℕ) (t : ℕ × ℕ) : Option (ℕ × ℕ) :=
  let z := d * G
  let b := 2000000000000000 * G
  let x := z + t.1
  if b ≤ x then some (x - b, z + t.2 - b) else none

/-- Read one 128-bit sample at a time, adding the rows from right to left.
A negative intermediate lower bound requests the original signed evaluation. -/
private def sampleTicks (G l u : ℕ) (acc : ℕ × ℕ) : ℕ → ℕ → Option (ℕ × ℕ)
  | 0, _ => some acc
  | n + 1, bits =>
    match sampleTicks G l u acc n (bits >>> 128) with
    | none => none
    | some t => addSample G (bits % (2 ^ 128)) (tickProduct G l u t)

/-- A successful addition preserves order and is exact over the integers.
The lower-endpoint test also prevents truncation at the upper endpoint. -/
private theorem add_sample_eq {G d : ℕ} {t out : ℕ × ℕ} (ht : t.1 ≤ t.2)
    (h : addSample G d t = some out) :
    out.1 ≤ out.2 ∧ tickInterval out = (samplePoint G d).add (tickInterval t) := by
  unfold addSample at h
  dsimp only at h
  split at h
  · rename_i hb
    obtain rfl := Option.some.inj h
    have hle := Nat.add_le_add_left ht (d * G)
    refine ⟨Nat.sub_le_sub_right hle _, ?_⟩
    dsimp only [tickInterval, samplePoint, Analysis.IntegerInterval.add]
    rw [Int.natCast_sub hb, Int.natCast_sub (hb.trans hle)]
    simp only [Int.natCast_add, Int.natCast_mul, Nat.cast_ofNat]
    congr 1 <;> ring
  · contradiction

/-- Dropping the first sample increments the digit index by one without
forming any power larger than the group itself. -/
private theorem next_digit (bits j : ℕ) :
    refinedBinaryDigit bits (1 + j) = refinedBinaryDigit (bits >>> 128) j := by
  rw [refinedBinaryDigit, Nat.mul_add, Nat.mul_one, Nat.shiftRight_add, refinedBinaryDigit]

/-- A successful natural fold computes the original Horner interval. The
index hypothesis identifies each row without mentioning a concrete input. -/
private theorem sample_ticks_eq {G l u : ℕ} (hg : 0 < G) (hr : l ≤ u) {acc : ℕ × ℕ}
    (ha : acc.1 ≤ acc.2) (row : ℕ → Analysis.IntegerInterval) {n bits offset : ℕ}
    (hf : ∀ j < n, row (offset + j) = samplePoint G (refinedBinaryDigit bits j)) {out : ℕ × ℕ}
    (h : sampleTicks G l u acc n bits = some out) :
    out.1 ≤ out.2 ∧
      tickInterval out = refinedMassBlock G ⟨l, u⟩ row offset n (tickInterval acc) := by
  induction n generalizing bits offset out with
  | zero =>
    obtain rfl := Option.some.inj h
    exact ⟨ha, by simp only [refinedMassBlock, List.range'_zero, List.reverse_nil, List.foldl_nil]⟩
  | succ n ih =>
    rw [sampleTicks] at h
    cases ht : sampleTicks G l u acc n (bits >>> 128) with
    | none =>
      rw [ht] at h; contradiction
    | some t =>
      rw [ht] at h
      have htail :
        ∀ j < n, row (offset + 1 + j) = samplePoint G (refinedBinaryDigit (bits >>> 128) j) := by
        intro j hj
        rw [Nat.add_assoc,
          hf _
            (by
              rw [Nat.add_comm 1 j]; exact Nat.succ_lt_succ hj),
          next_digit]
      obtain ⟨hle, he⟩ := ih htail ht
      obtain ⟨h₁, h₂⟩ := add_sample_eq (tick_product_le hr hle) h
      refine ⟨h₁, ?_⟩
      have hhead := hf 0 (Nat.succ_pos n)
      simp only [Nat.add_zero, refinedBinaryDigit, Nat.mul_zero, Nat.shiftRight_zero] at hhead
      rw [h₂, tick_product_eq hg hr hle, he, show n + 1 = 1 + n from Nat.add_comm ..,
        refined_mass_block_append]
      simp only [refinedMassBlock, List.range'_succ, List.range'_zero, List.reverse_cons,
        List.reverse_nil, List.nil_append, List.foldl_cons, List.foldl_nil, hhead]

/-- A successful tick calculation recovers the original signed block
after casting the scale, the ratio and the suffix back to the integers. -/
private theorem sample_tick_result {G : ℤ} {r acc : Analysis.IntegerInterval} (hg : 0 < G)
    (hr : 0 ≤ r.lower) (hr' : r.lower ≤ r.upper) (ha : 0 ≤ acc.lower) (ha' : acc.lower ≤ acc.upper)
    (offset : ℕ) {bits len : ℕ} {out : ℕ × ℕ}
    (h :
      sampleTicks G.toNat r.lower.toNat r.upper.toNat (acc.lower.toNat, acc.upper.toNat) len bits =
        some out) :
    tickInterval out =
      refinedMassBlock G r (fun j ↦ samplePoint G (refinedBinaryDigit bits (j - offset))) offset len
        acc := by
  have hg' : 0 < G.toNat :=
    Int.natCast_pos.mp
      (by
        rw [Int.toNat_of_nonneg hg.le]; exact hg)
  let row := fun j ↦ samplePoint G (refinedBinaryDigit bits (j - offset))
  have hf : ∀ j < len, row (offset + j) = samplePoint G.toNat (refinedBinaryDigit bits j) := by
    intro j _
    simp only [row, Int.toNat_of_nonneg hg.le, Nat.add_sub_cancel_left]
  have he := (sample_ticks_eq hg' (Int.toNat_le_toNat hr') (Int.toNat_le_toNat ha') row hf h).2
  rw [tick_interval_toNat ha ha', Int.toNat_of_nonneg hg.le, Int.toNat_of_nonneg hr,
    Int.toNat_of_nonneg (hr.trans hr')] at he
  exact he

/-- Read at most 256 samples per group. Use natural arithmetic when the ratio
and the suffix allow it, and return to signed arithmetic on any failed check. -/
private noncomputable def sampleGroup (G : ℤ) (ratio : Analysis.IntegerInterval)
    (start offset len : ℕ) (acc : Analysis.IntegerInterval) : Analysis.IntegerInterval :=
  let bits := computedWindow (start + offset) len
  let signed :=
    refinedMassBlock G ratio (fun j ↦ samplePoint G (refinedBinaryDigit bits (j - offset))) offset
      len acc
  if
      0 < G ∧
        0 ≤ ratio.lower ∧ ratio.lower ≤ ratio.upper ∧ 0 ≤ acc.lower ∧ acc.lower ≤ acc.upper then
    match
      sampleTicks G.toNat ratio.lower.toNat ratio.upper.toNat (acc.lower.toNat, acc.upper.toNat) len
        bits with
    | some t => tickInterval t
    | none => signed
  else signed

/-- Irrespective of the branch taken, the local integer endpoints are exact. -/
private theorem sample_group_local (G : ℤ) (r : Analysis.IntegerInterval) (start offset len : ℕ)
    (acc : Analysis.IntegerInterval) :
    sampleGroup G r start offset len acc =
      refinedMassBlock G r
        (fun j ↦
          samplePoint G (refinedBinaryDigit (computedWindow (start + offset) len) (j - offset)))
        offset len acc := by
  unfold sampleGroup
  dsimp only
  split
  · rename_i h
    obtain ⟨hg, hr, hr', ha, ha'⟩ := h
    split
    · rename_i _ ht
      exact sample_tick_result hg hr hr' ha ha' offset ht
    · rfl
  · rfl

/-- Split off groups at the left and evaluate them from right to left.
With len / 256 splits, the final group has fewer than 256 rows. -/
private noncomputable def sampleGroups (G : ℤ) (ratio : Analysis.IntegerInterval) (start : ℕ) :
    ℕ → ℕ → ℕ → Analysis.IntegerInterval → Analysis.IntegerInterval
  | 0, offset, len, acc => sampleGroup G ratio start offset len acc
  | n + 1, offset, len, acc =>
    let m := min 256 len
    let right := sampleGroups G ratio start n (offset + m) (len - m) acc
    sampleGroup G ratio start offset m right

/-- A subwindow reads the same digits as the larger window, indexed relative
to its own left endpoint. This equality preserves each individual rounding. -/
private theorem sample_group_eq (G : ℤ) (ratio : Analysis.IntegerInterval)
    (start offset len total : ℕ) (he : offset + len ≤ total) (acc : Analysis.IntegerInterval) :
    sampleGroup G ratio start offset len acc =
      refinedMassBlock G ratio
        (fun j ↦
          samplePoint G (refinedBinaryDigit (refinedDigitWindow computedSampleWord start total) j))
        offset len acc := by
  rw [sample_group_local]
  apply refined_mass_block_congr
  intro j hj ht
  have hk : j - offset < len := Nat.sub_lt_left_of_lt_add hj ht
  rw [← computed_window_eq, refined_digit_window_get _ _ _ _ hk,
    refined_digit_window_get _ _ _ _ (ht.trans_le he), Nat.add_assoc, Nat.add_sub_of_le hj]

/-- Splitting the fold does not change either interval endpoint. Adjacent blocks
compose exactly even when the samples and ratio are signed. -/
private theorem sample_groups_eq (G : ℤ) (ratio : Analysis.IntegerInterval)
    (start total n offset len : ℕ) (he : offset + len ≤ total) (acc : Analysis.IntegerInterval) :
    sampleGroups G ratio start n offset len acc =
      refinedMassBlock G ratio
        (fun j ↦
          samplePoint G (refinedBinaryDigit (refinedDigitWindow computedSampleWord start total) j))
        offset len acc := by
  induction n generalizing offset len with
  | zero => exact sample_group_eq G ratio start offset len total he acc
  | succ n ih =>
    have hm := min_le_right 256 len
    have ha : offset + min 256 len + (len - min 256 len) ≤ total := by
      rw [Nat.add_assoc, Nat.add_sub_of_le hm]
      exact he
    rw [sampleGroups]
    rw [ih _ _ ha, sample_group_eq G ratio _ _ _ total ((Nat.add_le_add_left hm _).trans he), ←
      refined_mass_block_append, Nat.add_sub_of_le hm]

/-- Apply the short evaluation to a complete window, starting at local index zero.
The power-of-two input base is independent of the fixed-point scale G. -/
noncomputable def sampledHorner (G : ℤ) (ratio : Analysis.IntegerInterval) (start len : ℕ)
    (acc : Analysis.IntegerInterval) : Analysis.IntegerInterval :=
  sampleGroups G ratio start (len / 256) 0 len acc

/-- Both computed endpoints agree with the single-window expression for all starts,
lengths and suffix intervals. No combination of rounding errors is needed. -/
theorem sampled_horner_eq (G : ℤ) (ratio : Analysis.IntegerInterval) (start len : ℕ)
    (acc : Analysis.IntegerInterval) :
    sampledHorner G ratio start len acc =
      refinedMassBlock G ratio
        (fun j ↦
          samplePoint G (refinedBinaryDigit (refinedDigitWindow computedSampleWord start len) j))
        0 len acc := by
  exact sample_groups_eq G ratio start len (len / 256) 0 len (Nat.zero_add len).le acc

end PseudoPrime.PrimeTestBounds.MillerRabin
