/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChirpChannels
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChirpChannels
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChirpStripe
import all PseudoPrime.Analysis.PackedMesh

/-! # Packing both convolution channels in one pass -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Keep the lower hundred bits of each of the first n base-2^200 digits. -/
def channelMask (n : ℕ) : ℕ :=
  (2 ^ 100 - 1) * Analysis.meshOnes n

/-- A longer mask places the previous mask above the first low half. -/
private theorem channel_mask_succ (n : ℕ) :
    channelMask (n + 1) = (2 ^ 100 - 1) + 2 ^ 200 * channelMask n := by
  have hs : Analysis.meshOnes (n + 1) = 1 + Analysis.meshRadix 1 * Analysis.meshOnes n := by
    apply mul_left_cancel₀ (by decide : Analysis.meshRadix 1 - 1 ≠ 0)
    have he := Analysis.mesh_ones_eq (n + 1)
    rw [Analysis.mesh_radix_add n 1, Analysis.mesh_ones_eq n] at he
    linarith only [he, Nat.sub_add_cancel (Analysis.mesh_radix_pos 1)]
  rw [channelMask, channelMask, hs, show Analysis.meshRadix 1 = 2 ^ 200 by decide, mul_add, mul_one,
    mul_left_comm (2 ^ 100 - 1)]

/-- For a shift of zero or one half, the selected field lies inside the first digit. -/
private theorem pair_field {d : ℕ} (hd : d ≤ 1) (x : ℕ) :
    columnField (x % 2 ^ 200) d = columnField x d := by
  rcases Nat.eq_or_lt_of_le hd with h | h
  · subst d
    rw [columnField, columnField, Nat.mul_one, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
      show (2 : ℕ) ^ 200 = 2 ^ 100 * 2 ^ 100 by decide, Nat.mod_mul_right_div_self, Nat.mod_mod]
  · have hz := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h)
    rw [hz, columnField, columnField, Nat.mul_zero, Nat.shiftRight_zero, Nat.shiftRight_zero,
      Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by decide : 100 ≤ 200))]

/-- Removing the lowest digit commutes with the initial half-digit shift. -/
private theorem channel_split {d : ℕ} (hd : d ≤ 1) (x n : ℕ) :
    ((x >>> (100 * d)) &&& channelMask (n + 1)) =
      columnField (x % 2 ^ 200) d +
        2 ^ 200 * (((x / 2 ^ 200) >>> (100 * d)) &&& channelMask n) := by
  rw [channel_mask_succ, mask_split _ _ _ (by decide), Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by decide : 100 ≤ 200)), pair_field hd, columnField,
    Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul,
    Nat.div_div_eq_div_mul, Nat.mul_comm (2 ^ (100 * d))]

/-- Masking all slots agrees with reading the same component from each bounded digit. -/
private theorem channel_read {d : ℕ} (hd : d ≤ 1) (xs : List ℕ) (hx : ∀ x ∈ xs, x < 2 ^ 200) :
    ((rowPack xs >>> (100 * d)) &&& channelMask xs.length) =
      rowPack (xs.map fun x => columnField x d) := by
  induction xs with
  | nil => simp only [rowPack, List.foldr_nil, List.map_nil, Nat.zero_shiftRight, Nat.zero_and]
  | cons x xs
    ih =>
    have hs (a : ℕ) (l : List ℕ) : rowPack (a :: l) = a + 2 ^ 200 * rowPack l := by
      rw [rowPack, List.foldr_cons, columnJoin, Nat.shiftLeft_eq, Nat.mul_comm _ (2 ^ 200)]
      rfl
    have ht := hx x List.mem_cons_self
    rw [List.length_cons, channel_split hd, hs, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ht,
      Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt ht, Nat.zero_add, List.map_cons,
      ih (fun y hy => hx y (List.mem_cons_of_mem _ hy)), hs]

/-- Each input digit is the pair of adjacent coordinate fields at degree j. -/
def channelDigit (w j : ℕ) : ℕ :=
  (w >>> (200 * j)) % 2 ^ 200

/-- Recovering either half of a paired digit is exactly the original column selection. -/
private theorem channel_field {d : ℕ} (hd : d ≤ 1) (w j : ℕ) :
    columnField (channelDigit w j) d = columnField w (2 * j + d) := by
  rw [channelDigit, pair_field hd, columnField, columnField, Nat.shiftRight_eq_div_pow,
    Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_add,
    Nat.mul_add, ← Nat.mul_assoc]

/-- The padding digit has the convolution bias in both halves. -/
def channelPad : ℕ :=
  (1 + 2 ^ 100) * (17 * 2 ^ 80)

/-- Both components of the padding contribute the same bias as in one channel. -/
private theorem channel_pad_field {d : ℕ} (hd : d ≤ 1) :
    columnField channelPad d = 17 * 2 ^ 80 := by
  rcases Nat.eq_or_lt_of_le hd with h | h
  · subst d
    decide
  · rw [Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h)]
    decide

/-- Pack each pair once, placing all trailing empty frequencies above the last row. -/
def channelData (rows : List (List ℕ)) (n j : ℕ) : ℕ :=
  rows.foldr
    (fun row acc => row.foldr (fun w s => columnJoin (channelDigit w j) s 200) 0 + (acc <<< 6400))
    (channelPad * Analysis.meshOnes n)

/-- Specify the ordered list of paired coefficients including the empty suffix. -/
private def channelList (rows : List (List ℕ)) (n j : ℕ) : List ℕ :=
  rows.flatten.map (fun w => channelDigit w j) ++ List.replicate n channelPad

/-- The outer fold advances by precisely 32 digits at every verified row boundary. -/
private theorem channel_data_eq (rows : List (List ℕ)) (n j : ℕ)
    (hl : ∀ row ∈ rows, row.length = 32) :
    channelData rows n j = rowPack (channelList rows n j) := by
  unfold channelList
  induction rows with
  | nil =>
    simp only [channelData, List.foldr_nil, List.flatten_nil, List.map_nil, List.nil_append,
      row_pack_const]
  | cons row rows ih =>
    have hr := hl row List.mem_cons_self
    have he := ih (fun l h => hl l (List.mem_cons_of_mem _ h))
    have hshift (v k : ℕ) : v <<< (200 * k) = v * Analysis.meshRadix k := by
      rw [Nat.shiftLeft_eq, Analysis.meshRadix, Nat.shiftLeft_eq, one_mul]
    have h32 (v : ℕ) : v <<< 6400 = v * Analysis.meshRadix 32 := hshift v 32
    rw [List.flatten_cons, List.map_append, List.append_assoc, row_pack_append, List.length_map, hr,
      ← he, channelData, List.foldr_cons, h32]
    simp only [rowPack, List.foldr_map, channelData]

/-- Every slot, including padding, fits below the radix by construction. -/
private theorem channel_list_lt (rows : List (List ℕ)) (n j : ℕ) :
    ∀ x ∈ channelList rows n j, x < 2 ^ 200 := by
  intro x hx
  rcases List.mem_append.mp hx with h | h
  · obtain ⟨w, _, rfl⟩ := List.mem_map.mp h
    exact Nat.mod_lt _ (by decide)
  · rw [(List.mem_replicate.mp h).2]
    decide

/-- Mask one of the two coordinates from all 4096 slots. The shape conditions
ensure that every input and every padding slot appears once. -/
private theorem channel_half_eq (rows : List (List ℕ)) (n j : ℕ)
    (hl : ∀ row ∈ rows, row.length = 32) (hs : rows.flatten.length + n = 4096) {d : ℕ}
    (hd : d ≤ 1) :
    ((channelData rows n j >>> (100 * d)) &&& channelMask 4096) =
      rowChannel rows n (2 * j + d) := by
  have hn : (channelList rows n j).length = 4096 := by
    rw [channelList, List.length_append, List.length_map, List.length_replicate, hs]
  rw [channel_data_eq rows n j hl, ← hn, channel_read hd _ (channel_list_lt rows n j),
    row_channel_eq rows n _ hl]
  simp only [channelList, List.map_append, List.map_map, Function.comp_def, channel_field hd,
    List.map_replicate, channel_pad_field hd]

/-- Share a single transpose between the two coordinates at degree j. -/
def channelPair (rows : List (List ℕ)) (n j : ℕ) : ℕ × ℕ :=
  let z := channelData rows n j
  (z &&& channelMask 4096, (z >>> 100) &&& channelMask 4096)

/-- Use the paired transpose for a full grid and the reference formula on other layouts. -/
def pairedSource (rows : List (List ℕ)) (n x y : ℕ) : ChirpSource :=
  if rows.all (fun row => row.length == 32) && (rows.flatten.length + n == 4096) then
    ⟨x, y, (List.range 11).map fun i => channelPair rows n (10 - i)⟩
  else sourceFromRows rows n x y

/-- The layout check and the masks preserve all 22 channel inputs to the convolution. -/
theorem paired_source_eq (rows : List (List ℕ)) (n x y : ℕ) :
    pairedSource rows n x y = sourceFromRows rows n x y := by
  unfold pairedSource
  split
  · rename_i h
    simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
    unfold sourceFromRows
    refine congrArg (ChirpSource.mk _ _) (List.map_congr_left fun i _ => ?_)
    have ha := channel_half_eq rows n (10 - i) h.1 h.2 (by decide : 0 ≤ 1)
    have hb := channel_half_eq rows n (10 - i) h.1 h.2 (by decide : 1 ≤ 1)
    simp only [Nat.mul_zero, Nat.shiftRight_zero, Nat.add_zero] at ha
    exact Prod.ext ha hb
  · rfl

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
