/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChirpChannels
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChirpRotate

/-! # From interleaved column records to the input of a transform block -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Each record stores four translated 88-bit coordinates followed by
the unchanged residual. The second pair is the one-block multiplier. -/
def packRotation (x y a b d : ℕ) : ℕ :=
  columnJoin x (columnJoin y (columnJoin a (columnJoin b d 88) 88) 88) 88

/-- A record is decoded, rotated and reduced to the three fields
needed to generate the Taylor series of the next block. -/
def readRotation (v : ℕ) : ℕ × ℕ × ℕ :=
  let t :=
    columnRotate (v % 2 ^ 88) ((v >>> 88) % 2 ^ 88) ((v >>> 176) % 2 ^ 88) ((v >>> 264) % 2 ^ 88)
  (t.1, t.2, v >>> 352)

/-- One 88-bit shift discards exactly the low coordinate. -/
private theorem shift_join {x : ℕ} (hx : x < 2 ^ 88) (y : ℕ) : columnJoin x y 88 >>> 88 = y := by
  rw [columnJoin, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow,
    Nat.add_mul_div_right _ _ (by decide : 0 < 2 ^ 88), Nat.div_eq_of_lt hx, Nat.zero_add]

/-- Reduction modulo the field radix recovers the low coordinate. -/
private theorem mod_join {x : ℕ} (hx : x < 2 ^ 88) (y : ℕ) : columnJoin x y 88 % 2 ^ 88 = x := by
  rw [columnJoin, Nat.shiftLeft_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx]

/-- Four bounded coordinates are recovered without overlap. The residual
is the last field and needs no truncation before rotation. -/
theorem read_rotation_eq {x y a b : ℕ} (d : ℕ) (hx : x < 2 ^ 88) (hy : y < 2 ^ 88) (ha : a < 2 ^ 88)
    (hb : b < 2 ^ 88) :
    readRotation (packRotation x y a b d) =
      ((columnRotate x y a b).1, (columnRotate x y a b).2, d) := by
  have he (u j : ℕ) : u >>> (j + 88) = (u >>> j) >>> 88 := by
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, pow_add,
      Nat.div_div_eq_div_mul]
  simp only [readRotation, packRotation, he _ 264, he _ 176, he _ 88, shift_join hx, shift_join hy,
    shift_join ha, shift_join hb, mod_join hx, mod_join hy, mod_join ha, mod_join hb]

/-- Signed coordinates that fit the translation occupy fewer than
88 bits after adding the bias. -/
theorem shifted_lt {x : ℤ} (hx : |x| ≤ (columnBias : ℤ)) : (x + columnBias).toNat < 2 ^ 88 := by
  have hh : (x + columnBias).toNat ≤ 2 * columnBias := by
    rw [Int.toNat_le, Nat.cast_mul, Nat.cast_ofNat, two_mul]
    exact add_le_add_left (abs_le.mp hx).2 _
  exact hh.trans_lt (by decide)

/-- A record for the current block needs no rotation. Its last field
follows the two 88-bit coordinates directly. -/
def readInitial (v : ℕ) : ℕ × ℕ × ℕ :=
  (v % 2 ^ 88, (v >>> 88) % 2 ^ 88, v >>> 176)

/-- The three-field layout preserves both inputs and the residual. -/
theorem read_initial_eq {x y : ℕ} (d : ℕ) (hx : x < 2 ^ 88) (hy : y < 2 ^ 88) :
    readInitial (columnJoin x (columnJoin y d 88) 88) = (x, y, d) := by
  have he (u : ℕ) : u >>> 176 = (u >>> 88) >>> 88 := by
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
      Nat.div_div_eq_div_mul, ← pow_add]
  simp only [readInitial, he, shift_join hx, shift_join hy, mod_join hx, mod_join hy]

/-- A bin is evaluated from its own records. Each complex series is
computed once and its accumulated offset is replaced before transposition. -/
def recordTotal (decode : ℕ → ℕ × ℕ × ℕ) (l : List ℕ) : ℕ :=
  let word := l.foldr (fun v s ↦ columnSeries (decode v).1 (decode v).2.1 (decode v).2.2 0 10 + s) 0
  (ColumnTotal.mk word l.length).rebase

/-- Decoding directly inside the fold avoids building an intermediate
list and yields the same translated total as the specification. -/
private theorem record_total_eq (decode : ℕ → ℕ × ℕ × ℕ) :
    recordTotal decode = (fun l ↦ (columnFold l).rebase) ∘ List.map decode := by
  funext l
  rw [Function.comp_apply, columnFold, List.foldr_map, List.length_map]
  rfl

/-- A record layout has 32 bins per row. After appending n empty bins,
the decoded contents agree with the per-frequency lists in index order. -/
structure RecordLayout (decode : ℕ → ℕ × ℕ × ℕ) (rows : List (List (List ℕ))) (n : ℕ)
    (bins : Fin 4096 → List (ℕ × ℕ × ℕ)) : Prop where
  /-- Each row covers 32 consecutive frequencies. -/
  width : ∀ row ∈ rows, row.length = 32
  /-- Empty padding is permitted only after the last explicit bin. -/
  order : rows.flatten.map (List.map decode) ++ List.replicate n [] = List.ofFn bins

/-- Passing from a record layout to rebased totals preserves the
row widths, ordering, and implicit suffix of unoccupied frequencies. -/
theorem RecordLayout.totals {decode : ℕ → ℕ × ℕ × ℕ} {rows : List (List (List ℕ))} {n : ℕ}
    {bins : Fin 4096 → List (ℕ × ℕ × ℕ)} (h : RecordLayout decode rows n bins) :
    RowLayout (rows.map (List.map (recordTotal decode))) n (fun i ↦ columnFold (bins i)) := by
  constructor
  · intro row hr
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hr
    rw [List.length_map, h.width _ hv]
  · have he := congrArg (List.map fun l ↦ (columnFold l).rebase) h.order
    rw [List.map_append, List.map_map, List.map_replicate, List.map_ofFn] at he
    rw [← List.map_flatten, record_total_eq]
    exact he

/-- Combine record decoding, Taylor updates and channel assembly.
Only the two kernel words are supplied separately. -/
def sourceFromRecords (decode : ℕ → ℕ × ℕ × ℕ) (rows : List (List (List ℕ))) (n x y : ℕ) :
    ChirpSource :=
  sourceFromRows (rows.map (List.map (recordTotal decode))) n x y

/-- With bounded totals and an ordered record layout, the computed
source coincides with the transform on signed frequency sums. -/
theorem RecordLayout.source {decode : ℕ → ℕ × ℕ × ℕ} {rows : List (List (List ℕ))} {n : ℕ}
    {bins : Fin 4096 → List (ℕ × ℕ × ℕ)} (h : RecordLayout decode rows n bins)
    (hb : ∀ i, (columnFold (bins i)).fits) (c d : Fin 4096 → ℤ) :
    sourceFromRecords decode rows n (Analysis.shiftPack (2 * 2 ^ 80) c)
        (Analysis.shiftPack (2 * 2 ^ 80) d) =
      chirpFromBins (fun i ↦ columnFold (bins i)) c d := by
  exact h.totals.source hb c d

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
