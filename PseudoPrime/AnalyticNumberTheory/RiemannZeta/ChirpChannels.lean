/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChirpRebase
import all PseudoPrime.Analysis.PackedMesh
import all PseudoPrime.Analysis.PackedCycle
import all PseudoPrime.Analysis.SignedCycle
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChirpSource

/-! # Packing frequency rows into convolution channels -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Pack a list as successive 200-bit fields, lowest first. The
recurrence agrees with the finite-sum definition of meshPack. -/
private def rowPack (l : List ℕ) : ℕ :=
  l.foldr (fun x s ↦ columnJoin x s 200) 0

/-- A list in increasing index order gives exactly the finite mesh sum. -/
private theorem row_pack_eq {n : ℕ} (x : Fin n → ℕ) :
    rowPack (List.ofFn x) = Analysis.meshPack x := by
  induction n with
  | zero =>
    simp only [rowPack, List.ofFn_zero, List.foldr_nil, Analysis.meshPack, Finset.univ_eq_empty,
      Finset.sum_empty]
  | succ n ih =>
    rw [List.ofFn_succ, rowPack, List.foldr_cons]
    change columnJoin (x 0) (rowPack (List.ofFn fun i : Fin n ↦ x i.succ)) 200 = _
    rw [ih, columnJoin, Nat.shiftLeft_eq, Analysis.meshPack, Analysis.meshPack, Fin.sum_univ_succ]
    simp only [Fin.val_zero, show Analysis.meshRadix 0 = 1 by decide, mul_one, Fin.val_succ,
      Analysis.mesh_radix_add, show Analysis.meshRadix 1 = 2 ^ 200 by decide, Finset.sum_mul,
      mul_assoc]

/-- Concatenation shifts the tail past the entire first row. -/
private theorem row_pack_append (l r : List ℕ) :
    rowPack (l ++ r) = rowPack l + rowPack r * Analysis.meshRadix l.length := by
  induction l with
  | nil =>
    simp only [List.nil_append, List.length_nil, show Analysis.meshRadix 0 = 1 by decide, mul_one,
      rowPack, List.foldr_nil, zero_add]
  | cons x l
    ih =>
    have he (v : List ℕ) : rowPack (x :: v) = x + rowPack v * Analysis.meshRadix 1 := by
      rw [rowPack, List.foldr_cons, columnJoin, Nat.shiftLeft_eq,
        show Analysis.meshRadix 1 = 2 ^ 200 by decide, rowPack]
    rw [List.cons_append, he, he, ih, List.length_cons, Analysis.mesh_radix_add]
    ring

/-- An empty frequency contributes exactly one convolution bias in
every channel. A run of such frequencies requires just one mask. -/
private theorem row_pack_const (n a : ℕ) :
    rowPack (List.replicate n a) = a * Analysis.meshOnes n := by
  have hs (k : ℕ) : Analysis.meshOnes (k + 1) = 1 + Analysis.meshRadix 1 * Analysis.meshOnes k := by
    apply mul_left_cancel₀ (by decide : Analysis.meshRadix 1 - 1 ≠ 0)
    have he := Analysis.mesh_ones_eq (k + 1)
    rw [Analysis.mesh_radix_add k 1, Analysis.mesh_ones_eq k] at he
    linarith only [he, Nat.sub_add_cancel (Analysis.mesh_radix_pos 1)]
  induction n with
  | zero =>
    rw [List.replicate_zero, rowPack, List.foldr_nil, show Analysis.meshOnes 0 = 0 by decide,
      mul_zero]
  | succ n ih =>
    rw [List.replicate_succ, rowPack, List.foldr_cons]
    change columnJoin a (rowPack (List.replicate n a)) 200 = _
    rw [columnJoin, Nat.shiftLeft_eq, ih, hs, show Analysis.meshRadix 1 = 2 ^ 200 by decide]
    ring

/-- Take one 100-bit component out of each rebased bin and pack it
into a 200-bit convolution channel. Each row contains exactly 32 bins,
and n is the number of trailing unoccupied frequencies. -/
def rowChannel (rows : List (List ℕ)) (n j : ℕ) : ℕ :=
  rows.foldr
    (fun row acc ↦ row.foldr (fun w s ↦ columnJoin (columnField w j) s 200) 0 + (acc <<< 6400))
    (17 * 2 ^ 80 * Analysis.meshOnes n)

/-- The two-level fold treats each row as a contiguous 6400-bit
segment, placing the constant unoccupied suffix above the last row. -/
private theorem row_channel_eq (rows : List (List ℕ)) (n j : ℕ)
    (hl : ∀ row ∈ rows, row.length = 32) :
    rowChannel rows n j =
      rowPack (rows.flatten.map (fun w ↦ columnField w j) ++ List.replicate n (17 * 2 ^ 80)) := by
  induction rows with
  | nil =>
    simp only [rowChannel, List.foldr_nil, List.flatten_nil, List.map_nil, List.nil_append,
      row_pack_const]
  | cons row rows ih =>
    have hr := hl row List.mem_cons_self
    have he := ih (fun l h ↦ hl l (List.mem_cons_of_mem _ h))
    have hshift (v k : ℕ) : v <<< (200 * k) = v * Analysis.meshRadix k := by
      rw [Nat.shiftLeft_eq, Analysis.meshRadix, Nat.shiftLeft_eq, one_mul]
    have h32 (v : ℕ) : v <<< 6400 = v * Analysis.meshRadix 32 := hshift v 32
    rw [List.flatten_cons, List.map_append, List.append_assoc, row_pack_append, List.length_map, hr,
      ← he, rowChannel, List.foldr_cons, h32]
    simp only [rowPack, List.foldr_map, rowChannel]

/-- A row layout includes all frequencies exactly in order after the
implicit empty suffix is restored. No bound on the number of rows is
assumed beyond this equality. -/
structure RowLayout (rows : List (List ℕ)) (n : ℕ) (b : Fin 4096 → ColumnTotal) : Prop where
  /-- Every row occupies 32 consecutive slots. -/
  width : ∀ row ∈ rows, row.length = 32
  /-- The concatenated row data match all rebased frequency totals. -/
  order :
    rows.flatten ++ List.replicate n (ColumnTotal.mk 0 0).rebase = List.ofFn (fun i ↦ (b i).rebase)

/-- Reading a component of the empty bin leaves only the common bias. -/
private theorem empty_field (i : ℕ) (hi : i < 22) :
    columnField (ColumnTotal.mk 0 0).rebase i = 17 * 2 ^ 80 := by
  have ht : (ColumnTotal.mk 0 0).fits := by
    intro j _
    simp only [ColumnTotal.read, Analysis.meshDigit, Nat.zero_div, Nat.zero_mod, Nat.zero_mul,
      Nat.cast_zero, sub_zero, abs_zero, and_self]
    norm_num only
  have hj : i / 2 < 11 := (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr hi
  have hu := column_rebase_read ht _ hj
  simp only [ColumnTotal.read, Analysis.meshDigit, Nat.zero_div, Nat.zero_mod, Nat.zero_mul,
    Nat.cast_zero, sub_zero, zero_add] at hu
  have he := Nat.mod_add_div i 2
  rcases Nat.mod_two_eq_zero_or_one i with ha | ha
  · rw [ha, zero_add] at he
    rw [he] at hu
    exact hu.1
  · rw [ha, Nat.add_comm] at he
    rw [he] at hu
    exact hu.2

variable {rows : List (List ℕ)} {n : ℕ} {b : Fin 4096 → ColumnTotal}

/-- A component projection of a valid layout equals the packed
function of that component over every frequency. -/
theorem RowLayout.channel (h : RowLayout rows n b) (j : ℕ) (hj : j < 22) :
    rowChannel rows n j = Analysis.meshPack (fun i ↦ columnField (b i).rebase j) := by
  have he := congrArg (List.map fun w ↦ columnField w j) h.order
  rw [List.map_append, List.map_replicate, empty_field j hj, List.map_ofFn] at he
  rw [row_channel_eq _ _ _ h.width, he, row_pack_eq]
  rfl

/-- The executable transpose has two common kernel words and eleven
pairs of coefficient words, from the highest Taylor degree down. -/
def sourceFromRows (rows : List (List ℕ)) (n x y : ℕ) : ChirpSource :=
  ⟨x, y,
    (List.range 11).map fun i ↦
      (rowChannel rows n (2 * (10 - i)), rowChannel rows n (2 * (10 - i) + 1))⟩

/-- For bounded totals in frequency order, the executable transpose
constructs all 24 source words required by the convolution verifier. -/
theorem RowLayout.source (h : RowLayout rows n b) (hb : ∀ i, (b i).fits) (c d : Fin 4096 → ℤ) :
    sourceFromRows rows n (Analysis.shiftPack (2 * 2 ^ 80) c) (Analysis.shiftPack (2 * 2 ^ 80) d) =
      chirpFromBins b c d := by
  unfold sourceFromRows chirpFromBins chirpSource
  refine congrArg (ChirpSource.mk _ _) (List.map_congr_left fun i _ ↦ ?_)
  have hj : 10 - i < 11 := Nat.lt_succ_of_le (Nat.sub_le _ _)
  have h1 : 2 * (10 - i) + 1 < 22 := by linarith only [hj]
  rw [h.channel _ (Nat.lt_trans (Nat.lt_succ_self _) h1), h.channel _ h1]
  simp only [Analysis.shiftPack, (column_rebase_read (hb _) _ hj).1,
    (column_rebase_read (hb _) _ hj).2]

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
