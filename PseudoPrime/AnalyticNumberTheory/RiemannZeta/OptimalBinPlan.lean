/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalChirpFields

/-! # Checking ordered frequency rows without expanding the empty suffix -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

variable {m : ℕ} {f : Fin m → Fin 4096}

/-- Check the width of each row, its consecutive column indices and each frequency.
The counters j and k are the next column and bin. The last row must satisfy done. -/
def scanCells (f : Fin m → Fin 4096) (done : ℕ → ℕ → Bool) :
    ℕ → ℕ → List (List (List (Fin m))) → Bool
  | j, k, [] => done j k
  | j, k, row :: rows =>
    row.length == 32 && row.flatten.map Fin.val == List.range' j row.flatten.length &&
      (row.zipIdx k).all (fun b ↦ b.1.all fun i ↦ (f i).val == b.2) &&
      scanCells f done (j + row.flatten.length) (k + row.length) rows

/-- The full scan must consume all m columns and leave precisely n empty bins. -/
def scanBins (f : Fin m → Fin 4096) (n : ℕ) :=
  scanCells f fun j k ↦ j == m && k + n == 4096

/-- Joining two consecutive index ranges produces a single consecutive range. -/
private theorem join_ranges (j a b : ℕ) :
    List.range' j a ++ List.range' (j + a) b = List.range' j (a + b) := by
  simpa only [Nat.one_mul] using List.range'_append (s := j) (m := a) (n := b) (step := 1)

/-- Induction over rows recovers both counters, the complete enumeration
and the association of each column with the bin in which it occurs. -/
private theorem scan_spec {n j k : ℕ} {rows : List (List (List (Fin m)))}
    (h : scanBins f n j k rows = true) :
    (∀ r ∈ rows, r.length = 32) ∧
      j + rows.flatten.flatten.length = m ∧
      k + rows.flatten.length + n = 4096 ∧
      rows.flatten.flatten.map Fin.val = List.range' j rows.flatten.flatten.length ∧
      ∀ b ∈ rows.flatten.zipIdx k, ∀ i ∈ b.1, (f i).val = b.2 := by
  induction rows generalizing j k with
  | nil =>
    simp only [scanBins, scanCells, Bool.and_eq_true, beq_iff_eq] at h
    simp only [List.flatten_nil, List.not_mem_nil, false_implies, implies_true, List.length_nil,
      Nat.add_zero, List.map_nil, List.range'_zero, List.zipIdx_nil, true_and, and_true]
    exact h
  | cons row rows ih =>
    rw [scanBins, scanCells] at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨hw, he⟩, hf⟩, ht⟩ := h
    obtain ⟨hw', hj, hk, he', hf'⟩ := ih ht
    simp only [List.flatten_cons, List.flatten_append, List.length_append, List.map_append,
      List.zipIdx_append]
    refine ⟨fun r hr ↦ ?_, ?_, ?_, ?_, fun b hb i hi ↦ ?_⟩
    · rcases List.mem_cons.mp hr with rfl | hr
      · exact eq_of_beq hw
      · exact hw' r hr
    · rw [← Nat.add_assoc]
      exact hj
    · rw [← Nat.add_assoc]
      exact hk
    · rw [eq_of_beq he, he', join_ranges]
    · rcases List.mem_append.mp hb with hb | hb
      · exact eq_of_beq (List.all_eq_true.mp (List.all_eq_true.mp hf b hb) i hi)
      · exact hf' b hb i hi

/-- The enumeration with values from zero to m minus one is unique. -/
private theorem index_order {xs : List (Fin m)} (h : xs.map Fin.val = List.range' 0 m) :
    xs = List.finRange m := by
  apply List.map_injective_iff.mpr Fin.val_injective
  rw [h]
  apply List.ext_getElem (by rw [List.length_range', List.length_map, List.length_finRange])
  intro i hi hj
  rw [List.getElem_range', Nat.one_mul, Nat.zero_add, List.getElem_map, List.getElem_finRange]
  rfl

/-- Read any list of exactly n entries as a function on Fin n. -/
private theorem enumerate_bins {α : Type} {n : ℕ} (xs : List α) (h : xs.length = n) :
    ∃ l : Fin n → α, xs = List.ofFn l := by
  subst n
  exact ⟨xs.get, (List.ofFn_get xs).symm⟩

/-- An entry of the padded enumeration is either a checked bin or empty. -/
private theorem bin_label {N : ℕ} {f : Fin m → Fin N} {xs : List (List (Fin m))}
    {l : Fin N → List (Fin m)} {n : ℕ} (he : xs ++ List.replicate n [] = List.ofFn l)
    (hf : ∀ b ∈ xs.zipIdx 0, ∀ i ∈ b.1, (f i).val = b.2) (k : Fin N) (i : Fin m) (hi : i ∈ l k) :
    f i = k := by
  have hk : k.val < (List.ofFn l).length := by
    rw [List.length_ofFn]; exact k.isLt
  have hx : i ∈ (List.ofFn l)[k.val] := by
    rw [List.getElem_ofFn]; exact hi
  simp only [← he] at hx
  rcases Nat.lt_or_ge k.val xs.length with ht | ht
  · rw [List.getElem_append_left ht] at hx
    have hu : k.val < (xs.zipIdx 0).length := by
      rw [List.length_zipIdx]; exact ht
    have hv := List.getElem_mem hu
    rw [List.getElem_zipIdx, Nat.zero_add] at hv
    exact Fin.ext (hf _ hv _ hx)
  · rw [List.getElem_append_right ht, List.getElem_replicate] at hx
    exact (List.not_mem_nil hx).elim

/-- The restored enumeration and its labels imply the two parts of the scan. -/
private theorem check_of_padded {N : ℕ} {f : Fin m → Fin N} {xs : List (List (Fin m))}
    {l : Fin N → List (Fin m)} {n : ℕ} (hl : xs ++ List.replicate n [] = List.ofFn l)
    (he : xs.flatten.map Fin.val = List.range' 0 m)
    (hf : ∀ b ∈ xs.zipIdx 0, ∀ i ∈ b.1, (f i).val = b.2) : frequencyCheck f l = true := by
  refine Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩
  · apply beq_iff_eq.mpr
    rw [← List.ofFn_eq_map, ← hl, List.flatten_append, List.flatten_replicate_nil, List.append_nil,
      index_order he]
  · exact
      List.all_eq_true.mpr fun k _ ↦
        List.all_eq_true.mpr fun i hi ↦ beq_iff_eq.mpr (bin_label hl hf k i hi)

/-- The row scan gives both hypotheses used by the transform theorem.
Pad with n empty bins and use the consecutive enumeration for the first
part of the frequency check and the bin labels for its second part. -/
theorem layout_of_scan {rows : List (List (List (Fin m)))} {n : ℕ}
    (h : scanBins f n 0 0 rows = true) :
    ∃ l, frequencyCheck f l = true ∧ FrequencyRows rows n l := by
  obtain ⟨hw, hj, hk, he, hf⟩ := scan_spec h
  rw [Nat.zero_add] at hj hk
  rw [hj] at he
  obtain ⟨l, hl⟩ :=
    enumerate_bins (rows.flatten ++ List.replicate n [])
      (by rw [List.length_append, List.length_replicate, hk] : _ = 4096)
  exact ⟨l, check_of_padded hl he hf, hw, hl⟩

/-- A packed row stores the sizes of successive bins in four-bit fields.
Decode w fields starting at column j. The subsequent scan rejects skipped,
repeated or misplaced indices, including any wraparound from Fin.ofNat. -/
def unpackBins (m : ℕ) [NeZero m] : ℕ → ℕ → ℕ → List (List (Fin m))
  | 0, _, _ => []
  | w + 1, j, v =>
    let c := v % 16
    (List.range' j c).map (Fin.ofNat m) :: unpackBins m w (j + c) (v >>> 4)

/-- A candidate partition of m columns, with the empty suffix counted
separately. The scan validates the width, labels, order and total lengths
before any block uses this layout. -/
structure BinPlan (m : ℕ) where
  /-- Number of trailing empty bins omitted from the transform input. -/
  padding : ℕ
  /-- Successive rows of 32 bins, each bin listing its column indices. -/
  rows : List (List (List (Fin m)))

/-- The first 16 bits of each word store the starting column, followed
by the 32 counts. The suffix length n is checked with the rows. -/
def binPlan (m : ℕ) [NeZero m] (n : ℕ) (words : List ℕ) : BinPlan m :=
  ⟨n, words.map fun v ↦ unpackBins m 32 (v % 65536) (v >>> 16)⟩

/-- Check the proposed layout against the frequency of each certified column. -/
def BinPlan.check (b : BinPlan m) (data : Fin m → ℕ) : Bool :=
  scanBins (fun i ↦ (startColumn (data i)).freq) b.padding 0 0 b.rows

/-- Verify a consecutive group of row words starting at column j and bin k.
Its final counters must be u and v, allowing independent kernel reductions. -/
def scanPiece [NeZero m] (data : Fin m → ℕ) (j k u v : ℕ) (xs : List ℕ) : Bool :=
  scanCells (fun i ↦ (startColumn (data i)).freq) (fun a b ↦ a == u && b == v) j k
    (binPlan m 0 xs).rows

/-- A checked piece passes its final counters unchanged to any continuation.
Induct on its rows without unfolding the check of the suffix. -/
private theorem scan_cells_append {j k u v : ℕ} {xs ys : List (List (List (Fin m)))}
    {done : ℕ → ℕ → Bool} (h : scanCells f (fun a b ↦ a == u && b == v) j k xs = true)
    (ht : scanCells f done u v ys = true) : scanCells f done j k (xs ++ ys) = true := by
  induction xs generalizing j k with
  | nil =>
    simp only [scanCells, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1, h.2, List.nil_append]
    exact ht
  | cons x xs ih =>
    rw [scanCells, Bool.and_eq_true] at h
    rw [List.cons_append, scanCells, Bool.and_eq_true]
    exact ⟨h.1, ih h.2⟩

/-- Join two checked pieces whose column and bin counters agree at the boundary. -/
theorem scan_piece_append [NeZero m] {data : Fin m → ℕ} {j k u v a b : ℕ} {xs ys : List ℕ}
    (h : scanPiece data j k u v xs = true) (ht : scanPiece data u v a b ys = true) :
    scanPiece data j k a b (xs ++ ys) = true := by
  simp only [scanPiece, binPlan, List.map_append] at h ht ⊢
  exact scan_cells_append h ht

/-- A complete piece and the correct empty suffix give the original plan check. -/
theorem check_of_piece [NeZero m] {data : Fin m → ℕ} {n v : ℕ} {xs : List ℕ}
    (h : scanPiece data 0 0 m v xs = true) (hn : v + n = 4096) :
    (binPlan m n xs).check data = true := by
  have ht :
    scanCells (fun i ↦ (startColumn (data i)).freq) (fun a b ↦ a == m && b + n == 4096) m v [] =
      true := by
    simp only [scanCells, Bool.and_eq_true, beq_iff_eq, hn, and_self]
  have he := scan_cells_append h ht
  rw [List.append_nil] at he
  exact he

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
