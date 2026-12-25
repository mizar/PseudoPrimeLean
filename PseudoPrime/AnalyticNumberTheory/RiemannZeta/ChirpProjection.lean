/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChirpWord
import all PseudoPrime.Analysis.SignedMesh

/-! # Testing two projections of 32 complex outputs at a time -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Add a symmetric offset 2^174 and check all 32 signed digits at once.
This bounds a projection of the complex polynomial at a shared argument. -/
def chirpStrip (x : ℤ) : Bool :=
  Analysis.signedFits 32 (2 ^ 175) (x + 2 ^ 174 * Analysis.meshOnes 32)

/-- Every digit in a successful strip has absolute value at most 2^174
if the unshifted coefficients were initially bounded by 2^198. -/
theorem chirp_strip_bound {x : ℤ} {f : ℕ → ℤ} (he : x = Analysis.signedMesh 32 f)
    (hb : ∀ i < 32, |f i| ≤ 2 ^ 198) (hs : chirpStrip x = true) {j : ℕ} (hj : j < 32) :
    |f j| ≤ 2 ^ 174 := by
  have hu :
    x + 2 ^ 174 * Analysis.meshOnes 32 = Analysis.signedMesh 32 (fun i ↦ f i + 2 ^ 174) := by
    rw [he, ← Analysis.signed_mesh_const]
    simp only [Analysis.signedMesh, add_mul, Finset.sum_add_distrib]
  have hd (i : ℕ) (hi : i < 32) :
    ((↑(2 ^ 175 : ℕ) : ℤ) - Analysis.meshRadix 1 ≤ f i + 2 ^ 174) ∧
      f i + 2 ^ 174 < Analysis.meshRadix 1 := by
    rw [show Analysis.meshRadix 1 = 2 ^ 200 by decide, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
    exact ⟨by linarith only [(abs_le.mp (hb i hi)).1], by linarith only [(abs_le.mp (hb i hi)).2]⟩
  unfold chirpStrip at hs
  have hh := Analysis.signed_fits_bounds (by decide : 0 < 2 ^ 175) (by decide) hs hu hd hj
  rw [Nat.cast_pow, Nat.cast_ofNat] at hh
  exact abs_le.mpr ⟨by linarith only [hh.1], by linarith only [hh.2]⟩

/-- A row uses the same integer weights for 32 adjacent indices.
Read each slice once for both components, in descending degree order. -/
def chirpProject (ps : List ChirpLayer) (ws : List ℤ) (start : ℕ) : ℤ × ℤ :=
  (ps.zip ws).foldr
    (fun pair acc ↦
      let p := pair.1
      let w := pair.2
      (w * (p.ac.slice start 32 - p.bd.slice start 32) + acc.1,
        w * (p.ad.slice start 32 + p.bc.slice start 32) + acc.2))
    (0, 0)

/-- The two diagonal strips bound the sum of absolute values of both
components. No output rotation is required for a passing row. -/
def chirpStrips (ps : List ChirpLayer) (ws : List ℤ) (start : ℕ) : Bool :=
  let out := chirpProject ps ws start
  chirpStrip (out.1 + out.2) && chirpStrip (out.1 - out.2)

/-- Signed real and imaginary projections at an individual index.
This is the reference calculation for the packed row above. -/
def chirpPoint (ps : List ChirpLayer) (ws : List ℤ) (k : ℕ) : ℤ × ℤ :=
  (ps.zip ws).foldr
    (fun pair acc ↦
      let p := pair.1
      let w := pair.2
      (w * (p.ac.read k - p.bd.read k) + acc.1, w * (p.ad.read k + p.bc.read k) + acc.2))
    (0, 0)

/-- Projection commutes with reading a digit in a 32-point slice because
the signed encoding is linear. The carry bounds are only needed later. -/
theorem chirp_project_eq (ps : List ChirpLayer) (ws : List ℤ) (s : ℕ) :
    chirpProject ps ws s =
      (Analysis.signedMesh 32 (fun i ↦ (chirpPoint ps ws (s + i)).1),
        Analysis.signedMesh 32 (fun i ↦ (chirpPoint ps ws (s + i)).2)) := by
  induction ps generalizing ws with
  | nil =>
    simp only [chirpProject, chirpPoint, List.zip_nil_left, List.foldr_nil, Analysis.signedMesh,
      zero_mul, Finset.sum_const_zero]
  | cons p ps ih =>
    cases ws with
    | nil =>
      simp only [chirpProject, chirpPoint, List.zip_nil_right, List.foldr_nil, Analysis.signedMesh,
        zero_mul, Finset.sum_const_zero]
    | cons w ws =>
      specialize ih ws
      unfold chirpProject chirpPoint at ih ⊢
      simp only [List.zip_cons_cons, List.foldr_cons, ih]
      simp only [ChirpWord.slice_eq, Analysis.signedMesh, add_mul, sub_mul, mul_assoc,
        Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum, mul_sub, mul_add]

/-- Check a single digit of x after adding 2^198 in every field. Require the
shifted word to fit before comparing digit i with the two inclusive strip bounds. -/
def chirpStripSlot (x : ℤ) (i : ℕ) : Bool :=
  let u := x + 2 ^ 198 * Analysis.meshOnes 32
  let v := Analysis.meshDigit u.toNat i
  decide (0 ≤ u ∧ u.toNat < Analysis.meshRadix 32) &&
    (Nat.ble (2 ^ 198 - 2 ^ 174) v && Nat.ble v (2 ^ 198 + 2 ^ 174))

/-- For the packed projection a, test the sum and difference only at index i.
A passing digit does not require any neighbor to pass the strip test. -/
def chirpDiagonalSlot (a : ℤ × ℤ) (i : ℕ) : Bool :=
  chirpStripSlot (a.1 + a.2) i && chirpStripSlot (a.1 - a.2) i

/-- A nonnegative n-digit expansion with digits below the radix can be read
one digit at a time. Compare it with the expansion of the checked natural word. -/
private theorem signed_digit {n : ℕ} {f : ℕ → ℤ} {x : ℤ} (he : x = Analysis.signedMesh n f)
    (hx : 0 ≤ x) (hu : x.toNat < Analysis.meshRadix n)
    (hb : ∀ i < n, 0 ≤ f i ∧ f i < Analysis.meshRadix 1) {i : ℕ} (hi : i < n) :
    f i = (Analysis.meshDigit x.toNat i : ℤ) := by
  have he' :
    Analysis.signedMesh n f = Analysis.signedMesh n (fun i ↦ Analysis.meshDigit x.toNat i) := by
    rw [Analysis.signed_mesh_digits, Nat.mod_eq_of_lt hu, Int.toNat_of_nonneg hx, he]
  refine Analysis.signed_unique he' ?_ i hi
  intro j hj
  have hd : (Analysis.meshDigit x.toNat j : ℤ) < Analysis.meshRadix 1 :=
    Nat.cast_lt.mpr (Nat.mod_lt _ (Analysis.mesh_radix_pos 1))
  have hn : (0 : ℤ) ≤ Analysis.meshDigit x.toNat j := Nat.cast_nonneg _
  exact abs_lt.mpr ⟨by linarith only [(hb j hj).1, hd], by linarith only [(hb j hj).2, hn]⟩

/-- Given the signed capacity bound and both size checks, adding 2^198 to
each digit makes field i a faithful copy of the shifted signed coefficient. -/
private theorem slot_eq {x : ℤ} {f : ℕ → ℤ} (he : x = Analysis.signedMesh 32 f)
    (hb : ∀ i < 32, |f i| ≤ 2 ^ 198) (hx : 0 ≤ x + 2 ^ 198 * Analysis.meshOnes 32)
    (hu : (x + 2 ^ 198 * (Analysis.meshOnes 32 : ℤ)).toNat < Analysis.meshRadix 32) {i : ℕ}
    (hi : i < 32) :
    f i + 2 ^ 198 =
      (Analysis.meshDigit (x + 2 ^ 198 * (Analysis.meshOnes 32 : ℤ)).toNat i : ℤ) := by
  have ha :
    x + 2 ^ 198 * Analysis.meshOnes 32 = Analysis.signedMesh 32 (fun k ↦ f k + 2 ^ 198) := by
    rw [he, ← Analysis.signed_mesh_const]
    simp only [Analysis.signedMesh, add_mul, Finset.sum_add_distrib]
  refine signed_digit ha hx hu ?_ hi
  intro j hj
  rw [show Analysis.meshRadix 1 = 2 ^ 200 by decide, Nat.cast_pow, Nat.cast_ofNat]
  exact ⟨by linarith only [(abs_le.mp (hb j hj)).1], by linarith only [(abs_le.mp (hb j hj)).2]⟩

/-- At an index below 32, a successful digit check implies the original
absolute strip bound even if some other index fails it. Subtract the common offset. -/
private theorem slot_bound {x : ℤ} {f : ℕ → ℤ} (he : x = Analysis.signedMesh 32 f)
    (hb : ∀ i < 32, |f i| ≤ 2 ^ 198) {i : ℕ} (hi : i < 32) (hs : chirpStripSlot x i = true) :
    |f i| ≤ 2 ^ 174 := by
  simp only [chirpStripSlot, Bool.and_eq_true, decide_eq_true_eq, Nat.ble_eq] at hs
  obtain ⟨⟨hx, hu⟩, hl, hh⟩ := hs
  have h := slot_eq he hb hx hu hi
  have ha := Nat.cast_le (α := ℤ) |>.mpr hl
  have hd := Nat.cast_le (α := ℤ) |>.mpr hh
  rw [Nat.cast_sub (by decide : (2 : ℕ) ^ 174 ≤ 2 ^ 198), Nat.cast_pow, Nat.cast_pow,
    Nat.cast_ofNat] at ha
  rw [Nat.cast_add, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat] at hd
  exact abs_le.mpr ⟨by linarith only [ha, h], by linarith only [hd, h]⟩

/-- Either the entire strip or the single digit check bounds the signed
coefficient at i. Both cases use the same capacity and the same inclusive limit. -/
private theorem strip_or_slot {x : ℤ} {f : ℕ → ℤ} (he : x = Analysis.signedMesh 32 f)
    (hb : ∀ i < 32, |f i| ≤ 2 ^ 198) {i : ℕ} (hs : chirpStrip x = true ∨ chirpStripSlot x i = true)
    (hi : i < 32) : |f i| ≤ 2 ^ 174 := by
  exact hs.elim (fun h ↦ chirp_strip_bound he hb h hi) (slot_bound he hb hi)

/-- If both diagonal strips pass for the full row or at position j alone,
the projected complex 1-norm at j is at most 2^174. Use the same capacity for both tests. -/
theorem chirp_local_bound {ps : List ChirpLayer} {ws : List ℤ} {s : ℕ}
    (hb : ∀ i < 32, |(chirpPoint ps ws (s + i)).1| + |(chirpPoint ps ws (s + i)).2| ≤ 2 ^ 198)
    {j : ℕ} (hs : chirpStrips ps ws s = true ∨ chirpDiagonalSlot (chirpProject ps ws s) j = true)
    (hj : j < 32) : |(chirpPoint ps ws (s + j)).1| + |(chirpPoint ps ws (s + j)).2| ≤ 2 ^ 174 := by
  let x := fun i ↦ (chirpPoint ps ws (s + i)).1
  let y := fun i ↦ (chirpPoint ps ws (s + i)).2
  have hp :
    (chirpProject ps ws s).1 + (chirpProject ps ws s).2 =
      Analysis.signedMesh 32 (fun i ↦ x i + y i) := by
    simp only [chirp_project_eq, x, y, Analysis.signedMesh, add_mul, Finset.sum_add_distrib]
  have hm :
    (chirpProject ps ws s).1 - (chirpProject ps ws s).2 =
      Analysis.signedMesh 32 (fun i ↦ x i - y i) := by
    simp only [chirp_project_eq, x, y, Analysis.signedMesh, sub_mul, Finset.sum_sub_distrib]
  simp only [chirpStrips, chirpDiagonalSlot, Bool.and_eq_true] at hs
  have h1 := hs.imp And.left And.left
  have h2 := hs.imp And.right And.right
  have ha :=
    abs_le.mp (strip_or_slot hp (fun i hi ↦ (abs_add_le (x i) (y i)).trans (hb i hi)) h1 hj)
  have hd := abs_le.mp (strip_or_slot hm (fun i hi ↦ (abs_sub _ _).trans (hb i hi)) h2 hj)
  change |x j| + |y j| ≤ _
  rw [abs_eq_max_neg, abs_eq_max_neg, max_add, add_max, add_max]
  exact
    max_le (max_le ha.2 (by linarith only [hd.2]))
      (max_le (by linarith only [hd.1]) (by linarith only [ha.1]))

/-- A successful pair of strips bounds the complex 1-norm at each sample.
Both projected coefficients must satisfy the signed capacity assumption. -/
theorem chirp_strips_bound {ps : List ChirpLayer} {ws : List ℤ} {s : ℕ}
    (hb : ∀ i < 32, |(chirpPoint ps ws (s + i)).1| + |(chirpPoint ps ws (s + i)).2| ≤ 2 ^ 198)
    (hs : chirpStrips ps ws s = true) {j : ℕ} (hj : j < 32) :
    |(chirpPoint ps ws (s + j)).1| + |(chirpPoint ps ws (s + j)).2| ≤ 2 ^ 174 := by
  exact chirp_local_bound hb (.inl hs) hj

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
