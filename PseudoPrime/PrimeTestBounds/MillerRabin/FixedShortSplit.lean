/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortSubCell

/-! # Signed rounding error for the direct prefix -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- If the normalized kernel has magnitude at most one and r ≥ 1,
either endpoint trace has magnitude at most r, including uncovered bases. -/
theorem direct_trace_abs {r : ℝ} (hr : 1 ≤ r) (X : ℝ) (p : ℕ) {v : ℝ} (hv : |v| ≤ 1) :
    |directTrace r X p v| ≤ r := by
  have h₀ := zero_le_one.trans hr
  have h : |r * v| ≤ r := by
    rw [abs_mul, abs_of_nonneg h₀]
    exact mul_le_of_le_one_right h₀ hv
  unfold directTrace
  split
  · exact h
  · have hn : |-v| ≤ r := (abs_neg v).le.trans (hv.trans hr)
    exact
      abs_le.mpr ⟨le_min (abs_le.mp h).1 (abs_le.mp hn).1, (min_le_left _ _).trans (abs_le.mp h).2⟩

/-- The trace contribution of two approximate weights loses at most
r times their combined absolute error. The exact endpoint combination
minorizes the trace even for an interval containing a zero crossing. -/
theorem direct_trace_round {r X w u x y v z E : ℝ} {p : ℕ} (hr : 1 ≤ r) (hw : 0 ≤ w)
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (hv : |v| ≤ 1) (hz : |z| ≤ 1)
    (he : |x - w * (1 - u)| + |y - w * u| ≤ E) :
    x * directTrace r X p v + y * directTrace r X p z - r * E ≤
      w * directTrace r X p ((1 - u) * v + u * z) := by
  have h := mul_le_mul_of_nonneg_left (direct_trace_add r X p ((1 - u) * v) (u * z)) hw
  rw [direct_trace_scale r X p (sub_nonneg.mpr hu.2), direct_trace_scale r X p hu.1] at h
  have hb (a b : ℝ) (hb : |b| ≤ r) : a * b ≤ r * |a| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, mul_comm r]
    exact mul_le_mul_of_nonneg_left hb (abs_nonneg a)
  have hx := hb (x - w * (1 - u)) _ (direct_trace_abs hr X p hv)
  have hy := hb (y - w * u) _ (direct_trace_abs hr X p hz)
  linarith only [h, hx, hy, mul_le_mul_of_nonneg_left he (zero_le_one.trans hr)]

/-- One direct prime-power record. The index i locates the mesh interval,
x and y are the scaled weights assigned to its left and right endpoints,
and err bounds their combined error in units of the common scale. -/
structure DirectSplit where
  i : ℕ
  x : ℕ
  y : ℕ
  err : ℕ

namespace DirectSplit

/-- A valid split at p^e encloses the true log position in its cell and
bounds the total rounding error after scaling by S. The last cell stops
at log height 12.1 so every checked grid has both endpoint values. -/
def Valid (b : DirectSplit) (S p e : ℕ) : Prop :=
  let u := 3200 * (e * Real.log p) - b.i
  let w := S * directWeight p e
  b.i < 38720 ∧ u ∈ Set.Icc (0 : ℝ) 1 ∧ |(b.x : ℝ) - w * (1 - u)| + |(b.y : ℝ) - w * u| ≤ b.err

/-- The lower contribution multiplies the scaled weights by the two
endpoint traces and subtracts the row-independent error allowance. -/
noncomputable def contribution (b : DirectSplit) (a : ShortRow) (r X : ℝ) (p : ℕ) : ℝ :=
  b.x * directTrace r X p (a.subNode (b.i / 32) (b.i % 32)) +
      b.y * directTrace r X p (a.subNode (b.i / 32) (b.i % 32 + 1)) -
    r * b.err

/-- The same certificate bounds either comparison on every checked grid
of length at least 1210. Substitute exact interpolation in the trace estimate. -/
theorem Valid.le {b : DirectSplit} {S p e : ℕ} (h : b.Valid S p e) {a : ShortRow} (ha : a.Valid)
    (hn : 1210 ≤ a.s * a.n) {r : ℝ} (hr : 1 ≤ r) (X : ℝ) :
    b.contribution a r X p ≤
      S * (directWeight p e * directTrace r X p (a.test (e * Real.log p))) := by
  obtain ⟨hi, hu, he⟩ := h
  have hk :=
    ((Nat.div_lt_iff_lt_mul (by decide : 0 < 32)).mpr (show b.i < 1210 * 32 from hi)).trans_le hn
  have ht := Nat.mod_lt b.i (by decide : 0 < 32)
  rw [ShortRow.test_sub_cell hk (sub_nonneg.mp hu.1) (sub_le_iff_le_add'.mp hu.2), ← mul_assoc]
  exact
    direct_trace_round hr (mul_nonneg (Nat.cast_nonneg _) (direct_weight_nonneg p e)) hu
      (ha.sub_node_abs _ ht.le) (ha.sub_node_abs _ ht) he

end DirectSplit

/-- Sum the local bounds over the complete base-exponent domain. Only the
integer split records are shared, so each row can use its own cutoff X. -/
theorem direct_split_le {S : ℕ} {b : ℕ → ℕ → DirectSplit}
    (hb : ∀ p e, DirectPair p e → (b p e).Valid S p e) {a : ShortRow} (ha : a.Valid)
    (hn : 1210 ≤ a.s * a.n) {r : ℝ} (hr : 1 ≤ r) (X : ℝ) :
    directPairs (fun p e ↦ (b p e).contribution a r X p) ≤ S * directMass r X a.test := by
  rw [directMass, ← direct_pairs_mul]
  exact direct_pairs_mono fun p e hp ↦ (hb p e hp).le ha hn hr X

/-- An integer-scale comparison for the split records supplies the exact
prefix lower bound in both uniform interval theorems. -/
theorem ShortRow.Valid.prefix_of_split {S : ℕ} (hs : 0 < S) {b : ℕ → ℕ → DirectSplit}
    (hb : ∀ p e, DirectPair p e → (b p e).Valid S p e) {a : ShortRow} (ha : a.Valid)
    (hn : 1210 ≤ a.s * a.n) {P X : ℝ}
    (hp : S * P ≤ directPairs (fun p e ↦ (b p e).contribution a 3 X p)) :
    P ≤ signedPairMass a.test X 179872 := by
  rw [signed_prefix_eq]
  exact
    le_of_mul_le_mul_left (hp.trans (direct_split_le hb ha hn (by norm_num only : (1 : ℝ) ≤ 3) X))
      (Nat.cast_pos.mpr hs)

end PseudoPrime.PrimeTestBounds.MillerRabin
