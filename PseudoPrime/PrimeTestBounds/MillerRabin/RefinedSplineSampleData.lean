/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineSamples
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineSamples
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Convert

/-! # Bounds and prefix sums for the integer spline heights -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Six times the four Bernstein coefficients of the Lagrange cubic with
values a, b, c, d at 0, 1, 2, 3 must lie between six times the endpoints.
Keeping the factor six avoids rational arithmetic at every knot. -/
private def cubicBracket (lo hi a b c d : ℤ) : Prop :=
  let u := 18 * b - 9 * c - 5 * a + 2 * d
  let v := 18 * c - 9 * b + 2 * a - 5 * d
  (lo ≤ a ∧ a ≤ hi) ∧ (6 * lo ≤ u ∧ u ≤ 6 * hi) ∧ (6 * lo ≤ v ∧ v ≤ 6 * hi) ∧ (lo ≤ d ∧ d ≤ hi)

/-- Bound a weighted sum of four controls by replacing the controls with
their lower or upper endpoint. All four weights are nonnegative. -/
private theorem bracket_sum {lo hi a b c d w x y z : ℤ} (ha : lo ≤ a ∧ a ≤ hi)
    (hb : lo ≤ b ∧ b ≤ hi) (hc : lo ≤ c ∧ c ≤ hi) (hd : lo ≤ d ∧ d ≤ hi) (hw : 0 ≤ w) (hx : 0 ≤ x)
    (hy : 0 ≤ y) (hz : 0 ≤ z) :
    lo * (w + x + y + z) ≤ a * w + b * x + c * y + d * z ∧
      a * w + b * x + c * y + d * z ≤ hi * (w + x + y + z) := by
  simp only [mul_add]
  exact
    ⟨add_le_add
        (add_le_add
          (add_le_add (mul_le_mul_of_nonneg_right ha.1 hw) (mul_le_mul_of_nonneg_right hb.1 hx))
          (mul_le_mul_of_nonneg_right hc.1 hy))
        (mul_le_mul_of_nonneg_right hd.1 hz),
      add_le_add
        (add_le_add
          (add_le_add (mul_le_mul_of_nonneg_right ha.2 hw) (mul_le_mul_of_nonneg_right hb.2 hx))
          (mul_le_mul_of_nonneg_right hc.2 hy))
        (mul_le_mul_of_nonneg_right hd.2 hz)⟩

/-- The four Bernstein weights are nonnegative for 0 ≤ t ≤ 3q.
Their weighted sum is 27 times the Lagrange numerator. Expanding that
identity bounds the numerator before either sample grid rounds it. -/
private theorem cubic_bracket_bound {lo hi a b c d q t : ℤ} (h : cubicBracket lo hi a b c d)
    (ht : 0 ≤ t) (hu : t ≤ 3 * q) :
    let p :=
      -a * (t - q) * (t - 2 * q) * (t - 3 * q) + 3 * b * t * (t - 2 * q) * (t - 3 * q) -
          3 * c * t * (t - q) * (t - 3 * q) +
        d * t * (t - q) * (t - 2 * q)
    lo * (6 * q ^ 3) ≤ p ∧ p ≤ hi * (6 * q ^ 3) := by
  obtain ⟨ha, hb, hc, hd⟩ := h
  have scale {x : ℤ} (hx : lo ≤ x ∧ x ≤ hi) : 6 * lo ≤ 6 * x ∧ 6 * x ≤ 6 * hi :=
    ⟨by linarith only [hx.1], by linarith only [hx.2]⟩
  have hr := sub_nonneg.mpr hu
  have h3 : (0 : ℤ) ≤ 3 := by decide
  have hw :=
    bracket_sum (scale ha) hb hc (scale hd) (pow_nonneg hr 3)
      (mul_nonneg (mul_nonneg h3 ht) (sq_nonneg (3 * q - t)))
      (mul_nonneg (mul_nonneg h3 (sq_nonneg t)) hr) (pow_nonneg ht 3)
  dsimp only
  constructor
  · apply (mul_le_mul_iff_right₀ (show 0 < (27 : ℤ) by decide)).mp
    convert hw.1 using 1 <;> ring
  · apply (mul_le_mul_iff_right₀ (show 0 < (27 : ℤ) by decide)).mp
    convert hw.2 using 1 <;> ring

/-- When a scaled numerator lies between the two bounds with strict upper
inequality, either rounding choice stays in the closed interval. The third
choice in a tie adds the parity of the quotient. -/
private theorem sample_round_between {n d lo hi : ℤ} (hd : 0 < d) (hlo : lo * d ≤ n)
    (hhi : n < hi * d) (l u : Prop) [Decidable l] [Decidable u] :
    let a := n / d
    let z := if l then a else if u then a + 1 else a + a % 2
    lo ≤ z ∧ z ≤ hi := by
  have hl := (Int.le_ediv_iff_mul_le hd).mpr hlo
  have hu := (Int.ediv_lt_iff_lt_mul hd).mpr hhi
  have hl' := hl.trans (le_add_of_nonneg_right (zero_le_one : (0 : ℤ) ≤ 1))
  have hu' := Int.add_one_le_iff.mpr hu
  dsimp only
  split_ifs
  · exact ⟨hl, hu.le⟩
  · exact ⟨hl', hu'⟩
  · rcases Int.emod_two_eq_zero_or_one (n / d) with h | h
    · rw [h, add_zero]
      exact ⟨hl, hu.le⟩
    · rw [h]
      exact ⟨hl', hu'⟩

/-- Multiply a bounded integer numerator by a nonnegative scale.
Check the two endpoints as constants, leaving the full cubic symbolic. -/
private theorem scale_cubic_bounds {x s lo hi d : ℤ} (h : lo * d ≤ x ∧ x ≤ hi * d) (hs : 0 ≤ s)
    (hl : -20000000000000 * d ≤ s * (lo * d)) (hu : s * (hi * d) < 1020000000000000 * d) :
    -20000000000000 * d ≤ s * x ∧ s * x < 1020000000000000 * d := by
  exact
    ⟨hl.trans (mul_le_mul_of_nonneg_left h.1 hs), (mul_le_mul_of_nonneg_left h.2 hs).trans_lt hu⟩

/-- Round the piece endpoint up to the next multiple of 1/25 in the
exponent. Subtraction in the naturals also handles negative exponents. -/
private def refinedWeightIndex (k : ℕ) : ℕ :=
  (5 * k - 1253) / 32

/-- A bound in the original knot units for each control of piece k.
The denominator is 200^8 / (2 * 10^12), so a single integer division
rounds the exponential allowance down. -/
private def refinedWeightLimit (k : ℕ) : ℕ :=
  (200 - refinedWeightIndex k) ^ 8 / 1280000

/-- Check the intersection of the convolution and weighted intervals.
Reserve one upper knot unit to cover either direction of rounding. -/
private def refinedControlCheck (k : ℕ) : Prop :=
  let r : ℤ := refinedWeightLimit k
  cubicBracket (max (-15000000000) (-r)) (min 1010000000000 (r - 1)) (refinedKnots[k]?.getD 0)
    (refinedKnots[k + 1]?.getD 0) (refinedKnots[k + 2]?.getD 0) (refinedKnots[k + 3]?.getD 0)

private instance (k : ℕ) : Decidable (refinedControlCheck k) := by
  unfold refinedControlCheck cubicBracket
  infer_instance

/-- If the first `a` indices and the next `b` indices satisfy `P`, then every index
below `a + b` does. Subtract the offset only in the second block. Use the same
join for all blocks, including the shorter final block. -/
private theorem extendControlCaps {P : ℕ → Prop} {a b : ℕ} (block : ∀ i : Fin b, P (a + i.val))
    (prefixCaps : ∀ k, k < a → P k) (k : ℕ) (hk : k < a + b) : P k := by
  rcases Nat.lt_or_ge k a with h | h
  · exact prefixCaps k h
  · have hi : k - a < b := Nat.sub_lt_left_of_lt_add h hk
    exact Nat.add_sub_of_le h ▸ block ⟨k - a, hi⟩

/-- Verify the 64 pieces starting at knot 0 by integer comparisons. -/
private theorem refinedBlock0 : ∀ i : Fin 64, refinedControlCheck (0 + i.val) := by decide +kernel

/-- Verify the 64 pieces starting at knot 64 by integer comparisons. -/
private theorem refinedBlock64 : ∀ i : Fin 64, refinedControlCheck (64 + i.val) := by decide +kernel

/-- Verify the 64 pieces starting at knot 128 by integer comparisons. -/
private theorem refinedBlock128 : ∀ i : Fin 64, refinedControlCheck (128 + i.val) := by
  decide +kernel

/-- Verify the 64 pieces starting at knot 192 by integer comparisons. -/
private theorem refinedBlock192 : ∀ i : Fin 64, refinedControlCheck (192 + i.val) := by
  decide +kernel

/-- Verify the 64 pieces starting at knot 256 by integer comparisons. -/
private theorem refinedBlock256 : ∀ i : Fin 64, refinedControlCheck (256 + i.val) := by
  decide +kernel

/-- Verify the 64 pieces starting at knot 320 by integer comparisons. -/
private theorem refinedBlock320 : ∀ i : Fin 64, refinedControlCheck (320 + i.val) := by
  decide +kernel

/-- Verify the 64 pieces starting at knot 384 by integer comparisons. -/
private theorem refinedBlock384 : ∀ i : Fin 64, refinedControlCheck (384 + i.val) := by
  decide +kernel

/-- Verify the 64 pieces starting at knot 448 by integer comparisons. -/
private theorem refinedBlock448 : ∀ i : Fin 64, refinedControlCheck (448 + i.val) := by
  decide +kernel

/-- Verify the 6 pieces starting at knot 512 by integer comparisons. -/
private theorem refinedBlock512 : ∀ i : Fin 6, refinedControlCheck (512 + i.val) := by
  decide +kernel

/-- Combine the consecutive checks, including the last 6 pieces. -/
private theorem refined_all_controls (k : ℕ) (hk : k < 518) : refinedControlCheck k := by
  revert k
  refine extendControlCaps refinedBlock512 ?_
  refine extendControlCaps refinedBlock448 ?_
  refine extendControlCaps refinedBlock384 ?_
  refine extendControlCaps refinedBlock320 ?_
  refine extendControlCaps refinedBlock256 ?_
  refine extendControlCaps refinedBlock192 ?_
  refine extendControlCaps refinedBlock128 ?_
  refine extendControlCaps refinedBlock64 ?_
  intro k hk
  simpa only [Nat.zero_add] using refinedBlock0 ⟨k, hk⟩

/-- The selected piece has local coordinate between zero and three mesh
steps. Use the quotient bounds inside the grid and clamp the final piece. -/
private theorem refined_piece_position {i : ℕ} (hi : 0 < i) (hmax : i ≤ 66560) :
    let k := min ((i + 127) / 128 - 2) (refinedKnots.size - 4)
    let t : ℤ := 2 * (i : ℤ) - 1 - 256 * (k : ℤ)
    0 ≤ t ∧ t ≤ 3 * 256 := by
  rw [show refinedKnots.size = 521 by decide +kernel]
  let q := (i + 127) / 128
  let j := min (q - 2) 517
  have hl : 256 * j + 1 ≤ 2 * i := by
    rcases Nat.le_total 2 q with h | h
    · have hq : q * 128 ≤ i + 127 := Nat.div_mul_le_self _ _
      have hj : j + 2 ≤ q :=
        (Nat.add_le_add_right (min_le_left _ _) 2).trans_eq (Nat.sub_add_cancel h)
      linarith only [hq, hj]
    · have hj : j = 0 :=
        Nat.eq_zero_of_le_zero ((min_le_left _ _).trans (Nat.sub_eq_zero_of_le h).le)
      rw [hj]
      linarith only [hi]
  have hr : 2 * i ≤ 256 * j + 769 := by
    rcases le_total (q - 2) 517 with h | h
    · have hj : j = q - 2 := min_eq_left h
      have hq : q ≤ j + 2 := Nat.sub_le_iff_le_add.mp hj.ge
      have hd : (i + 127) % 128 + 128 * q = i + 127 := Nat.mod_add_div _ _
      linarith only [hq, hd, Nat.mod_lt (i + 127) (by decide : 0 < 128)]
    · rw [show j = 517 from min_eq_right h]
      linarith only [hmax]
  have hL : (256 : ℤ) * j + 1 ≤ 2 * i := by exact_mod_cast hl
  have hR : (2 : ℤ) * i ≤ 256 * (j : ℤ) + 769 := by exact_mod_cast hr
  change 0 ≤ 2 * (i : ℤ) - 1 - 256 * (j : ℤ) ∧ 2 * (i : ℤ) - 1 - 256 * (j : ℤ) ≤ 3 * 256
  exact ⟨by linarith only [hL], by linarith only [hR]⟩

/-- Divide the integral position by 256 to recover the local coordinate
used in the weighted sample and middle overlap estimates. Every nonzero
sample index in the cubic range has coordinate between zero and three. -/
private theorem refined_sample_piece_coordinate {i : ℕ} (hi : 0 < i) (hmax : i ≤ 66560) :
    (2 * (i : ℚ) - 1) / 256 - refinedCubicPieceIndex i ∈ Set.Icc (0 : ℚ) 3 := by
  have h := refined_piece_position hi hmax
  have hl : (0 : ℚ) ≤ 2 * i - 1 - 256 * refinedCubicPieceIndex i := by exact_mod_cast h.1
  have hu : 2 * (i : ℚ) - 1 - 256 * refinedCubicPieceIndex i ≤ 3 * 256 := by exact_mod_cast h.2
  exact ⟨by linarith only [hl], by linarith only [hu]⟩

/-- Scale the joint control bounds by 1000. Rounding the interpolated
integer quotient adds at most one unit to the upper bound. -/
private theorem refined_cubic_limits {i : ℕ} (hi : 0 < i) (hm : i ≤ 66560) :
    let r : ℤ := refinedWeightLimit (refinedCubicPieceIndex i)
    1000 * max (-15000000000) (-r) ≤ refinedCubicSample i ∧
      refinedCubicSample i ≤ 1000 * min 1010000000000 (r - 1) + 1 := by
  let k := refinedCubicPieceIndex i
  have hk : k < 518 := by
    unfold k refinedCubicPieceIndex
    rw [show refinedKnots.size = 521 by decide +kernel]
    exact (min_le_right _ _).trans_lt (by decide)
  have hc := refined_all_controls k hk
  unfold refinedControlCheck at hc
  obtain ⟨hl, hu⟩ := refined_piece_position hi hm
  have hp := cubic_bracket_bound hc hl hu
  have hs : (0 : ℤ) ≤ 1000 := by decide
  have hd : (0 : ℤ) < ↑(6 * 256 ^ 3 : ℕ) := by decide
  unfold refinedCubicSample refinedRoundQuotient
  apply sample_round_between hd
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hp.1 hs
  · rw [add_mul, one_mul, mul_assoc]
    exact (mul_le_mul_of_nonneg_left hp.2 hs).trans_lt (lt_add_of_pos_right _ hd)

/-- Project the joint bounds to the asymmetric interval used to encode
the signed convolution coefficients. -/
private theorem refined_cubic_between {i : ℕ} (hi : 0 < i) (hm : i ≤ 66560) :
    -20000000000000 ≤ refinedCubicSample i ∧ refinedCubicSample i ≤ 1020000000000000 := by
  let r : ℤ := refinedWeightLimit (refinedCubicPieceIndex i)
  have h := refined_cubic_limits hi hm
  constructor
  · linarith only [h.1, le_max_left (-15000000000 : ℤ) (-r)]
  · linarith only [h.2, min_le_left (1010000000000 : ℤ) (r - 1)]

/-- Rounding the decay factor 40959/40961 preserves the interval.
The two integer inequalities suffice regardless of the rounding direction. -/
private theorem refined_decay_between {a : ℤ} (h : -20000000000000 ≤ a ∧ a ≤ 1020000000000000) :
    -20000000000000 ≤ refinedDecaySample a ∧ refinedDecaySample a ≤ 1020000000000000 := by
  unfold refinedDecaySample refinedRoundQuotient
  apply sample_round_between (by decide : (0 : ℤ) < ↑(40961 : ℕ))
  all_goals
    norm_num only
    linarith only [h.1, h.2]

/-- Every refined sample lies in this signed interval. Cubic interpolation
covers the first 66,560 samples, and induction propagates the bridge bound.
The lower endpoint sets the offset used for the convolution. -/
private theorem refined_sample_between (i : ℕ) :
    -20000000000000 ≤ refinedSplineSample i ∧ refinedSplineSample i ≤ 1020000000000000 := by
  have h (n : ℕ) :
    -20000000000000 ≤ (refinedDecaySample^[n]) refinedBridgeSample ∧
      (refinedDecaySample^[n]) refinedBridgeSample ≤ 1020000000000000 := by
    induction n with
    | zero => decide +kernel
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact refined_decay_between ih
  unfold refinedSplineSample
  split_ifs with hz hc
  · decide
  · exact refined_cubic_between (Nat.pos_of_ne_zero fun he ↦ hz (Or.inl he)) hc
  · exact h _

/-- Every stored height has absolute value at most twice the sample scale.
The two signed bounds imply this coarser estimate for existing consumers. -/
theorem refined_spline_sample_coarse (i : ℕ) : |refinedSplineSample i| ≤ 2000000000000000 := by
  have h := refined_sample_between i
  exact abs_le.mpr ⟨le_trans (by decide) h.1, h.2.trans (by decide)⟩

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

/-- Look up a partial sum in the one-pass table. -/
@[irreducible]
private def refinedPrefixSum (i : ℕ) : ℤ :=
  (refinedPrefixTotals 289279)[i]?.getD 0

/-- Each in-range partial sum agrees with the specification. -/
private theorem refined_prefix_sum_eq {i : ℕ} (hi : i ≤ 289279) :
    refinedPrefixSum i = ∑ j ∈ Finset.range i, refinedSplineSample (j + 1) := by
  unfold refinedPrefixSum
  exact congrArg (fun a : Option ℤ ↦ a.getD 0) (refined_prefix_totals_get le_rfl hi)

end PseudoPrime.PrimeTestBounds.MillerRabin
