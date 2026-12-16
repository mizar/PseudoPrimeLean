/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.JointChebyshev.JointSharpTypes
public import PseudoPrime.AnalyticNumberTheory.JointChebyshev.PointSound
public import PseudoPrime.AnalyticNumberTheory.JointChebyshev.MillionEndpoint
import all PseudoPrime.AnalyticNumberTheory.JointChebyshev.EventReplay
import all PseudoPrime.AnalyticNumberTheory.JointChebyshev.PackedEventReplay
import all PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.JointPackedMask
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Replay of packed prime-power events with sharp joint error bounds -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Check both psi deviations on [a,b) from the entrance and exit ticks.
For positive v also test the lower theta bound from the entrance power sum. -/
private def sharpTest (v a b l d H : ℕ) : Bool :=
  within (H - scale * a) a 179 250 && within (scale * b - l) b 179 250 &&
    (if v = 0 then true else within (scale * b - (l - d)) b v 1000)

/-- Given valid endpoint prefixes and a compatible theta threshold, a successful
cell check bounds every real x in [a,b). The upper theta estimate follows from psi. -/
private theorem sharp_test_sound {a b l h d e L H D E v : ℕ} {x : ℝ} (sa : Prefix a l h d e)
    (sb : Prefix (b - 1) L H D E) (hv : v ≠ 0 → (179 / 250 : ℝ) ≤ (v : ℝ) / 1000) (ha : (1 : ℝ) ≤ a)
    (hx : (a : ℝ) ≤ x) (hb : x < b) (hg : sharpTest v a b l d H = true) : sharpEstimate v x := by
  simp only [sharpTest, Bool.and_eq_true] at hg
  have hp : |Chebyshev.psi x - x| ≤ (179 / 250 : ℝ) * Real.sqrt x := by
    simpa only [Nat.cast_ofNat] using
      psi_cell_of_prefix sa sb (by decide : 0 < 250) (by norm_num only) ha hx hb hg.1.2 hg.1.1
  refine ⟨hp, fun h ↦ ?_⟩
  have ht := hg.2
  rw [ite_eq_right h] at ht
  simpa only [Nat.cast_ofNat] using
    theta_cell_of_prefix (u := v) (c := (179 / 250 : ℝ)) sa hx hb.le (by decide : 0 < 1000)
      (by simpa only [Nat.cast_ofNat] using hv h) hp ht

/-- A terminal cursor can weaken its tick bounds without moving. Transfer
validity by the edge inequalities and discharge the empty interval. -/
private theorem sharp_empty {s t : Edge} {v : ℕ}
    (h :
      s.n = t.n ∧
        t.psiLo ≤ s.psiLo ∧
        s.psiHi ≤ t.psiHi ∧
        t.powerLo ≤ s.powerLo ∧ s.powerHi ≤ t.powerHi ∧ t.psiLo + s.powerLo ≤ s.psiLo + t.powerLo) :
    Segment Valid (sharpEstimate v) s t := by
  intro hs
  exact
    ⟨(weaken_edge (s := s) (t := t) h hs).1, fun _ hl hr ↦ by
      rw [← h.1] at hr
      exact (not_lt_of_ge hl hr).elim⟩

/-- Replay count cells starting from a cursor, reading ten-bit widths minus one
from the high end of word. The supplied gap and marker functions drive the event walk.
Accept only if every cell passes and the terminal cursor can be weakened to t. -/
private def sharpCells (v word : ℕ) (next : ℕ → ℕ → ℕ) (marker : ℕ → ℕ) (a : ℕ) (t : Edge) :
    ℕ → Edge → Bool
  | 0, s =>
    decide
      (s.n = t.n ∧
        t.psiLo ≤ s.psiLo ∧
        s.psiHi ≤ t.psiHi ∧
        t.powerLo ≤ s.powerLo ∧ s.powerHi ≤ t.powerHi ∧ t.psiLo + s.powerLo ≤ s.psiLo + t.powerLo)
  | count + 1, s =>
    let len := ((word >>> (10 * count)) % 1024) + 1
    if a ≤ s.n ∧ s.n + len ≤ t.n ∧ 1 ≤ s.n then
      let f := advance entranceTicks s (marker s.n)
      let u := groupWalk next marker len s ⟨0, 0, 0, 0, 0⟩
      if sharpTest v s.n u.n f.psiLo f.powerLo u.psiHi then
        sharpCells v word next marker a t count u
      else false
    else false

/-- A successful replay with sound gap and marker functions transports validity
and proves the sharp estimates throughout the segment. Induct on the remaining cells,
composing the first cell with the recursive segment. -/
private theorem sharp_cells_sound {v word a : ℕ} {t : Edge} {next : ℕ → ℕ → ℕ} {marker : ℕ → ℕ}
    (hv : v ≠ 0 → (179 / 250 : ℝ) ≤ (v : ℝ) / 1000)
    (hgap : ∀ x k, a ≤ x → x + k ≤ t.n → ∀ i < min (next x k) k, ¬IsPrimePow (x + i))
    (hm : ∀ x, a ≤ x → x < t.n → Marker x (marker x)) (count : ℕ) {s : Edge}
    (hc : sharpCells v word next marker a t count s = true) :
    Segment Valid (sharpEstimate v) s t := by
  induction count generalizing s with
  | zero => exact sharp_empty (of_decide_eq_true hc)
  | succ count ih =>
    rw [sharpCells] at hc
    dsimp only at hc
    split at hc
    next hr =>
      obtain ⟨ha, hb, hn⟩ := hr
      split at hc
      next hg =>
        apply segment_comp (k := ih hc)
        intro hs
        have hx : s.n < t.n := (Nat.lt_add_of_pos_right (Nat.succ_pos _)).trans_le hb
        have hf := entrance_valid hs (hm _ ha hx)
        have hu := (group_walk_sound hgap hm _ (start_live hs 0 0) ha hb).2
        refine ⟨hu, ?_⟩
        intro x hl hh
        exact sharp_test_sound hf hu.2 hv (by exact_mod_cast hn) hl hh hg
      next => contradiction
    next => contradiction

/-- Build the packed odd-prime and higher-power masks for the endpoints s and t.
Use w odd positions, theta threshold v and the encoded count widths in word.
The Boolean result certifies the entire batch when the mask covers the interval. -/
public def sharpCheck (s t : Edge) (w v word count : ℕ) : Bool :=
  let e := evenEntrance s.n
  let odd := liveOdd e w
  let powers := powerBits s.n t.n highPowers
  sharpCells v word (packedNext odd powers e s.n) (packedMarker odd e s.n t.n) s.n t count s

/-- For a covered interval between 1423 and one million, a successful packed
check at a compatible threshold gives the sharp segment. The even mask origin exceeds
1000, so the packed gap and marker lemmas apply even to the first batch. -/
public theorem sharp_batch {s t : Edge} {w v : ℕ} (lo : 1423 ≤ s.n) (hi : t.n ≤ 1000000)
    (hw : t.n ≤ 2 * (s.n / 2) + 2 * w + 1) (hv : v ≠ 0 → (179 / 250 : ℝ) ≤ (v : ℝ) / 1000)
    (word count : ℕ) (check : sharpCheck s t w v word count = true) :
    Segment Valid (sharpEstimate v) s t := by
  have hleft : evenEntrance s.n ≤ s.n := Nat.mul_div_le s.n 2
  have heven : evenEntrance s.n % 2 = 0 := Nat.mul_mod_right 2 _
  have hpos : 1000 < evenEntrance s.n := by
    have hsum := Nat.mod_add_div s.n 2
    change s.n % 2 + evenEntrance s.n = s.n at hsum
    have hmod := Nat.mod_lt s.n (by decide : 0 < 2)
    linarith only [hsum, hmod, lo]
  have hu := hi.trans (by decide : 1000000 ≤ 1000001)
  unfold sharpCheck at check
  apply sharp_cells_sound hv _ _ count check
  · exact fun _ _ h₁ h₂ _ h₃ ↦ packed_gap hleft heven hpos hu hw h₁ h₂ h₃
  · intro x hx hy
    rw [← packed_marker_eq hleft heven hpos hu hw hx hy]
    exact markerAt_sound hx hy (hy.le.trans hi)

/-- Upgrade a psi-only segment to both bounds when the terminal power ticks
are at most 611/500 times the square root of the initial cursor, in tick units.
The monotone defect estimate works for a whole group of adjacent batches. -/
public theorem sharp_defect {s t : Edge} (h : Segment Valid (sharpEstimate 0) s t)
    (g : within t.powerHi s.n 611 500 = true) : Segment Valid (sharpEstimate 1938) s t := by
  intro hs
  obtain ⟨ht, hh⟩ := h hs
  refine ⟨ht, ?_⟩
  intro x ha hb
  have hp := (hh x ha hb).1
  refine ⟨hp, fun _ ↦ ?_⟩
  exact theta_cell_of_defect ht.2 ha hb (by decide) g (by norm_num only) hp

/-- A positive theta threshold of at most 1938 thousandths implies the common
threshold 1938. Keep the psi estimate and terminal state unchanged. -/
public theorem sharp_weaken {s t : Edge} {v : ℕ} (hv : v ≠ 0) (hu : v ≤ 1938)
    (h : Segment Valid (sharpEstimate v) s t) : Segment Valid (sharpEstimate 1938) s t := by
  intro hs
  obtain ⟨ht, hh⟩ := h hs
  refine ⟨ht, ?_⟩
  intro x hx hy
  have he := hh x hx hy
  exact
    ⟨he.1, fun _ ↦
      (he.2 hv).trans
        (mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (Nat.cast_le.mpr hu) (by norm_num only))
          (Real.sqrt_nonneg _))⟩

/-- Recover the legacy high estimate on any sharp segment by increasing
both coefficients. This preserves every cursor used by downstream prefix proofs. -/
public theorem sharp_to_high {s t : Edge} (h : Segment Valid (sharpEstimate 1938) s t) :
    Segment Valid highEstimate s t := by
  intro hs
  obtain ⟨ht, hh⟩ := h hs
  refine ⟨ht, ?_⟩
  intro x hx hy
  have he := hh x hx hy
  exact
    ⟨he.1.trans (mul_le_mul_of_nonneg_right (by norm_num only) (Real.sqrt_nonneg _)),
      (he.2 (by decide)).trans (mul_le_mul_of_nonneg_right (by norm_num only) (Real.sqrt_nonneg _))⟩

/-- The valid terminal cursor yields the lower theta tick at one million.
Subtract the upper power ticks from the lower psi ticks before rounding the error. -/
public theorem sharp_theta_entry (hs : Valid millionEdge) :
    (998484095778466271 : ℝ) / scale ≤ Chebyshev.theta 1000000 := by
  have hprev :
    Prefix 999999 millionEdge.psiLo millionEdge.psiHi millionEdge.powerLo millionEdge.powerHi :=
    hs.2
  have he := theta_lower_from_prefix hprev (x := 1000000) (by norm_num only)
  rw [show millionEdge.psiLo - millionEdge.powerLo = 998484095778466271 by decide +kernel] at he
  simpa only [Nat.cast_ofNat] using he

/-- At one million a valid terminal cursor gives both sharp estimates.
The endpoint is not a prime power, so extend the prefix unchanged and check the
three squared inequalities at this point. -/
public theorem sharp_endpoint (hs : Valid millionEdge) : sharpEstimate 1938 1000000 := by
  have hprev :
    Prefix 999999 millionEdge.psiLo millionEdge.psiHi millionEdge.powerLo millionEdge.powerHi :=
    hs.2
  have hn : ¬IsPrimePow (999999 + 1 : ℕ) := by decide +kernel
  have hp :
    Prefix 1000000 millionEdge.psiLo millionEdge.psiHi millionEdge.powerLo millionEdge.powerHi :=
    prefix_other hprev hn (fun h ↦ hn h.isPrimePow)
  have he :=
    point_of_prefix (u := 179) (v := 250) (U := 1938) (V := 1000) hp (by decide) (by decide)
      (by norm_num only) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine ⟨?_, fun _ ↦ ?_⟩
  · simpa only [Nat.cast_ofNat] using he.1
  · simpa only [Nat.cast_ofNat] using he.2

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
