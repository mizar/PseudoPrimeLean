/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module
public import PseudoPrime.AnalyticNumberTheory.Cert.Chebyshev.Joint.EventReplay
import all PseudoPrime.AnalyticNumberTheory.Cert.Chebyshev.ThetaLeeNosal.JointPackedMask
import Mathlib.Tactic.Linarith

/-! # Packed event supply for Joint high batches -/

namespace PseudoPrime.AnalyticNumberTheory.Cert.Chebyshev.Joint

/-- At every index below the first set bit, the bit is false. -/
private theorem bit_before_first {n i : ℕ} (h : i < n.trailingZeros) : n.testBit i = false := by
  induction n using Nat.div2Induction generalizing i with
  | ind n ih =>
    by_cases hn : n = 0
    · rw [hn, Nat.zero_testBit]
    rw [Nat.trailingZeros_def, ite_eq_right hn] at h
    by_cases he : n % 2 = 0
    · rw [ite_eq_left he] at h
      cases i with
      | zero => exact Nat.mod_two_eq_zero_iff_testBit_zero.mp he
      | succ i =>
        rw [Nat.testBit_succ]
        exact ih (Nat.pos_of_ne_zero hn) (Nat.lt_of_succ_lt_succ h)
    · rw [ite_eq_right he] at h
      exact False.elim (Nat.not_lt_zero i h)

/-- Return the first set-bit index capped by the remaining width. -/
private def nextBit (z k : ℕ) : ℕ :=
  if z = 0 then k else min k z.trailingZeros

/-- A bounded bit search excludes all earlier indices. -/
private theorem bit_before_next {z k i : ℕ} (h : i < nextBit z k) : z.testBit i = false := by
  by_cases hz : z = 0
  · rw [hz, Nat.zero_testBit]
  rw [nextBit, ite_eq_right hz] at h
  exact bit_before_first (Nat.lt_of_lt_of_le h (Nat.min_le_right _ _))

/-- Searching a shifted mask certifies each intervening position in the original mask. -/
private theorem shifted_bit_before_next {z start k i : ℕ} (h : i < nextBit (z >>> start) k) :
    z.testBit (start + i) = false := by
  rw [← Nat.testBit_shiftRight]
  exact bit_before_next h

/-- Translate the next odd sample back to a cursor offset, capped by the cell width. -/
private def nextOddBit (z a x k : ℕ) : ℕ :=
  let d := x - a
  let t := nextBit (z >>> (d / 2)) k
  min k (1 - d % 2 + 2 * t)

/-- Every odd sample before the proposed cursor has a zero in the packed mask. -/
private theorem odd_bit_before_next {z a x k i j : ℕ} (ha : a ≤ x) (hpos : x + i = a + 1 + 2 * j)
    (hi : i < nextOddBit z a x k) : z.testBit j = false := by
  let d := x - a
  let q := d / 2
  have hx : a + d = x := Nat.add_sub_of_le ha
  have hrem : d % 2 + 2 * q = d := Nat.mod_add_div d 2
  have hmod : d % 2 ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt d (by decide))
  have hsub : 1 - d % 2 + d % 2 = 1 := Nat.sub_add_cancel hmod
  have hq : q ≤ j := by
    by_contra! h
    have h' : j + 1 ≤ q := h
    linarith only [hx, hpos, hrem, h', Nat.zero_le i, Nat.zero_le (d % 2)]
  have hdiff : j - q + q = j := Nat.sub_add_cancel hq
  have hoff : i = 1 - d % 2 + 2 * (j - q) := by linarith only [hx, hpos, hrem, hsub, hdiff]
  have hi' : i < 1 - d % 2 + 2 * nextBit (z >>> q) k := Nat.lt_of_lt_of_le hi (Nat.min_le_right _ _)
  have hidx : j - q < nextBit (z >>> q) k := by
    rw [hoff] at hi'
    linarith only [hi']
  have hbit := shifted_bit_before_next hidx
  rwa [Nat.add_comm q, hdiff] at hbit

/-- Pack the positions of the higher powers in a half-open segment. -/
private def powerBits (a b : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | r :: rs => if a ≤ r.1 ∧ r.1 < b then (2 ^ (r.1 - a)) ||| powerBits a b rs else powerBits a b rs

/-- Each listed power in the segment sets its bit. -/
private theorem power_bit_of_mem {a b : ℕ} {row : ℕ × ℕ} {rows : List (ℕ × ℕ)} (ha : a ≤ row.1)
    (hb : row.1 < b) (hr : row ∈ rows) : (powerBits a b rows).testBit (row.1 - a) = true := by
  induction rows with
  | nil => exact (List.not_mem_nil hr).elim
  | cons r rs ih =>
    rw [powerBits]
    rcases List.mem_cons.mp hr with he | he
    · subst r
      rw [ite_eq_left ⟨ha, hb⟩, Nat.testBit_or, Nat.testBit_two_pow_self, Bool.true_or]
    · split
      · rw [Nat.testBit_or, ih he, Bool.or_true]
      · exact ih he

/-- A missing bit ensures that the verified power lookup returns zero. -/
private theorem power_at_eq_zero {a b n : ℕ} (ha : a ≤ n) (hb : n < b)
    (hz : (powerBits a b highPowers).testBit (n - a) = false) : powerAt a b n = 0 := by
  unfold powerAt lookupPower
  split
  next row h =>
    have hm := (List.mem_filter.mp (List.mem_of_find?_eq_some h)).1
    have he : row.1 = n := eq_of_beq (List.find?_some (p := fun r : ℕ × ℕ ↦ r.1 == n) h)
    have ht := power_bit_of_mem (he.symm ▸ ha) (he.symm ▸ hb) hm
    exact Bool.noConfusion (hz.symm.trans (he ▸ ht))
  next => rfl

/-- Complement composite marks within the packed odd window. -/
private def liveOdd (a w : ℕ) : ℕ :=
  let mask := 2 ^ w - 1
  mask ^^^ (mask &&& ThetaLeeNosal.jointCompositeMask a w)

/-- A prime has its bit set in the complemented mask. -/
private theorem prime_live {a w j : ℕ} (ha : a % 2 = 0) (hj : j < w) (hl : 1000 < a + 1 + 2 * j)
    (hu : a + 1 + 2 * j ≤ 1000000) (hp : (a + 1 + 2 * j).Prime) :
    (liveOdd a w).testBit j = true := by
  have he : (ThetaLeeNosal.jointCompositeMask a w).testBit j = false :=
    Bool.eq_false_iff.mpr (fun h ↦ (ThetaLeeNosal.joint_composite_mask_iff ha hj hl hu).mp h hp)
  simp only [liveOdd, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow_sub_one,
    decide_eq_true hj, he, Bool.true_and, Bool.true_xor, Bool.not_false]

/-- Search the odd-prime mask and the higher-power mask and use the earlier result. -/
private def packedNext (odd powers e a x k : ℕ) : ℕ :=
  min (nextOddBit odd e x k) (nextBit (powers >>> (x - a)) k)

/-- Identify the slot of an odd integer within an even-start segment. -/
private theorem odd_slot {a b w n : ℕ} (ha : a % 2 = 0) (hn : a ≤ n) (hb : n < b)
    (hw : b ≤ a + 2 * w + 1) (hodd : n % 2 = 1) :
    a + 1 + 2 * ((n - a) / 2) = n ∧ (n - a) / 2 < w := by
  have hs : a + (n - a) = n := Nat.add_sub_of_le hn
  have hmod : (n - a) % 2 = 1 := by
    rw [← hs, Nat.add_mod, ha, Nat.zero_add, Nat.mod_mod] at hodd
    exact hodd
  let j := (n - a) / 2
  have hjn : a + 1 + 2 * j = n := by
    have hdiv := Nat.mod_add_div (n - a) 2
    rw [hmod] at hdiv
    rw [Nat.add_assoc]
    exact (congrArg (a + ·) hdiv).trans hs
  have hj : j < w := by
    have hb' := hb.trans_le hw
    rw [← hjn] at hb'
    linarith only [hb']
  exact ⟨hjn, hj⟩

/-- Both masks exclude a contribution before the proposed next event. -/
private theorem packed_gap {e a b w x k i : ℕ} (he : e ≤ a) (ha : e % 2 = 0) (hl : 1000 < e)
    (hu : b ≤ 1000001) (hw : b ≤ e + 2 * w + 1) (hx : a ≤ x) (hk : x + k ≤ b)
    (hi : i < min (packedNext (liveOdd e w) (powerBits a b highPowers) e a x k) k) :
    ¬IsPrimePow (x + i) := by
  let n := x + i
  have hn : a ≤ n := hx.trans (Nat.le_add_right x i)
  have hin : i < k := Nat.lt_of_lt_of_le hi (min_le_right _ _)
  have hb : n < b := (Nat.add_lt_add_left hin x).trans_le hk
  have hcap : n ≤ 1000000 := Nat.lt_succ_iff.mp (hb.trans_le hu)
  have hnp : ¬n.Prime := by
    intro hp
    have hodd : n % 2 = 1 :=
      hp.eq_two_or_odd.resolve_left
        (ne_of_gt ((by decide : 2 < 1000).trans (hl.trans_le (he.trans hn))))
    obtain ⟨hjn, hj⟩ := odd_slot ha (he.trans hn) hb hw hodd
    have hz :=
      odd_bit_before_next (he.trans hx) hjn.symm
        (Nat.lt_of_lt_of_le hi ((min_le_left _ _).trans (min_le_left _ _)))
    exact
      Bool.noConfusion
        (hz.symm.trans
          (prime_live ha hj (hjn.symm ▸ hl.trans_le (he.trans hn)) (hjn.symm ▸ hcap)
            (hjn.symm ▸ hp)))
  have hd : n - a = x - a + i := by
    apply Nat.add_left_cancel (n := a)
    rw [Nat.add_sub_of_le hn, ← Nat.add_assoc, Nat.add_sub_of_le hx]
  have hz :=
    shifted_bit_before_next (Nat.lt_of_lt_of_le hi ((min_le_left _ _).trans (min_le_right _ _)))
  have hz' : (powerBits a b highPowers).testBit (n - a) = false := by
    rw [hd]
    exact hz
  exact (powerAt_spec hn hb hcap hnp).1 (power_at_eq_zero hn hb hz')

/-- The prime branch uses the packed flag; composite powers use the existing lookup. -/
private def packedMarker (odd e a b n : ℕ) : ℕ :=
  if decide (n % 2 = 1) && odd.testBit ((n - e) / 2) then n else powerAt a b n

/-- The live bit cannot be set for a composite in the certified window. -/
private theorem prime_of_live {a w j : ℕ} (ha : a % 2 = 0) (hj : j < w) (hl : 1000 < a + 1 + 2 * j)
    (hu : a + 1 + 2 * j ≤ 1000000) (ht : (liveOdd a w).testBit j = true) :
    (a + 1 + 2 * j).Prime := by
  by_contra hc
  have he := (ThetaLeeNosal.joint_composite_mask_iff ha hj hl hu).mpr hc
  simp only [liveOdd, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow_sub_one,
    decide_eq_true hj, he, Bool.true_and, Bool.true_xor, Bool.not_true, Bool.false_eq_true] at ht

/-- The packed marker equals the certified old marker at every cursor. -/
private theorem packed_marker_eq {e a b w n : ℕ} (hee : e ≤ a) (ha : e % 2 = 0) (hl : 1000 < e)
    (hu : b ≤ 1000001) (hw : b ≤ e + 2 * w + 1) (hn : a ≤ n) (hb : n < b) :
    markerAt a b n = packedMarker (liveOdd e w) e a b n := by
  have hcap : n ≤ 1000000 := Nat.lt_succ_iff.mp (hb.trans_le hu)
  have hflag : (decide (n % 2 = 1) && (liveOdd e w).testBit ((n - e) / 2)) = true ↔ n.Prime := by
    rw [Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨hodd, ht⟩
      obtain ⟨he, hj⟩ := odd_slot ha (hee.trans hn) hb hw hodd
      exact he ▸ prime_of_live ha hj (he.symm ▸ hl.trans_le (hee.trans hn)) (he.symm ▸ hcap) ht
    · intro hp
      have hodd : n % 2 = 1 :=
        hp.eq_two_or_odd.resolve_left
          (ne_of_gt ((by decide : 2 < 1000).trans (hl.trans_le (hee.trans hn))))
      obtain ⟨he, hj⟩ := odd_slot ha (hee.trans hn) hb hw hodd
      exact
        ⟨hodd,
          prime_live ha hj (he.symm ▸ hl.trans_le (hee.trans hn)) (he.symm ▸ hcap) (he.symm ▸ hp)⟩
  have hs := Bool.eq_iff_iff.mpr ((sieveFlag_iff hn hb hcap).trans hflag.symm)
  rw [markerAt, packedMarker, hs]

/-- The largest even integer at or below the left endpoint. -/
private def evenEntrance (a : ℕ) : ℕ :=
  2 * (a / 2)

/-- Prepare both masks, padding the odd-prime window when the left endpoint is odd. -/
public def packedWalk (a b w : ℕ) : ℕ → Edge → Edge :=
  let e := evenEntrance a
  let odd := liveOdd e w
  let powers := powerBits a b highPowers
  eventWalk (packedNext odd powers e a) (packedMarker odd e a b)

/-- The two masks and the power lookup give the original scalar traversal. -/
private theorem packed_walk_eq {a b w k : ℕ} (s : Edge) (hl : 3500 ≤ a) (hwide : 101 < b)
    (hu : b ≤ 1000001) (hw : b ≤ 2 * (a / 2) + 2 * w + 1) (hx : a ≤ s.n) (hk : s.n + k ≤ b) :
    packedWalk a b w k s = walk (gcdStep a b) k s := by
  have hleft : evenEntrance a ≤ a := Nat.mul_div_le a 2
  have heven : evenEntrance a % 2 = 0 := Nat.mul_mod_right 2 _
  have hpos : 1000 < evenEntrance a := by
    have hsum := Nat.mod_add_div a 2
    change a % 2 + evenEntrance a = a at hsum
    have hmod := Nat.mod_lt a (by decide : 0 < 2)
    linarith only [hsum, hmod, hl]
  rw [packedWalk]
  exact
    event_walk_eq _ _ hwide hu (fun _ _ h₁ h₂ _ h₃ ↦ packed_gap hleft heven hpos hu hw h₁ h₂ h₃)
      (fun _ h₁ h₂ ↦ packed_marker_eq hleft heven hpos hu hw h₁ h₂) k s hx hk

/-- A checked packed replay supplies the original scalar endpoint and high-range bounds. -/
public theorem packed_high_batch {s t : Edge} {w : ℕ} (lo : 3500 ≤ s.n) (hi : t.n ≤ 1000000)
    (hw : t.n ≤ 2 * (s.n / 2) + 2 * w + 1) (extra : ℕ → ℕ) (count : ℕ)
    (check :
      replayWithJump (gcdStep s.n t.n) (packedWalk s.n t.n w) s.n t.n extra (fun _ ↦ (4, 5)) count
          s =
        some t) :
    Segment Valid highEstimate s t := by
  apply high_batch_of_jump lo hi extra count _ ?_ check
  intro k e ha hb
  have hwide : 101 < t.n :=
    (by decide : 101 < 3500).trans_le (lo.trans (ha.trans ((Nat.le_add_right e.n k).trans hb)))
  exact packed_walk_eq e lo hwide (hi.trans (by decide)) hw ha hb

end PseudoPrime.AnalyticNumberTheory.Cert.Chebyshev.Joint
