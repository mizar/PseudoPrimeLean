/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.JointChebyshev.JointSharpTypes
public import PseudoPrime.AnalyticNumberTheory.JointChebyshev.PointSound
public import PseudoPrime.AnalyticNumberTheory.JointChebyshev.MillionEndpoint
import all PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.JointPackedMask
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighKernel
import all PseudoPrime.AnalyticNumberTheory.JointChebyshev.PrimeTicks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Replay of packed prime-power events with sharp joint error bounds -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Unrounded lower ticks for a group of primes sharing the exponent and mantissa.
The last two inputs are the sum of remainders and their sum of squares. -/
private noncomputable def rawLo (k j m t u : ℕ) : ℝ :=
  let d : ℝ := ↑(j * 2 ^ k : ℕ)
  m * ((gridTicks (j - 32)).1 + (k : ℝ) * (gridTicks 32).1) + scale * (2 * d * t - u) / (2 * d * d)

/-- The upper correction is linear in the sum of remainders at the same grid point. -/
private noncomputable def rawHi (k j m t : ℕ) : ℝ :=
  m * ((gridTicks (j - 32)).2 + (k : ℝ) * (gridTicks 32).2) + scale * ((t : ℝ) / ↑(j * 2 ^ k : ℕ))

/-- Clearing the positive denominator recovers the quadratic correction for one prime. -/
private theorem singleton_residual {d r : ℕ} (hd : 0 < d) :
    (scale : ℝ) * (2 * d * r - ↑(r * r : ℕ)) / (2 * d * d) =
      scale * (((r : ℝ) / d) * (2 - (r : ℝ) / d) / 2) := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  apply (div_eq_iff (mul_pos (mul_pos (by norm_num only) hd') hd').ne').2
  rw [Nat.cast_mul]
  have hz := mul_div_cancel₀ (r : ℝ) hd'.ne'
  linear_combination -(scale * (2 * (d : ℝ) - r - d * ((r : ℝ) / d))) * hz

/-- At positive input, one group entry encloses the scaled logarithm before division
is rounded. The range and remainder inequalities will also control subtraction. -/
private theorem single_ticks {p : ℕ} (hp : p ≠ 0) :
    let k := p.log2
    let j := 32 * p / 2 ^ k
    let r := 32 * p % 2 ^ k
    32 ≤ j ∧
      j < 64 ∧
      r < 2 ^ k ∧
      rawLo k j 1 r (r * r) ≤ scale * Real.log p ∧ scale * Real.log p ≤ rawHi k j 1 r := by
  let k := p.log2
  let q := 2 ^ k
  let j := 32 * p / q
  let r := 32 * p % q
  let d := j * q
  obtain ⟨hj, hu⟩ := grid_range hp
  have hj' : 32 ≤ j := hj
  have hq : 0 < q := Nat.two_pow_pos _
  have hd : 0 < d := Nat.mul_pos (Nat.zero_lt_of_lt hj') hq
  have hidx : j - 32 < 32 := by
    have h := Nat.sub_add_cancel hj'
    change j < 64 at hu
    linarith only [h, hu]
  have hp' : d + r = 32 * p := by simpa only [d, Nat.mul_comm j q] using Nat.div_add_mod (32 * p) q
  have hg :=
    grid_decomp hidx (div_nonneg (Nat.cast_nonneg r) (Nat.cast_nonneg d))
      (binary_product (k := k) hj' hd rfl hp')
  have hs := Nat.cast_nonneg (α := ℝ) scale
  have hlo := mul_le_mul_of_nonneg_left hg.1 hs
  have hhi := mul_le_mul_of_nonneg_left hg.2 hs
  rw [clear_ticks] at hlo hhi
  refine ⟨hj, hu, Nat.mod_lt _ hq, ?_, ?_⟩
  · change rawLo k j 1 r (r * r) ≤ _
    simp only [rawLo, Nat.cast_one, one_mul]
    rw [singleton_residual (d := j * 2 ^ k) hd]
    linarith only [hlo]
  · change _ ≤ rawHi k j 1 r
    simp only [rawHi, Nat.cast_one, one_mul]
    linarith only [hhi]

/-- On the dyadic grid the shifted correction fits below the quadratic one.
Use the upper bound on the right endpoint and the nonnegative quadratic remainder. -/
private theorem shift_correction {d q r : ℕ} (hd : 0 < d) (hr : r ≤ d) (hu : d + r ≤ q) :
    ((scale * r / q : ℕ) : ℝ) ≤ (scale : ℝ) * (2 * d * r - ↑(r * r : ℕ)) / (2 * d * d) := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  apply (le_div_iff₀ (mul_pos (mul_pos (by norm_num only) hd') hd')).2
  have h₁ := (Nat.cast_le (α := ℝ)).mpr (Nat.div_mul_le_self (scale * r) q)
  rw [Nat.cast_mul, Nat.cast_mul] at h₁
  have h₂ := (Nat.cast_le (α := ℝ)).mpr hu
  rw [Nat.cast_add] at h₂
  have h₃ := (Nat.cast_le (α := ℝ)).mpr hr
  let l : ℝ := ↑(scale * r / q : ℕ)
  have hl : 0 ≤ l := Nat.cast_nonneg _
  have hm : l * (d + (r : ℝ)) ≤ scale * (r : ℝ) := (mul_le_mul_of_nonneg_left h₂ hl).trans h₁
  have ht := mul_le_mul_of_nonneg_right hm (show (0 : ℝ) ≤ 2 * d - r by linarith only [hd', h₃])
  rw [Nat.cast_mul]
  have he := mul_nonneg (mul_nonneg hl (Nat.cast_nonneg (α := ℝ) r)) (sub_nonneg.mpr h₃)
  change l * _ ≤ _
  linarith only [ht, he]

/-- Lower ticks at the left endpoint use the coarser denominator 64 times the dyadic scale.
The auxiliary upper tick uses the existing pointwise enclosure. -/
private def entranceTicks (p : ℕ) : ℕ × ℕ :=
  let k := p.log2
  let q := 2 ^ k
  let j := 32 * p / q
  let r := 32 * p % q
  ((gridTicks (j - 32)).1 + k * (gridTicks 32).1 + ((scale * r) >>> (k + 6)), (certifiedTicks p).2)

/-- The first event in a cell needs a lower bound before the group is settled.
The upper tick is retained solely for the existing prefix interface. -/
private theorem entrance_sound {p : ℕ} (hp : p ≠ 0) :
    ((entranceTicks p).1 : ℝ) ≤ scale * Real.log p ∧
      scale * Real.log p ≤ ((entranceTicks p).2 : ℝ) := by
  refine ⟨?_, (primeTicks_sound hp).2⟩
  obtain ⟨hj, hu, hr, hlo, _⟩ := single_ticks hp
  let k := p.log2
  let j := 32 * p / 2 ^ k
  let r := 32 * p % 2 ^ k
  let d := j * 2 ^ k
  have hq : 0 < 2 ^ k := Nat.two_pow_pos _
  have hmin : 2 ^ k ≤ d := Nat.le_mul_of_pos_left _ (Nat.zero_lt_of_lt hj)
  have hmax : d + r ≤ 2 ^ (k + 6) := by
    have h := Nat.mul_le_mul_right (2 ^ k) (show j + 1 ≤ 64 from hu)
    rw [pow_add]
    change r < 2 ^ k at hr
    change j * 2 ^ k + r ≤ 2 ^ k * 64
    linarith only [h, hr]
  apply le_trans _ hlo
  simp only [entranceTicks, Nat.shiftRight_eq_div_pow, rawLo, Nat.cast_add, Nat.cast_mul,
    Nat.cast_one, one_mul]
  have h := shift_correction (hq.trans_le hmin) (hr.le.trans hmin) hmax
  simpa only [d, Nat.cast_mul] using
    add_le_add_right h (((gridTicks (j - 32)).1 : ℝ) + k * ((gridTicks 32).1 : ℝ))

/-- The unfinished prime group stores the binary exponent, grid point, number of primes,
sum of remainders and sum of squared remainders. A zero count denotes the empty group. -/
private structure Pending where
  k : ℕ
  j : ℕ
  count : ℕ
  total : ℕ
  squares : ℕ

/-- Add the common grid contribution and the two rounded corrections to psi.
Prime events make no contribution to the defect. -/
private def settle (s : Edge) (g : Pending) : Edge :=
  if g.count = 0 then s
  else
    let t := gridTicks (g.j - 32)
    let d := g.j * 2 ^ g.k
    let lo :=
      g.count * (t.1 + g.k * (gridTicks 32).1) + scale * (2 * d * g.total - g.squares) / (2 * d * d)
    let hi := g.count * (t.2 + g.k * (gridTicks 32).2) + (scale * g.total + d - 1) / d
    { s with
      psiLo := s.psiLo + lo, psiHi := s.psiHi + hi }

/-- In a nonempty group the denominator is positive and the quadratic numerator
can be subtracted in the naturals. The empty group carries no residual terms. -/
private def Ready (g : Pending) : Prop :=
  (g.count = 0 → g.total = 0 ∧ g.squares = 0) ∧
    (g.count ≠ 0 → 0 < g.j) ∧ g.squares ≤ 2 * (g.j * 2 ^ g.k) * g.total

/-- Flooring the nonnegative accumulated numerator decreases the real lower correction. -/
private theorem floor_group {d t u : ℕ} (hd : 0 < d) (hu : u ≤ 2 * d * t) :
    ((scale * (2 * d * t - u) / (2 * d * d) : ℕ) : ℝ) ≤
      scale * (2 * (d : ℝ) * t - u) / (2 * d * d) := by
  have h : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  apply (le_div_iff₀ (mul_pos (mul_pos (by norm_num only) h) h)).2
  have ht := (Nat.cast_le (α := ℝ)).mpr (Nat.div_mul_le_self (scale * (2 * d * t - u)) (2 * d * d))
  simpa only [Nat.cast_mul, Nat.cast_sub hu, Nat.cast_ofNat] using ht

/-- Enclose the two scaled functions up to the cursor using the exact pending corrections.
Pending primes add equal amounts to both functions and leave the defect unchanged. -/
private def Live (s : Edge) (g : Pending) : Prop :=
  0 < s.n ∧
    Ready g ∧
    Bounds (scale * Chebyshev.psi (s.n - 1 : ℕ)) (scale * Chebyshev.theta (s.n - 1 : ℕ))
      (s.psiLo + rawLo g.k g.j g.count g.total g.squares) (s.psiHi + rawHi g.k g.j g.count g.total)
      s.powerLo s.powerHi

/-- With no pending primes the invariant reduces to the scalar prefix. -/
private theorem start_live {s : Edge} (hs : Valid s) (k j : ℕ) : Live s ⟨k, j, 0, 0, 0⟩ := by
  refine ⟨hs.1, by exact ⟨fun _ ↦ ⟨rfl, rfl⟩, fun hn ↦ (hn rfl).elim, Nat.zero_le _⟩, ?_⟩
  simpa only [Prefix, rawLo, rawHi, Nat.cast_zero, mul_zero, zero_mul, zero_div, sub_zero,
    add_zero] using (show Prefix _ _ _ _ _ from hs.2)

/-- Round the pending group outwards. Both lower bounds use the same rounded correction
and the defect still refers only to the higher powers. -/
private theorem settle_valid {s : Edge} {g : Pending} (h : Live s g) : Valid (settle s g) := by
  obtain ⟨hn, ⟨hz, hp, hu⟩, hb⟩ := h
  rw [settle]
  split
  next he =>
    obtain ⟨ht, hs⟩ := hz he
    refine ⟨hn, ?_⟩
    simpa only [Prefix, rawLo, rawHi, he, ht, hs, Nat.cast_zero, mul_zero, zero_mul, zero_div,
      sub_zero, add_zero] using hb
  next he =>
    have hd := Nat.mul_pos (hp he) (Nat.two_pow_pos g.k)
    have hl := floor_group hd hu
    have hh := upper_ticks (s := scale) (r := g.total) hd
    refine ⟨hn, ?_⟩
    simp only [Prefix, Nat.cast_add, Nat.cast_mul]
    simp only [rawLo, rawHi, Nat.cast_mul] at hb
    simp only [Nat.cast_mul] at hl hh
    exact
      ⟨by linarith only [hb.psiLo, hl], by linarith only [hb.psiHi, hh], hb.defectLo, hb.defectHi,
        by linarith only [hb.thetaLo, hl]⟩

/-- Each valid scalar update adds the Mangoldt weight to psi and the prime indicator
times the logarithm to theta. The cursor is positive, so its predecessor is exact. -/
private theorem live_next {s : Edge} {g : Pending} (h : Live s g) :
    Bounds (scale * Chebyshev.psi s.n) (scale * Chebyshev.theta s.n)
      (s.psiLo + rawLo g.k g.j g.count g.total g.squares +
        scale * ArithmeticFunction.vonMangoldt s.n)
      (s.psiHi + rawHi g.k g.j g.count g.total + scale * ArithmeticFunction.vonMangoldt s.n)
      (s.powerLo +
        (scale * ArithmeticFunction.vonMangoldt s.n -
          scale * (if s.n.Prime then Real.log s.n else 0)))
      (s.powerHi +
        (scale * ArithmeticFunction.vonMangoldt s.n -
          scale * (if s.n.Prime then Real.log s.n else 0))) := by
  have he := Nat.sub_add_cancel h.1
  have hp := psi_next (s.n - 1)
  have ht := theta_next (s.n - 1)
  rw [he] at hp ht
  rw [hp, ht, mul_add, mul_add]
  exact bounds_add h.2.2 ⟨le_rfl, le_rfl, le_rfl, le_rfl, (sub_sub_cancel _ _).le⟩

/-- A gap with no prime powers changes only the cursor. -/
private theorem live_gap {s : Edge} {g : Pending} (h : Live s g) (k : ℕ)
    (hg : ∀ i < k, ¬IsPrimePow (s.n + i)) : Live { s with n := s.n + k } g := by
  induction k with
  | zero => exact h
  | succ k ih =>
    have hx := live_next (ih (fun i hi ↦ hg i (Nat.lt_succ_of_lt hi)))
    have hn := hg k (Nat.lt_succ_self k)
    have hc : ¬(s.n + k).Prime := fun hp ↦ hn hp.isPrimePow
    refine ⟨Nat.add_pos_left h.1 _, h.2.1, ?_⟩
    simpa only [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hn, ite_eq_right hc, mul_zero,
      sub_zero, add_zero, ← Nat.add_assoc, Nat.add_sub_cancel] using hx

/-- A higher prime power updates the scalar ticks on both sides without disturbing
the pending prime group. A zero marker is a gap of length one. -/
private theorem live_composite {s : Edge} {g : Pending} {p : ℕ} (h : Live s g) (hm : Marker s.n p)
    (hne : p ≠ s.n) : Live (advance certifiedTicks s p) g := by
  have hx := live_next h
  cases hm with
  | other hn =>
    have hc : ¬s.n.Prime := fun hp ↦ hn hp.isPrimePow
    refine ⟨Nat.succ_pos _, h.2.1, ?_⟩
    simpa only [advance, ite_true, Nat.add_sub_cancel,
      ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hn, ite_eq_right hc, mul_zero, sub_zero,
      add_zero] using hx
  | prime => exact (hne rfl).elim
  | @power p k hn hp hk
    hc =>
    have hv : ArithmeticFunction.vonMangoldt s.n = Real.log p := by
      rw [hn, ArithmeticFunction.vonMangoldt_apply_pow hk,
        ArithmeticFunction.vonMangoldt_apply_prime hp]
    rw [hv, ite_eq_right hc, mul_zero, sub_zero] at hx
    have ht := primeTicks_sound hp.ne_zero
    rw [advance, ite_eq_right hp.ne_zero, ite_eq_right hne]
    refine ⟨Nat.succ_pos _, h.2.1, ?_⟩
    simp only [Nat.add_sub_cancel, Nat.cast_add, certifiedTicks]
    exact
      ⟨by linarith only [ht.1, hx.psiLo], by linarith only [ht.2, hx.psiHi],
        (add_le_add_right ht.1 _).trans hx.defectLo, hx.defectHi.trans (add_le_add_right ht.2 _), by
        linarith only [hx.thetaLo]⟩

/-- Merging another prime in a fixed group adds the unrounded lower correction exactly. -/
private theorem rawLo_add (k j m t u r : ℕ) :
    rawLo k j (m + 1) (t + r) (u + r * r) = rawLo k j m t u + rawLo k j 1 r (r * r) := by
  simp only [rawLo, Nat.cast_add, Nat.cast_one, div_eq_mul_inv]
  ring

/-- The linear upper correction is additive in the count and total remainder. -/
private theorem rawHi_add (k j m t r : ℕ) :
    rawHi k j (m + 1) (t + r) = rawHi k j m t + rawHi k j 1 r := by
  simp only [rawHi, Nat.cast_add, Nat.cast_one, div_eq_mul_inv]
  ring

/-- Append one prime at the pending grid point. Additivity of the unrounded
bounds keeps the defect fixed and the new square fits under twice the denominator
times its remainder. -/
private theorem append_prime {s : Edge} {k j m t u r : ℕ} (h : Live s ⟨k, j, m, t, u⟩)
    (hp : s.n.Prime) (hj : 32 ≤ j) (hr : r < 2 ^ k)
    (hl : rawLo k j 1 r (r * r) ≤ scale * Real.log s.n)
    (hh : scale * Real.log s.n ≤ rawHi k j 1 r) :
    Live { s with n := s.n + 1 } ⟨k, j, m + 1, t + r, u + r * r⟩ := by
  have hx := live_next h
  rw [ArithmeticFunction.vonMangoldt_apply_prime hp, ite_eq_left hp, sub_self, add_zero,
    add_zero] at hx
  have hj' := Nat.zero_lt_of_lt hj
  have hm := hr.le.trans (Nat.le_mul_of_pos_left _ hj')
  have hsq := Nat.mul_le_mul_right r (hm.trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)))
  have hu := Nat.add_le_add h.2.1.2.2 hsq
  refine ⟨Nat.succ_pos _, ⟨fun he ↦ (Nat.succ_ne_zero m he).elim, fun _ ↦ hj', ?_⟩, ?_⟩
  · exact (Nat.mul_add _ t r).symm ▸ hu
  · simp only [Nat.add_sub_cancel, rawLo_add, rawHi_add]
    exact
      ⟨by linarith only [hx.psiLo, hl], by linarith only [hx.psiHi, hh], hx.defectLo, hx.defectHi,
        by linarith only [hx.thetaLo, hl]⟩

/-- Settling leaves the location of the next event unchanged. -/
private theorem settle_n (s : Edge) (g : Pending) : (settle s g).n = s.n := by
  unfold settle
  split <;> rfl

/-- Add the marked event and advance the cursor. A prime starts a fresh group when
its exponent or grid index changes. A higher power uses the scalar update. -/
private def collect (s : Edge) (g : Pending) (p : ℕ) : Edge × Pending :=
  if p = s.n then
    let k := p.log2
    let q := 2 ^ k
    let j := 32 * p / q
    let r := 32 * p % q
    if g.k = k ∧ g.j = j then
      ({ s with n := s.n + 1 }, ⟨k, j, g.count + 1, g.total + r, g.squares + r * r⟩)
    else ({ (settle s g) with n := s.n + 1 }, ⟨k, j, 1, r, r * r⟩)
  else (advance certifiedTicks s p, g)

/-- Each event update increments the cursor at the supplied event position. -/
private theorem advance_cursor (ticks : ℕ → ℕ × ℕ) (s : Edge) (p : ℕ) :
    (advance ticks s p).n = s.n + 1 := by
  unfold advance
  split
  · rfl
  · split <;> rfl

/-- A valid marker makes the grouped transition sound, including the case where the
new event forces settlement. The result records the precise cursor for recursion. -/
private theorem collect_live {s : Edge} {g : Pending} {p : ℕ} (h : Live s g) (hm : Marker s.n p) :
    (collect s g p).1.n = s.n + 1 ∧ Live (collect s g p).1 (collect s g p).2 := by
  by_cases he : p = s.n
  · subst p
    have hp : s.n.Prime := by
      generalize hx : s.n = n at hm ⊢
      cases hm with
      | other => exact (h.1.ne' hx).elim
      | prime ht => exact ht
      | power _ ht _ _ => exact ht
    obtain ⟨hj, _, hr, hl, hh⟩ := single_ticks hp.ne_zero
    rw [collect, ite_eq_left rfl]
    dsimp only
    split
    next
      he =>
      have ha :=
        append_prime (m := g.count) (t := g.total) (u := g.squares)
          (by
            rw [← he.2, ← he.1]; exact h)
          hp hj hr hl hh
      exact ⟨rfl, ha⟩
    next =>
      have ht := start_live (settle_valid h) s.n.log2 (32 * s.n / 2 ^ s.n.log2)
      have hc := settle_n s g
      have ha :=
        append_prime ht (hc.symm ▸ hp) hj hr
          (by
            rw [hc]; exact hl)
          (by
            rw [hc]; exact hh)
      simp only [hc, Nat.zero_add] at ha
      exact ⟨rfl, ha⟩
  · rw [collect, ite_eq_right he]
    exact ⟨advance_cursor _ _ _, live_composite h hm he⟩

/-- Jump to the next event and consume it. The remaining length decreases by the gap
plus one. Settle the last group exactly once when leaving the cell. -/
private def groupWalk (next : ℕ → ℕ → ℕ) (marker : ℕ → ℕ) (len : ℕ) (s : Edge) (g : Pending) :
    Edge :=
  let d := next s.n len
  if h : d < len then
    let t := collect { s with n := s.n + d } g (marker (s.n + d))
    groupWalk next marker (len - (d + 1)) t.1 t.2
  else settle { s with n := s.n + len } g
termination_by len
decreasing_by exact Nat.sub_lt (Nat.zero_lt_of_lt h) (Nat.succ_pos _)

/-- A supplier skipping only nonpowers and reporting correct markers yields a valid
prefix at the exact cell boundary. Induct on the remaining length, keeping the pending
group in the invariant even across a composite prime power. -/
private theorem group_walk_sound {a b : ℕ} {next : ℕ → ℕ → ℕ} {marker : ℕ → ℕ}
    (hgap : ∀ x k, a ≤ x → x + k ≤ b → ∀ i < min (next x k) k, ¬IsPrimePow (x + i))
    (hm : ∀ x, a ≤ x → x < b → Marker x (marker x)) (len : ℕ) {s : Edge} {g : Pending}
    (h : Live s g) (ha : a ≤ s.n) (hb : s.n + len ≤ b) :
    (groupWalk next marker len s g).n = s.n + len ∧ Valid (groupWalk next marker len s g) := by
  induction len using Nat.strong_induction_on generalizing s g with
  | ind len ih =>
    have hz := live_gap h _ (hgap _ _ ha hb)
    let d := next s.n len
    rw [groupWalk]
    dsimp only
    split
    next hd =>
      change d < len at hd
      rw [min_eq_left hd.le] at hz
      have hx :=
        hm (s.n + d) (ha.trans (Nat.le_add_right _ _)) ((Nat.add_lt_add_left hd s.n).trans_le hb)
      obtain ⟨ht, hv⟩ := collect_live hz hx
      have he := Nat.add_sub_of_le (show d + 1 ≤ len from hd)
      have hs : ∀ n, n = s.n + d + 1 → n + (len - (d + 1)) = s.n + len := by
        intro n hn
        rw [hn, Nat.add_assoc s.n d 1, Nat.add_assoc, he]
      have hu := hs _ ht
      obtain ⟨hn, hf⟩ :=
        ih _ (Nat.sub_lt (Nat.zero_lt_of_lt hd) (Nat.succ_pos _)) hv
          (ha.trans (ht.symm ▸ Nat.le_succ_of_le (Nat.le_add_right _ _))) (hu.symm ▸ hb)
      exact ⟨hn.trans hu, hf⟩
    next hd =>
      rw [min_eq_right (Nat.le_of_not_lt hd)] at hz
      exact ⟨settle_n _ _, settle_valid hz⟩

/-- The separate left-endpoint update is valid even when the cell has width one.
Prime powers use equal ticks in psi and the defect. -/
private theorem entrance_valid {s : Edge} {p : ℕ} (hs : Valid s) (hm : Marker s.n p) :
    Prefix s.n (advance entranceTicks s p).psiLo (advance entranceTicks s p).psiHi
      (advance entranceTicks s p).powerLo (advance entranceTicks s p).powerHi := by
  obtain ⟨n, l, h, d, e⟩ := s
  cases n with
  | zero => exact False.elim (Nat.not_lt_zero _ hs.1)
  | succ n =>
    have a : Prefix n l h d e := hs.2
    change Marker (n + 1) p at hm
    cases hm with
    | other hn => exact prefix_other a hn (fun hp ↦ hn hp.isPrimePow)
    | prime hp =>
      have ht := entrance_sound hp.ne_zero
      simpa only [advance, ite_eq_right hp.ne_zero, ite_true] using prefix_prime a hp ht.1 ht.2
    | power hn hp hk hc =>
      have ht := entrance_sound hp.ne_zero
      have hne : _ ≠ n + 1 := fun he ↦ hc (he ▸ hp)
      simpa only [advance, ite_eq_right hp.ne_zero, ite_eq_right hne] using
        prefix_power a hn hp hk hc ht.1 ht.2

/-- A tighter state may be weakened to the published endpoint. The cross sum preserves
the lower bound on theta even if the lower defect tick has increased. -/
private theorem weaken_edge {s t : Edge}
    (h :
      s.n = t.n ∧
        t.psiLo ≤ s.psiLo ∧
        s.psiHi ≤ t.psiHi ∧
        t.powerLo ≤ s.powerLo ∧ s.powerHi ≤ t.powerHi ∧ t.psiLo + s.powerLo ≤ s.psiLo + t.powerLo) :
    Segment Valid highEstimate s t := by
  obtain ⟨hn, hl, hu, hd, he, ht⟩ := h
  intro hs
  refine ⟨⟨hn ▸ hs.1, ?_⟩, ?_⟩
  · rw [← hn]
    have hc := (Nat.cast_le (α := ℝ)).mpr ht
    rw [Nat.cast_add, Nat.cast_add] at hc
    have hb := hs.2
    unfold Prefix at hb
    exact
      ⟨(Nat.cast_le.mpr hl).trans hb.psiLo, hb.psiHi.trans (Nat.cast_le.mpr hu),
        (Nat.cast_le.mpr hd).trans hb.defectLo, hb.defectHi.trans (Nat.cast_le.mpr he), by
        linarith only [hc, hb.thetaLo]⟩
  · intro x hx hy
    rw [← hn] at hy
    exact (not_lt_of_ge hx hy).elim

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
