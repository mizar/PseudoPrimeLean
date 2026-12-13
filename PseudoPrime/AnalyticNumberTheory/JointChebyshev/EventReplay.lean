/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighKernel
import all PseudoPrime.AnalyticNumberTheory.JointChebyshev.PrimeTicks

/-! # Grouped logarithm corrections for the joint Chebyshev scan -/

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

/-- Check each original cell and weaken the final enclosure to the recorded endpoint.
The cross sum checks the lower bound on theta without truncated subtraction. -/
public def groupCells (next : ℕ → ℕ → ℕ) (marker extra : ℕ → ℕ) (a : ℕ) (t : Edge) : ℕ → Edge → Bool
  | 0, s =>
    decide
      (s.n = t.n ∧
        t.psiLo ≤ s.psiLo ∧
        s.psiHi ≤ t.psiHi ∧
        t.powerLo ≤ s.powerLo ∧ s.powerHi ≤ t.powerHi ∧ t.psiLo + s.powerLo ≤ s.psiLo + t.powerLo)
  | count + 1, s =>
    let len := extra s.n + 1
    if a ≤ s.n ∧ s.n + len ≤ t.n ∧ 1 ≤ s.n then
      let f := advance entranceTicks s (marker s.n)
      let u := groupWalk next marker len s ⟨0, 0, 0, 0, 0⟩
      if cellCheck s.n u.n 4 5 f.psiLo (f.psiLo - f.powerLo) u.psiHi u.powerHi then
        groupCells next marker extra a t count u
      else false
    else false

/-- A successful grouped replay proves the estimates throughout all its cells.
Check the left endpoint separately and use the settled state at the other end.
The final state comparison allows tighter rounding without changing the next batch. -/
public theorem group_cells_sound {a : ℕ} {t : Edge} {next : ℕ → ℕ → ℕ} {marker extra : ℕ → ℕ}
    (lo : 3500 ≤ a)
    (hgap : ∀ x k, a ≤ x → x + k ≤ t.n → ∀ i < min (next x k) k, ¬IsPrimePow (x + i))
    (hm : ∀ x, a ≤ x → x < t.n → Marker x (marker x)) (count : ℕ) {s : Edge}
    (hc : groupCells next marker extra a t count s = true) : Segment Valid highEstimate s t := by
  induction count generalizing s with
  | zero => exact weaken_edge (of_decide_eq_true hc)
  | succ count ih =>
    rw [groupCells] at hc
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
        have hz :=
          cellCheck_sound hf hu.2 (by decide : 0 < 5)
            (by norm_num only [Nat.cast_ofNat] : ((4 : ℕ) : ℝ) / ((5 : ℕ) : ℝ) ≤ 2)
            (by exact_mod_cast hn) hl hh hg
        have h := lo.trans ha
        have ht := hz.2 ((by decide : 2657 ≤ 3500).trans h) (by norm_num only [Nat.cast_ofNat])
        rw [thetaBand, ite_eq_right (Nat.not_lt_of_ge ((by decide : 3100 ≤ 3500).trans h)),
          ite_eq_right (Nat.not_lt_of_ge h)] at ht
        exact ⟨by simpa only [Nat.cast_ofNat] using hz.1, by simpa only [Nat.cast_ofNat] using ht⟩
      next => contradiction
    next => contradiction

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
