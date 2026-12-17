/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBandSample

/-! # Check all correction samples and interpolation cells -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Check n consecutive cells and their n+1 knots. The final knot
is 1210, so its state comes from the remaining 390 backward steps. -/
def BandBox.track (p : BandBox) (w : ShortRow) (q : BandPhase) (z : ℤ) (k : ℕ) : ℕ → Bool
  | 0 => p.sampleCheck w z k (w.bandRun p.root q k 390)
  | n + 1 =>
    let b := w.bandRun p.root q (k + 1) (n + 390)
    p.sampleCheck w z k (w.bandStep p.root q k b) && p.curved w k b && p.track w q z (k + 1) n

/-- The continuous correction lies close to the supplied samples at
all knots from k through 1210. Its curvature is bounded throughout
each intervening cell, which permits interpolation at logarithms. -/
def BandTrack (w : ShortRow) (a : ℝ) (z : ℤ) (k : ℕ) : Prop :=
  let c := w.bandC (a ^ 2)
  let d := -2 * c * w.bandU (a ^ 2)
  (∀ i : ℕ,
      k ≤ i →
        i ≤ 1210 → |bandCorrection w.mainTest a c d (i / 100) - bandSample z i| ≤ 1 / 10 ^ 8) ∧
    (∀ i : ℕ,
      k ≤ i →
        i < 1210 →
        ∀ t ∈ Set.Icc ((i : ℝ) / 100) (((i : ℝ) + 1) / 100),
          |bandCurvature w.mainTest a c d t| ≤ 1 / 8)

/-- Induct backwards over the verified suffix. The same right state
certifies both the entire cell and the next sampled left endpoint. -/
theorem BandBox.Valid.track_range {p : BandBox} {w : ShortRow} {a : ℝ} {z : ℤ}
    (hp : p.Valid w (a ^ 2)) (hw : w.Valid) (hl : w.s * w.n = 1600) (ha : 0 < a) (ha' : a ≤ 1)
    {q : BandPhase} (hc : q.cosine.Contains bandScale (Real.cos (a / 100)))
    (hs : q.ratio.Contains bandScale (Real.sin (a / 100) / a)) (k n : ℕ) (hn : k + n = 1210)
    (h : p.track w q z k n) : BandTrack w a z k := by
  induction n generalizing k with
  | zero =>
    rw [Nat.add_zero] at hn
    subst k
    rw [BandBox.track] at h
    constructor
    · intro i hi hj
      rw [le_antisymm hj hi]
      exact hp.sample ha (hw.band_run hl ha.ne' hp.1 hc hs 1210 390 rfl) h
    · intro i hi hj
      exact False.elim (not_lt_of_ge hi hj)
  | succ n
    ih =>
    have he : k + 1 + n = 1210 := by
      rw [Nat.add_right_comm, Nat.add_assoc]; exact hn
    have hk : k < 1600 := ((Nat.le_add_right (k + 1) n).trans he.le).trans (by decide)
    have hr : k + 1 + (n + 390) = 1600 := by rw [← Nat.add_assoc, he]
    have hb := hw.band_run hl ha.ne' hp.1 hc hs _ _ hr
    simp only [BandBox.track, Bool.and_eq_true] at h
    obtain ⟨ht, hu⟩ := ih (k + 1) he h.2
    constructor
    · intro i hi hj
      rcases hi.eq_or_lt with rfl | hi'
      · exact hp.sample ha (hw.band_step_covers hl ha.ne' hp.1 hc hs hk hb) h.1.1
      exact ht i hi' hj
    · intro i hi hj
      rcases hi.eq_or_lt with rfl | hi'
      · exact fun _ hx ↦ hp.curvature hw hl ha ha' hk hb h.1.2 hx
      exact hu i hi' hj

/-- A single integer check establishes the full interpolation data
for every real frequency in the selected bracket. -/
theorem BandBox.Valid.track_all {p : BandBox} {w : ShortRow} {a : ℝ} {z : ℤ}
    (hp : p.Valid w (a ^ 2)) (hw : w.Valid) (hl : w.s * w.n = 1600) {q : BandPhase} {l r : ℚ}
    (hq : q.check l r) (ha : a ∈ Set.Icc (l : ℝ) (r : ℝ)) (h : p.track w q z 0 1210) :
    BandTrack w a z 0 := by
  obtain ⟨hc, hs⟩ := BandPhase.bounds hq ha
  have hl' : 0 < l := (of_decide_eq_true hq).1
  have hr' : r ≤ 1 := (of_decide_eq_true hq).2.1
  have h0 : 0 < a := lt_of_lt_of_le (by exact_mod_cast hl') ha.1
  have h1 : a ≤ 1 := ha.2.trans (by exact_mod_cast hr')
  exact hp.track_range hw hl h0 h1 hc hs 0 1210 rfl h

end PseudoPrime.PrimeTestBounds.MillerRabin
