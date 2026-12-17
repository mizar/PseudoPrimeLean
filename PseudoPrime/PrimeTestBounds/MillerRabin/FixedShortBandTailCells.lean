/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBandSmall
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBandTailMass

/-! # Certified tail on the final 390 cells -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Check the last n+1 cells. Each right endpoint is enclosed by
the suffix of the same backward recurrence used at the origin. -/
def BandBox.tailCheck (p : BandBox) (w : ShortRow) (q : BandPhase) (k : ℕ) : ℕ → Bool
  | 0 => p.small w k bandEnd
  | n + 1 => p.small w k (w.bandRun p.root q (k + 1) (n + 1)) &&
      p.tailCheck w q (k + 1) n

/-- Every point in the closed suffix belongs to a checked cell.
At the final right endpoint the exact state is zero. -/
theorem BandBox.Valid.tail_cells {p : BandBox} {w : ShortRow} {a : ℝ}
    (hp : p.Valid w (a ^ 2)) (hw : w.Valid) (hl : w.s * w.n = 1600)
    (ha : 0 < a) (ha' : a ≤ 1) {q : BandPhase}
    (hc : q.cosine.Contains bandScale (Real.cos (a / 100)))
    (hs : q.ratio.Contains bandScale (Real.sin (a / 100) / a))
    (k n : ℕ) (hn : k + (n + 1) = 1600) (h : p.tailCheck w q k n)
    {t : ℝ} (ht : t ∈ Set.Icc ((k : ℝ) / 100) 16) :
    let c := w.bandC (a ^ 2)
    let d := -2 * c * w.bandU (a ^ 2)
    |w.mainTest t| + |bandCorrection w.mainTest a c d t| ≤ 4 / 10 ^ 8 := by
  induction n generalizing k with
  | zero =>
    have hk : k = 1599 := Nat.succ.inj hn
    subst k
    have hz := hw.band_run hl ha.ne' hp.1 hc hs 1600 0 rfl
    rw [ShortRow.bandRun] at hz
    rw [BandBox.tailCheck] at h
    exact hp.small_bound hw hl ha ha' (k := 1599) (by decide) hz h
      ⟨ht.1, ht.2.trans (by norm_num only)⟩
  | succ n ih =>
    have hk : k < 1600 := hn ▸ Nat.lt_add_of_pos_right (Nat.succ_pos _)
    have he : k + 1 + (n + 1) = 1600 := by
      rw [Nat.add_right_comm, Nat.add_assoc]
      exact hn
    simp only [BandBox.tailCheck, Bool.and_eq_true] at h
    rcases le_total t (((k : ℝ) + 1) / 100) with ht' | ht'
    · exact hp.small_bound hw hl ha ha' hk (hw.band_run hl ha.ne' hp.1 hc hs _ _ he)
        h.1 ⟨ht.1, ht'⟩
    exact ih (k + 1) he h.2 ⟨by rw [Nat.cast_add, Nat.cast_one]; exact ht', ht.2⟩

/-- The two signs share the same smallness certificate on [12.1,16]. -/
def BandTailBound (w : ShortRow) (a : ℝ) : Prop :=
  let c := w.bandC (a ^ 2)
  let d := -2 * c * w.bandU (a ^ 2)
  ∀ t ∈ Set.Icc (12.1 : ℝ) 16,
    |w.mainTest t| + |bandCorrection w.mainTest a c d t| ≤ 4 / 10 ^ 8

/-- Convert the 390 checks to the uniform bound used for the
von Mangoldt tail, valid for every root in the bracket. -/
theorem BandBox.Valid.tail_bound {p : BandBox} {w : ShortRow} {a : ℝ}
    (hp : p.Valid w (a ^ 2)) (hw : w.Valid) (hl : w.s * w.n = 1600)
    {q : BandPhase} {l r : ℚ} (hq : q.check l r) (ha : a ∈ Set.Icc (l : ℝ) (r : ℝ))
    (h : p.tailCheck w q 1210 389) : BandTailBound w a := by
  obtain ⟨hc, hs⟩ := BandPhase.bounds hq ha
  have hl' : 0 < l := (of_decide_eq_true hq).1
  have hr' : r ≤ 1 := (of_decide_eq_true hq).2.1
  have h0 : 0 < a := lt_of_lt_of_le (by exact_mod_cast hl') ha.1
  have h1 : a ≤ 1 := ha.2.trans (by exact_mod_cast hr')
  intro t ht
  exact hp.tail_cells hw hl h0 h1 hc hs 1210 389 rfl h
    ⟨le_trans (by norm_num only) ht.1, ht.2⟩

end PseudoPrime.PrimeTestBounds.MillerRabin
