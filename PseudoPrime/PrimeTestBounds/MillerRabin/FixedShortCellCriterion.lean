/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortSmoothTable
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLowBound
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortTestCells
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortTestCells

/-! # From numerical cells to the corrected criterion -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Two certified rows at cutoff m cover an ordinary interval. The
single comparison uses the small-level budget and the triple comparison
also handles all sufficiently large local indices. -/
theorem LowInterval.of_rows {a b : ℝ} {m : ℕ} {u v : ShortRow} (ha : 0 < a)
    (hx : (m : ℝ) ≤ fixedShortCutoff a) (h1 : u.LowBound 1 m ((b + Real.log 3) / 2))
    (h3 : v.LowBound 3 m (2 * b)) : LowInterval a b := by
  exact LowInterval.regular ha hx (h1.single (b := 3)) h3.triple

/-- The two exceptional intervals allow index four for the smaller
level. Combine the single and family tests with the uniform band witness. -/
theorem LowInterval.of_band_rows {a b : ℝ} {m : ℕ} {u v : ShortRow} (ha : 0 < a)
    (hx : (m : ℝ) ≤ fixedShortCutoff a) (h1 : u.LowBound 1 m ((b + Real.log 4) / 2))
    (h4 : v.LowBound 4 m (4 * (2 * b / 3)))
    (hw :
      ∀ n : ℕ,
        1 < n →
          Odd n →
          a ≤ Real.log n →
          Real.log n ≤ b →
          UniformKorseltTriple n → HasRejectingPrime n (fixedShortCutoff (Real.log n))) :
    LowInterval a b := by
  refine LowInterval.band ha hx (h1.single (b := 4)) ?_ hw
  apply ShortRow.LowBound.family (a := v)
  simpa only [Nat.cast_ofNat] using h4

/-- A low cell covering the input needs no external smooth count or
factorization hypotheses. The 87 windows give the smooth supply, and
the index dichotomy selects the required character comparison. -/
theorem LowInterval.witness {n : ℕ} {a b : ℝ} (h : LowInterval a b) (hn : 1 < n) (ho : Odd n)
    (hc : ¬n.Prime) (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis)
    (hl : 24.5 ≤ Real.log n) (hh : Real.log n ≤ 645.606) (ha : a ≤ Real.log n)
    (hb : Real.log n ≤ b) : HasRejectingPrime n (fixedShortCutoff (Real.log n)) := by
  have hs := fixedShort_smooth hl hh
  rcases h n hn ho ha hb with ⟨h1, h3⟩ | ⟨h1, h4, hu⟩
  · exact fixedShort_low_regular hn ho hc hl (fixedShort_ge_96 hl) hg hs h1 h3
  exact fixedShort_low_tests hn ho hc hl (fixedShort_ge_96 hl) hg hs (by decide : 0 < 4) h1 h4 hu

/-- For odd n above one, the low cell cover and two intermediate signed
mass bounds imply the corrected criterion under GRH. The low cover may
extend past the transition to the existing high estimates. -/
theorem fixedShort_criterion_of_cells {n : ℕ} (hn : 1 < n) (ho : Odd n)
    (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) {b : ℝ} (hb : 645.606 ≤ b)
    (low : LowInterval 24.5 b)
    (mid :
      727.75 ≤ Real.log n →
        Real.log n ≤ 6000 → SignedMassAbove (Real.log n) (fixedShortCutoff (Real.log n)))
    (late :
      8000 ≤ Real.log n →
        Real.log n ≤ 11000 → SignedMassAbove (Real.log n) (fixedShortCutoff (Real.log n))) :
    (∀ p : ℕ,
        p.Prime →
          (p : ℝ) ≤ fixedShortCutoff (Real.log n) →
          PrimeTest.StrongMillerRabinPass n (p : ZMod n)) ↔
      n.Prime := by
  exact
    fixedShort_criterion_of_tests hn ho hg fixedShort_smooth
      (fun ha hh ↦ low n hn ho ha (hh.trans hb)) mid late

end PseudoPrime.PrimeTestBounds.MillerRabin
