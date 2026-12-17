/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBandTrack

/-! # Uniform approximation of the signed correction by its chords -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Linear interpolation of two adjacent samples with local
coordinate u. The same convention applies to the prime-power splits. -/
noncomputable def bandLine (x y u : ℝ) : ℝ :=
  (1 - u) * x + u * y

/-- Endpoint bounds propagate without loss through a convex combination. -/
theorem band_line_abs {x y u M : ℝ} (hx : |x| ≤ M) (hy : |y| ≤ M) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    |bandLine x y u| ≤ M := by
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul, abs_of_nonneg hu.1, abs_of_nonneg (sub_nonneg.mpr hu.2)]
  exact
    (add_le_add (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hu.2))
          (mul_le_mul_of_nonneg_left hy hu.1)).trans_eq
      (by ring)

/-- The signed correction on a hundredth cell differs from the
line through the two rounded samples by at most 0.0000016. The
curvature costs 1/640000 and each endpoint has error at most 10^(-8). -/
theorem BandTrack.chord {w : ShortRow} {a : ℝ} {z : ℤ} (h : BandTrack w a z 0) (hw : w.Valid)
    (hl : w.s * w.n = 1600) (ha : 0 < a) {k : ℕ} (hk : k < 1210) {u : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    let c := w.bandC (a ^ 2)
    let d := -2 * c * w.bandU (a ^ 2)
    let b := bandCorrection w.mainTest a c d
    |b ((k + u) / 100) - bandLine (bandSample z k) (bandSample z (k + 1)) u| ≤ 0.0000016 := by
  intro c d b
  obtain ⟨g, hg, hg'⟩ := band_derivatives (hw.band_main hl).1.1.2.1 ha.ne' c d
  have hle : (k : ℝ) / 100 ≤ (k + 1) / 100 := by linarith only
  have he :=
    band_chord hle hu (by norm_num only : (0 : ℝ) ≤ 1 / 8) hg hg' (h.2 k (Nat.zero_le _) hk)
  rw [show (1 - u) * (k / 100) + u * (((k : ℝ) + 1) / 100) = (k + u) / 100 by ring,
    show ((k : ℝ) + 1) / 100 - k / 100 = 1 / 100 by ring] at he
  have hs := band_line_abs (h.1 k (Nat.zero_le _) hk.le) (h.1 (k + 1) (Nat.zero_le _) hk) hu
  rw [Nat.cast_add, Nat.cast_one] at hs
  apply (abs_sub_le _ (bandLine (b (k / 100)) (b (((k : ℝ) + 1) / 100)) u) _).trans
  apply le_trans _ (show (1 / 8 : ℝ) * (1 / 100) ^ 2 / 8 + 1 / 10 ^ 8 ≤ 0.0000016 by norm_num only)
  apply add_le_add he
  unfold bandLine at hs ⊢
  rw [mul_sub, mul_sub] at hs
  exact
    le_trans
      (le_of_eq
        (congrArg abs
          (by
            dsimp only [b, d, c]; ring)))
      hs

end PseudoPrime.PrimeTestBounds.MillerRabin
