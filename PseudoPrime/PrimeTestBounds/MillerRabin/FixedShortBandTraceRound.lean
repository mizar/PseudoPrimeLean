/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBandLine
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortSplit

/-! # Trace errors for rounded nonlinear test values -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem trace_move (X : ℝ) (p : ℕ) {f v : ℝ} (he : |f - v| ≤ 0.0000016) :
    directTrace 3 X p v ≤ directTrace 3 X p f + 0.000005 := by
  have h := direct_trace_add 3 X p v (f - v)
  rw [show v + (f - v) = f by ring] at h
  have hl : -0.000005 ≤ directTrace 3 X p (f - v) := by
    obtain ⟨h₁, h₂⟩ := abs_le.mp he
    unfold directTrace
    split
    · linarith only [h₁]
    exact le_min (by linarith only [h₁]) (by linarith only [h₂])
  linarith only [hl, h]

private theorem trace_half (X : ℝ) (p : ℕ) (x : ℝ) :
    directTrace 3 X p (x / 2) = directTrace 3 X p x / 2 := by
  rw [div_eq_inv_mul, direct_trace_scale _ _ _ (by norm_num only : 0 ≤ (2 : ℝ)⁻¹), div_eq_inv_mul]

/-- Chord interpolation and digit rounding cost at most five
millionths of the assigned total weight plus seven units for each
unit of split error. Halving permits signed knots of magnitude two. -/
theorem band_trace_round {X w u x y v z E f : ℝ} {p : ℕ} (hw : 0 ≤ w) (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (hv : |v| ≤ 2) (hz : |z| ≤ 2) (he : |x - w * (1 - u)| + |y - w * u| ≤ E)
    (hf : |f - bandLine v z u| ≤ 0.0000016) :
    x * directTrace 3 X p v + y * directTrace 3 X p z ≤
      w * directTrace 3 X p f + (7 * E + 0.000005 * (x + y)) := by
  have hhalf (a : ℝ) (ha : |a| ≤ 2) : |a / 2| ≤ 1 := by
    rw [abs_div, abs_of_pos (by norm_num only : (0 : ℝ) < 2),
      div_le_iff₀ (by norm_num only : (0 : ℝ) < 2), one_mul]
    exact ha
  have h :=
    direct_trace_round (p := p) (X := X) (by norm_num only : (1 : ℝ) ≤ 3) hw hu (hhalf v hv)
      (hhalf z hz) he
  rw [show (1 - u) * (v / 2) + u * (z / 2) = bandLine v z u / 2
      by
      unfold bandLine
      ring,
    trace_half, trace_half, trace_half] at h
  have h₁ := neg_le_abs (x - w * (1 - u))
  have h₂ := neg_le_abs (y - w * u)
  have h₃ := mul_le_mul_of_nonneg_left (trace_move X p hf) hw
  linarith only [h, he, h₁, h₂, h₃, abs_nonneg (x - w * (1 - u)), abs_nonneg (y - w * u)]

end PseudoPrime.PrimeTestBounds.MillerRabin
