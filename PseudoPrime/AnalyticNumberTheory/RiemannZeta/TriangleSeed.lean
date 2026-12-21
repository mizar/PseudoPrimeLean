/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.TriangleRecurrence
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.TriangleEndpoints

/-! # Certified integer seeds for the sine columns -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Integer starts for the sine recurrence. Clip the rounded cosine
to the closed unit interval to guarantee stability. -/
def triangleSeed (r : ℚ) : ℤ × ℤ :=
  let z := Analysis.rationalPhaseTaylor (r / 512) 28
  (max (-(10 ^ 24)) (min (10 ^ 24) ⌊z.1 * 10 ^ 24⌋), ⌊(2 * z.2 / r) * 10 ^ 24⌋)

/-- Floor rounding on the 24-place grid loses at most one unit. -/
private theorem seed_floor (q : ℚ) :
    |(⌊q * (10 : ℚ) ^ 24⌋ : ℤ) / (10 ^ 24 : ℝ) - (q : ℝ)| ≤ 1 / 10 ^ 24 := by
  have h1 := (Rat.cast_le (K := ℝ)).mpr (Int.floor_le (q * 10 ^ 24))
  have h2 := (Rat.cast_lt (K := ℝ)).mpr (Int.lt_floor_add_one (q * 10 ^ 24))
  simp only [Rat.cast_intCast, Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_add,
    Rat.cast_one] at h1 h2
  have hg : (0 : ℝ) < 10 ^ 24 := by norm_num only
  rw [div_sub' hg.ne', abs_div, abs_of_pos hg, div_le_div_iff_of_pos_right hg]
  apply abs_le.mpr
  constructor <;> linarith only [h1, h2]

/-- Clipping to [-1,1] never increases the distance to a true cosine. -/
private theorem seed_clip (n : ℤ) {c : ℝ} (hc : |c| ≤ 1)
    (he : |(n : ℝ) / 10 ^ 24 - c| ≤ 1 / 10 ^ 23) :
    let x : ℤ := max (-(10 ^ 24)) (min (10 ^ 24) n)
    |(x : ℝ) / 10 ^ 24| ≤ 1 ∧ |(x : ℝ) / 10 ^ 24 - c| ≤ 1 / 10 ^ 23 := by
  dsimp only
  rw [Int.cast_max, Int.cast_min, Int.cast_neg, Int.cast_pow, Int.cast_ofNat]
  rcases le_total (n : ℝ) (10 ^ 24) with h | h
  · rw [min_eq_right h]
    rcases le_total (n : ℝ) (-(10 ^ 24)) with h' | h'
    · rw [max_eq_left h']
      constructor <;> apply abs_le.mpr <;> constructor <;>
        linarith only [h', (abs_le.mp he).1, (abs_le.mp hc).1]
    · rw [max_eq_right h']
      exact ⟨abs_le.mpr ⟨by linarith only [h'], by linarith only [h]⟩, he⟩
  · rw [min_eq_left h, max_eq_right (by norm_num only : -(10 ^ 24 : ℝ) ≤ 10 ^ 24)]
    constructor <;> apply abs_le.mpr <;> constructor <;>
      linarith only [h, (abs_le.mp he).2, (abs_le.mp hc).2]

/-- The Taylor polynomial at a single mesh step approximates both
coordinates with absolute error at most 10⁻²⁴. -/
private theorem seed_taylor {r : ℚ} (hl : (14 : ℝ) ≤ r) (hu : (r : ℝ) ≤ 550) :
    let z := Analysis.rationalPhaseTaylor (r / 512) 28
    |(z.1 : ℝ) - Real.cos (r / 512 : ℝ)| ≤ 1 / 10 ^ 24 ∧
      |(z.2 : ℝ) - Real.sin (r / 512 : ℝ)| ≤ 1 / 10 ^ 24 := by
  have hv : |((r / 512 : ℚ) : ℝ)| ≤ 11 / 10 := by
    rw [Rat.cast_div, Rat.cast_ofNat]
    exact abs_le.mpr ⟨by linarith only [hl], by linarith only [hu]⟩
  have h :=
    Analysis.norm_phaseTaylor_error (r / 512) 28
      (by
        norm_num only
        linarith only [hv])
  have hp := pow_le_pow_left₀ (abs_nonneg _) hv 28
  have hb :=
    h.trans
      (show |((r / 512 : ℚ) : ℝ)| ^ 28 / (Nat.factorial 28 : ℝ) * 2 ≤ 1 / 10 ^ 24 by
        norm_num only [Nat.factorial]; linarith only [hp])
  rw [← Complex.ofReal_ratCast, Rat.cast_div, Rat.cast_ofNat, mul_comm Complex.I,
    norm_sub_rev] at hb
  have hr := (Complex.abs_re_le_norm _).trans hb
  have hi := (Complex.abs_im_le_norm _).trans hb
  rw [Complex.sub_re, Complex.exp_ofReal_mul_I_re] at hr
  rw [Complex.sub_im, Complex.exp_ofReal_mul_I_im] at hi
  exact ⟨hr, hi⟩

/-- The rational seed at each of the 300 centers meets all stability
and local error conditions of the integer recurrence. -/
theorem triangle_seed_sound (i : Fin 300) :
    SineStart (triangleCenter i) (triangleSeed (triangleCenter i)) := by
  let r := triangleCenter i
  let z := Analysis.rationalPhaseTaylor (r / 512) 28
  have hl : (14 : ℝ) ≤ r := by exact_mod_cast (centers_range i).1.le
  have hu : (r : ℝ) ≤ 550 := by exact_mod_cast (centers_range i).2.le
  have ht := seed_taylor hl hu
  have h1 :=
    seed_clip ⌊z.1 * 10 ^ 24⌋ (Real.abs_cos_le_one (r / 512 : ℝ))
      ((abs_sub_le _ _ _).trans ((add_le_add (seed_floor z.1) ht.1).trans (by norm_num only)))
  refine ⟨h1.1, h1.2, ?_⟩
  have he : |((2 * z.2 / r : ℚ) : ℝ) - sineColumn r 1| ≤ 1 / 10 ^ 24 := by
    have hp : 0 < (r : ℝ) := by linarith only [hl]
    rw [Rat.cast_div, Rat.cast_mul, Rat.cast_ofNat, sineColumn, Nat.cast_one, ← div_eq_mul_one_div,
      ← sub_div, ← mul_sub, abs_div, abs_of_pos hp, abs_mul, abs_of_pos two_pos, div_le_iff₀ hp]
    change 2 * |(z.2 : ℝ) - Real.sin (r / 512 : ℝ)| ≤ _
    have hs : |(z.2 : ℝ) - Real.sin (r / 512 : ℝ)| ≤ 1 / 10 ^ 24 := ht.2
    linarith only [hl, hs]
  exact
    (abs_sub_le _ _ _).trans ((add_le_add (seed_floor (2 * z.2 / r)) he).trans (by norm_num only))

/-- The remaining grid check is a statement solely about integer
arithmetic. Every initial pair is computed at a rational center. -/
def TriangleIntegerGrid : Prop :=
  SineStateGrid (fun i ↦ triangleSeed (triangleCenter i))

/-- Both residual computations are exact. Under RH, their success
implies the new minimum for every real x at least 101. -/
theorem psi_6649_of_integer_grid (hRH : RiemannHypothesis) {x : ℝ} (hx : 101 ≤ x)
    (hz : ∀ i, triangleCheck (triangleCenter i) = true) (hg : TriangleIntegerGrid) :
    |Chebyshev.psi x - x| / Real.sqrt x ≤
      min (leeNosalPsiLog (Real.log x) - psiOptimalMargin) (sincLogBound 6.649 (Real.log x)) := by
  exact psi_6649_of_states hRH hx hz triangle_seed_sound hg

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
