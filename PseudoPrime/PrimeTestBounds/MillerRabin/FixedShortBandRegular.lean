/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBandRoot

/-! # Decay and regularity of compact band solutions -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- A compact even source with quadratic Fourier decay. The support
radius fixes the endpoint of the prime-power sum. The constant only
ensures convergence and need not be evaluated numerically. -/
def BandRegular (f : ℝ → ℝ) (R : ℝ) : Prop :=
  BandSource f R ∧ ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, ‖splineAngularFourier f t‖ ≤ K / (1 / 4 + t ^ 2)

private theorem band_l1 (f : ℝ → ℝ) (t : ℝ) : ‖splineAngularFourier f t‖ ≤ ∫ x, |f x| := by
  simpa only [splineAngularFourier, Complex.norm_real, Real.norm_eq_abs] using
    Real.norm_fourier_le_integral_norm (fun x ↦ (f x : ℂ)) (t / (2 * Real.pi))

/-- The equation controls the transform times the distance to the
root. Add a constant multiple of the L1 estimate to obtain a uniform
bound, even for frequencies arbitrarily close to the root. -/
theorem BandSource.regular_solve {f : ℝ → ℝ} {R a : ℝ} (h : BandSource f R) (ha : a ≠ 0)
    (hz : bandMoment f Real.cos a R 0 = 0) : BandRegular (bandSolve f a R) R := by
  let u := bandSolve f a R
  have hp : 0 ≤ 1 / 4 + a ^ 2 := add_nonneg (by norm_num only) (sq_nonneg _)
  refine
    ⟨h.solve ha hz, (∫ x, |f x|) + (1 / 4 + a ^ 2) * (∫ x, |u x|),
      add_nonneg (MeasureTheory.integral_nonneg fun _ ↦ abs_nonneg _)
        (mul_nonneg hp (MeasureTheory.integral_nonneg fun _ ↦ abs_nonneg _)),
      ?_⟩
  intro t
  have h1 := band_l1 f t
  rw [(h.equation ha hz).transform h.integrable, norm_mul, norm_neg, Complex.norm_real,
    Real.norm_eq_abs] at h1
  have h2 :=
    (mul_le_mul_of_nonneg_right (le_abs_self (t ^ 2 - a ^ 2))
          (norm_nonneg (splineAngularFourier u t))).trans
      h1
  rw [le_div_iff₀ (by positivity)]
  linarith only [h2, mul_le_mul_of_nonneg_left (band_l1 u t) hp]

/-- Real linear combinations preserve support, evenness and decay.
This covers both signs of the auxiliary correction. -/
theorem BandRegular.linear {f g : ℝ → ℝ} {R : ℝ} (h : BandRegular f R) (j : BandRegular g R)
    (a b : ℝ) : BandRegular (fun x ↦ a * f x + b * g x) R := by
  obtain ⟨hf, A, hA, ha⟩ := h
  obtain ⟨hg, B, hB, hb⟩ := j
  refine
    ⟨⟨hf.1, (hf.2.1.const_mul a).add (hg.2.1.const_mul b), ?_, ?_⟩, |a| * A + |b| * B,
      add_nonneg (mul_nonneg (abs_nonneg _) hA) (mul_nonneg (abs_nonneg _) hB), ?_⟩
  · intro x
    simp only [hf.2.2.1 x, hg.2.2.1 x]
  · intro x hx
    simp only [hf.2.2.2 x hx, hg.2.2.2 x hx, mul_zero, mul_zero, add_zero]
  intro t
  rw [angular_linear hf.integrable hg.integrable]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    add_div, mul_div_assoc, mul_div_assoc]
  exact
    add_le_add (mul_le_mul_of_nonneg_left (ha t) (abs_nonneg _))
      (mul_le_mul_of_nonneg_left (hb t) (abs_nonneg _))

/-- Once support and decay are known, the explicit formula requires
only the numerical comparison at the support cutoff. -/
theorem BandRegular.test {f : ℝ → ℝ} {R L X A : ℝ} (h : BandRegular f R)
    (hm : 2 * L * f 0 + 3 * compactEvenGamma f - signedPairMass f X (⌊Real.exp R⌋₊ + 1) ≤ A) :
    BandTest f L X A := by
  obtain ⟨hf, K, hk, hd⟩ := h
  refine ⟨hf.2.2.1, hf.2.1, hf.compact, R, K, _, hf.2.2.2, ?_, hk, hd, hm⟩
  intro n hn
  have hn' := Nat.lt_of_succ_le hn
  have hp : (0 : ℝ) < n := Nat.cast_pos.mpr ((Nat.zero_le _).trans_lt hn')
  exact
    hf.2.2.2 _ (((Real.lt_log_iff_exp_lt hp).mpr (Nat.lt_of_floor_lt hn')).trans_le (le_abs_self _))

end PseudoPrime.PrimeTestBounds.MillerRabin
