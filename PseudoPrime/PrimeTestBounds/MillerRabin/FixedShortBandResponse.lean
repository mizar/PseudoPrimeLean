/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBandEquation

/-! # The response of two compact differential equations -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Combine the two solutions u and v into the auxiliary function
c v − d u. The parameters c and d are C and −CD in the unit band. -/
noncomputable def bandResponse (u v : ℝ → ℝ) (c d : ℝ) (x : ℝ) : ℝ :=
  c * v x + (-d) * u x

/-- The two equations force a double zero in the main transform.
The response transform uses the second solution without dividing by
the offset, so the identity also holds at the chosen root. -/
theorem band_response_transform {f u v : ℝ → ℝ} {ρ : ℝ} (hf : MeasureTheory.Integrable f)
    (h : BandEquation f u ρ) (j : BandEquation u v ρ) (c d t : ℝ) :
    let w := t ^ 2 - ρ
    let p := (splineAngularFourier v t).re
    (splineAngularFourier f t).re = w ^ 2 * p ∧
      (splineAngularFourier (bandResponse u v c d) t).re = (c + d * w) * p := by
  dsimp only
  unfold bandResponse
  rw [angular_linear j.integrals.1 h.integrals.1, h.transform hf, j.transform h.integrals.1]
  simp only [Complex.ofReal_neg, neg_mul, Complex.neg_re, Complex.add_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  constructor <;> ring

/-- On the unit band a bound on the normalized second solution gives
the required Taylor remainder, with zero remainder at the resonance. -/
private theorem band_remainder {w p b : ℝ} (hp : 0 ≤ p) (hb : |b - 1| ≤ w ^ 2 * p) :
    ∃ r : ℝ, b = 1 + w ^ 2 * r ∧ |r| ≤ p := by
  by_cases h : w = 0
  · rw [h, zero_pow (by decide : 2 ≠ 0), zero_mul, abs_nonpos_iff, sub_eq_zero] at hb
    exact
      ⟨0, by rw [hb, mul_zero, add_zero], by
        rw [abs_zero]; exact hp⟩
  refine ⟨(b - 1) / w ^ 2, ?_, ?_⟩
  · rw [mul_div_cancel₀ _ (pow_ne_zero 2 h)]
    ring
  rw [abs_div, abs_of_pos (sq_pos_of_ne_zero h), div_le_iff₀ (sq_pos_of_ne_zero h), mul_comm p]
  exact hb

/-- Construct both transforms from the two compact equations and a
single inner estimate for the second solution. Positivity of the
main spectrum and the response identity handle every outer frequency. -/
theorem band_response_spectrum {f u v : ℝ → ℝ} {ρ c d : ℝ} (hf : MeasureTheory.Integrable f)
    (h : BandEquation f u ρ) (j : BandEquation u v ρ) (hr : ρ ≤ 0.48) (hc : 0 ≤ c) (hc' : c ≤ 0.084)
    (hd : 0 ≤ d) (hd' : d ≤ 0.23) (hk : ∀ t, 0 ≤ (splineAngularFourier f t).re)
    (hi :
      ∀ t : ℝ,
        t ^ 2 < 1 →
          let w := t ^ 2 - ρ
          let p := (splineAngularFourier v t).re
          0 ≤ p ∧ |(c + d * w) * p - 1| ≤ w ^ 2 * p) :
    UnitBandSpectrum f (fun x ↦ f x - bandResponse u v c d x)
      (fun x ↦ f x + bandResponse u v c d x) := by
  have hb : MeasureTheory.Integrable (bandResponse u v c d) :=
    (j.integrals.1.const_mul c).add (h.integrals.1.const_mul (-d))
  refine ⟨ρ, c, d, hr, hc, hc', hd, hd', ?_⟩
  intro t
  obtain ⟨hf', hv⟩ := band_response_transform hf h j c d t
  refine ⟨(splineAngularFourier (bandResponse u v c d) t).re, ?_, ?_, ?_, ?_⟩
  · simpa only [one_mul, neg_one_mul, sub_eq_add_neg, Complex.ofReal_one, Complex.ofReal_neg,
      Complex.add_re, Complex.neg_re] using congrArg Complex.re (angular_linear hf hb 1 (-1) t)
  · simpa only [one_mul, Complex.ofReal_one, Complex.add_re] using
      congrArg Complex.re (angular_linear hf hb 1 1 t)
  · intro ht
    obtain ⟨hp, hm⟩ := hi t ht
    obtain ⟨r, he, hu⟩ := band_remainder hp hm
    exact ⟨_, r, hf', hv.trans he, hu⟩
  · intro _
    refine ⟨hk t, ?_⟩
    rw [hf', hv]
    ring

end PseudoPrime.PrimeTestBounds.MillerRabin
