/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBandPhase

/-! # A common rotation enclosure for all knots -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Cosine and sine divided by frequency at the common step.
Both fields use the same fixed integer scale as the root box. -/
structure BandPhase where
  cosine : Analysis.IntegerInterval
  ratio : Analysis.IntegerInterval

/-- Check the cosine by its square and the positive branch, and
the sine ratio by cross multiplication at the bracket endpoints. -/
def BandPhase.check (p : BandPhase) (l r : ℚ) : Bool :=
  let x := bandPhaseSum 8 l
  let y := bandPhaseSum 9 r
  let c := (p.cosine.lower : ℚ) / bandScale
  let d := (p.cosine.upper : ℚ) / bandScale
  let s := (p.ratio.lower : ℚ) / bandScale
  let t := (p.ratio.upper : ℚ) / bandScale
  decide
    (0 < l ∧
      r ≤ 1 ∧
      0 ≤ x ∧ 0 ≤ d ∧ 0 ≤ s ∧ 0 ≤ t ∧ c ^ 2 + y ^ 2 ≤ 1 ∧ 1 ≤ d ^ 2 + x ^ 2 ∧ s * r ≤ x ∧ y ≤ t * l)

/-- A checked rotation contains the two real coefficients for
every frequency in the closed bracket. -/
theorem BandPhase.bounds {p : BandPhase} {l r : ℚ} {a : ℝ} (h : p.check l r)
    (ha : a ∈ Set.Icc (l : ℝ) (r : ℝ)) :
    p.cosine.Contains bandScale (Real.cos (a / 100)) ∧
      p.ratio.Contains bandScale (Real.sin (a / 100) / a) := by
  unfold check at h
  obtain ⟨hl, hr, hx, hd, hs, ht, hc, he, hf, hg⟩ := of_decide_eq_true h
  obtain ⟨h₁, h₂⟩ := band_phase_sum hl hr ha
  have h0 : 0 < a := lt_of_lt_of_le (by exact_mod_cast hl) ha.1
  have h1 : a ≤ 1 := ha.2.trans (by exact_mod_cast hr)
  have hp : 0 < Real.cos (a / 100) := by
    apply Real.cos_pos_of_mem_Ioo
    constructor <;> linarith only [h0, h1, Real.pi_gt_three]
  have hx' : (0 : ℝ) ≤ bandPhaseSum 8 l := by exact_mod_cast hx
  have hpy := Real.sin_sq_add_cos_sq (a / 100)
  constructor
  · constructor
    · apply le_of_sq_le_sq _ hp.le
      have hc' : ((p.cosine.lower : ℝ) / bandScale) ^ 2 + (bandPhaseSum 9 r : ℝ) ^ 2 ≤ 1 := by
        exact_mod_cast hc
      linarith only [hc', hpy, pow_le_pow_left₀ (hx'.trans h₁) h₂ 2]
    · apply le_of_sq_le_sq _ (by exact_mod_cast hd)
      have he' : 1 ≤ ((p.cosine.upper : ℝ) / bandScale) ^ 2 + (bandPhaseSum 8 l : ℝ) ^ 2 := by
        exact_mod_cast he
      linarith only [he', hpy, pow_le_pow_left₀ hx' h₁ 2]
  · constructor
    · rw [le_div_iff₀ h0]
      exact
        (mul_le_mul_of_nonneg_left ha.2
              (by exact_mod_cast hs : 0 ≤ (p.ratio.lower : ℝ) / bandScale)).trans
          (le_trans (by exact_mod_cast hf) h₁)
    · rw [div_le_iff₀ h0]
      exact
        h₂.trans
          (le_trans (by exact_mod_cast hg) (mul_le_mul_of_nonneg_left ha.1 (by exact_mod_cast ht)))

end PseudoPrime.PrimeTestBounds.MillerRabin
