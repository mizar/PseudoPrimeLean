/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChebyshevPsiIntegrated194RH
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChebyshevPsiSimpleRH

/-! # Uniform correction for separate head and tail ψ comparisons -/

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- The split ψ comparison with cutoff correction `C`. Its main term
is shared with the integrated comparison, and the remainder retains the
smoothing, tail, and width contributions at their original scale. -/
@[expose]
public noncomputable def splitPsiLog (C : ℝ → ℝ) (L : ℝ) : ℝ :=
  let s := Real.exp (L / 2)
  let q := 5 * L / (6 * Real.pi)
  let δ := q / s
  let T := 2 / δ
  let a := L / 2 - Real.log (5 * L / 6)
  integratedPsiMain L + 317 / 10000 + 53 / 100 +
    (δ * (a ^ 2 / (4 * Real.pi) + 53 / 200 + (a + 1) / Real.pi) + (T + 2) * C T +
      Real.log (2 * Real.pi) / s +
      1 / (q * Real.exp L))

/-- A nonnegative cutoff correction on `T ≥ 4000` gives a uniform separation
between the split comparison and the elementary integrated comparison. -/
public theorem simple_le_split_sub {C : ℝ → ℝ} {L : ℝ} (hL : (97 / 5 : ℝ) ≤ L)
    (hC : ∀ T ≥ 4000, 0 ≤ C T) : simpleIntegratedPsiLog L ≤ splitPsiLog C L - 1393 / 2500 := by
  let s := Real.exp (L / 2)
  let q := 5 * L / (6 * Real.pi)
  let δ := q / s
  let T := 2 / δ
  let a := L / 2 - Real.log (5 * L / 6)
  obtain ⟨hq, _, _, _, hT⟩ := integrated_scale_conditions hL
  change 4000 ≤ T at hT
  have hs : 0 < s := Real.exp_pos _
  have hd : 0 ≤ δ := div_nonneg hq.le hs.le
  have hp : 0 < (2 : ℝ) * Real.pi := mul_pos (by norm_num only) Real.pi_pos
  have hπ : (1 : ℝ) ≤ 2 * Real.pi := by linarith only [Real.pi_gt_three]
  have hTA : (2 : ℝ) * Real.pi ≤ T := by linarith only [Real.pi_lt_four, hT]
  have ha : 0 ≤ a := by
    have h := Real.log_nonneg ((le_div_iff₀ hp).2 (by simpa only [one_mul] using hTA))
    rw [integrated_cutoff_log_arg hL,
      Real.log_div hs.ne' (show 5 * L / 6 ≠ 0 by linarith only [hL]), Real.log_exp] at h
    exact h
  have h₁ :=
    mul_nonneg hd
      (add_nonneg
        (add_nonneg
          (div_nonneg (sq_nonneg a) (mul_nonneg (by norm_num only : (0 : ℝ) ≤ 4) Real.pi_pos.le))
          (by norm_num only : (0 : ℝ) ≤ 53 / 200))
        (div_nonneg (add_nonneg ha zero_le_one) Real.pi_pos.le))
  have h₂ := mul_nonneg (show 0 ≤ T + 2 by linarith only [hT]) (hC T hT)
  have h₃ := div_nonneg (Real.log_nonneg hπ) hs.le
  have h₄ := one_div_nonneg.mpr (mul_nonneg hq.le (Real.exp_pos L).le)
  unfold simpleIntegratedPsiLog splitPsiLog
  exact
    le_of_sub_nonneg
      (by
        change
          0 ≤
            integratedPsiMain L + 317 / 10000 + 53 / 100 +
                (δ * (a ^ 2 / (4 * Real.pi) + 53 / 200 + (a + 1) / Real.pi) + (T + 2) * C T +
                  Real.log (2 * Real.pi) / s +
                  1 / (q * Real.exp L)) -
              1393 / 2500 -
              (integratedPsiMain L + 9 / 2000)
        linarith only [h₁, h₂, h₃, h₄])

/-- Under RH, the normalized ψ error admits the uniform correction
`1393/2500` against any split expression with nonnegative cutoff correction. -/
public theorem psi_error_le_split_sub (hRH : RiemannHypothesis) {x : ℝ} (hx : 0 < x)
    (hL : (97 / 5 : ℝ) ≤ Real.log x) {C : ℝ → ℝ} (hC : ∀ T ≥ 4000, 0 ≤ C T) :
    |Chebyshev.psi x - x| / Real.sqrt x ≤ splitPsiLog C (Real.log x) - 1393 / 2500 := by
  exact (psi_error_le_simple hRH hx hL).trans (simple_le_split_sub hL hC)

/-- The sharp RH tail correction beyond its logarithmic main term. -/
@[expose]
public noncomputable def sharpSplitTail (T : ℝ) : ℝ :=
  ((3 / 2 : ℝ) * Real.log T + 271 / 40) / T ^ 2 + 2 / (3 * T ^ 3)

/-- The BMOR tail correction beyond its logarithmic main term, viewed
as an explicit expression for the split comparison. -/
@[expose]
public noncomputable def bmorSplitTail (T : ℝ) : ℝ :=
  ((17 / 25 : ℝ) * Real.log T + 4081 / 500) / T ^ 2 + 125 / (72 * Real.pi * T ^ 3)

/-- At logarithmic argument at least `97/5`, both split formulas admit
the same uniform correction to the normalized ψ error under RH. -/
public theorem psi_error_le_sharp_bmor_sub (hRH : RiemannHypothesis) {x : ℝ} (hx : 0 < x)
    (hL : (97 / 5 : ℝ) ≤ Real.log x) :
    |Chebyshev.psi x - x| / Real.sqrt x ≤ splitPsiLog sharpSplitTail (Real.log x) - 1393 / 2500 ∧
      |Chebyshev.psi x - x| / Real.sqrt x ≤
        splitPsiLog bmorSplitTail (Real.log x) - 1393 / 2500 := by
  constructor <;> apply psi_error_le_split_sub hRH hx hL
  · intro T hT
    have h0 : 0 ≤ T := (by norm_num only : (0 : ℝ) ≤ 4000).trans hT
    have hl := Real.log_nonneg ((by norm_num only : (1 : ℝ) ≤ 4000).trans hT)
    unfold sharpSplitTail
    exact
      add_nonneg (div_nonneg (by linarith only [hl]) (sq_nonneg T))
        (div_nonneg (by norm_num only) (mul_nonneg (by norm_num only) (pow_nonneg h0 3)))
  · intro T hT
    have h0 : 0 ≤ T := (by norm_num only : (0 : ℝ) ≤ 4000).trans hT
    have hl := Real.log_nonneg ((by norm_num only : (1 : ℝ) ≤ 4000).trans hT)
    unfold bmorSplitTail
    exact
      add_nonneg (div_nonneg (by linarith only [hl]) (sq_nonneg T))
        (div_nonneg (by norm_num only)
          (mul_nonneg (mul_nonneg (by norm_num only) Real.pi_pos.le) (pow_nonneg h0 3)))

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
