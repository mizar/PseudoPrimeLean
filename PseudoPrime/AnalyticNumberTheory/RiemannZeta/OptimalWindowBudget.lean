/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalWindow
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.PsiOptimalDensity

/-! # From the spectral and sieve estimates to the optimal psi bound -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Spectral estimate for the continuous window at the scale K.
This leaves 0.00001 of the total allowance for moving the center. -/
@[expose]
def WindowSpectral (x K : ℝ) : Prop :=
  ∀ σ : ℝ,
    σ = 1 ∨ σ = -1 →
      densityAverage (windowError x (Real.log x / (2 * Real.pi * K)) σ) ≤
        spectralMain (Real.log x) K + 0.00999 - gridSaving (Real.log x)

/-- At every log height at least 43 the displacement budget supplies
the missing room in the spectral allowance for both signs. -/
private theorem window_signed {x K a b E σ : ℝ} (hx : 0 < x) (hl : 43 ≤ Real.log x) (hk : 0.38 ≤ K)
    (hη : 1 / 4 ≤ a + b / Real.log x) (hs : σ = 1 ∨ σ = -1)
    (hc : BackwardSieve x (Real.log x / (2 * Real.pi * K)) (a + b / Real.log x) E)
    (hf : WindowSpectral x K) :
    σ * (Chebyshev.psi x - x) / Real.sqrt x ≤
      averagedBound (Real.log x) K a b E densityShift densityVariance densityMean densityNeg
        densityProb := by
  obtain ⟨ht, he⟩ := window_budget hx hl hk hη
  apply
    signed_window_le hx (by linarith only [hl]) (by linarith only [hk]) (by linarith only [hη]) hs
      ht (hc σ hs)
  dsimp only
  linarith only [hf σ hs, he]

/-- Choose the sign of the central error. This eliminates the displacement
and signed-sieve contributions from the hypotheses of the averaged formula. -/
theorem window_absolute {x K a b E : ℝ} (hx : 0 < x) (hl : 43 ≤ Real.log x) (hk : 0.38 ≤ K)
    (hη : 1 / 4 ≤ a + b / Real.log x)
    (hc : BackwardSieve x (Real.log x / (2 * Real.pi * K)) (a + b / Real.log x) E)
    (hf : WindowSpectral x K) :
    |Chebyshev.psi x - x| / Real.sqrt x ≤
      averagedBound (Real.log x) K a b E densityShift densityVariance densityMean densityNeg
        densityProb := by
  rcases le_total 0 (Chebyshev.psi x - x) with h | h
  · rw [abs_of_nonneg h]
    simpa only [one_mul] using window_signed hx hl hk hη (Or.inl rfl) hc hf
  · rw [abs_of_nonpos h]
    simpa only [neg_one_mul] using window_signed hx hl hk hη (Or.inr rfl) hc hf

/-- Under RH the sharp two-term bound follows for x ≥ 101 from the
first grid and the applicable backward sieve and spectral estimates.
No error estimate for moving the window remains as a hypothesis. -/
theorem psi_optimal_of_windows (hRH : RiemannHypothesis) {x : ℝ} (hx : 101 ≤ x) {g : Fin 3500 → ℝ}
    (hg : BandData g 21 200 6.612 1.25 15373000)
    (hm :
      43 ≤ Real.log x →
        Real.log x ≤ 280 →
        BackwardSieve x (Real.log x / (2 * Real.pi * 0.4)) (1 / 4 + 0.5 / Real.log x)
            (232 / Real.log x) ∧
          WindowSpectral x 0.4)
    (hh :
      280 ≤ Real.log x →
        BackwardSieve x (Real.log x / (2 * Real.pi * 0.38)) (2 / 7 + -9.5 / Real.log x) 0.4 ∧
          WindowSpectral x 0.38) :
    |Chebyshev.psi x - x| / Real.sqrt x ≤
      min (leeNosalPsiLog (Real.log x) - psiOptimalMargin)
        (sincLogBound psiSincOptimal (Real.log x)) := by
  have hp : 0 < x := by linarith only [hx]
  apply psi_optimal_of_density hRH hg hx
  · intro hl hu
    obtain ⟨hs, hf⟩ := hm hl hu
    exact
      window_absolute hp hl (by norm_num only)
        (le_add_of_nonneg_right (div_nonneg (by norm_num only) (by linarith only [hl]))) hs hf
  · intro hl
    obtain ⟨hs, hf⟩ := hh hl
    have he := div_le_div_of_nonneg_left (by norm_num only : (0 : ℝ) ≤ 9.5) (by norm_num only) hl
    exact
      window_absolute hp (by linarith only [hl]) (by norm_num only)
        (by
          rw [neg_div]; linarith only [he])
        hs hf

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
