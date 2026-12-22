/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.TriangleMode
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.TriangleTail
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.TriangleMiddle
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.PsiOptimalMargin

/-! # Triangular log moments and reduction of the signed window -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- The proposed minimum with coefficient 6.649 strictly improves the original
sinc estimate on x ≥ 101, by comparison with the intermediate 7.8 bound. -/
theorem psi_6649_lt_sinc {x : ℝ} (hx : 101 ≤ x) :
    min (leeNosalPsiLog (Real.log x) - psiOptimalMargin) (sincLogBound 6.649 (Real.log x)) <
      min (leeNosalPsiLog (Real.log x) - 299 / 10000) (sincLogBound (81 / 10) (Real.log x)) := by
  apply lt_of_le_of_lt _ (psi_78_lt_sinc hx)
  apply min_le_min le_rfl
  unfold sincLogBound
  exact
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith only) (Real.log_nonneg (by linarith only [hx])))
      (mul_pos (by norm_num only) Real.pi_pos).le

/-- The triangular cutoff has integrable first and second log moments,
bounded above by 1.711829 and 4.0448. Combine the five certified midpoint
blocks with the analytic origin and oscillatory tail estimates. -/
theorem triangle_log_moments : TriangleLogMoments := by
  exact triangle_moments_of_middle triangle_middle

/-- The one-sided explicit formula with arbitrary distinct positive ordinates
retained in the signed sum. Choose the side from the sign of the psi error.
No assumption about a particular phase bound is included in this estimate. -/
@[expose]
def TriangleWindow (x : ℝ) : Prop :=
  ∀ t : ℝ,
    10 ≤ t →
      t + 2 ≤ Real.log x →
        let a := triangleScale (Real.log x) t
        a ≤ 0.0066 →
          Summable (triangleZeroWeight a) →
          ∀ (n : ℕ) (g : Fin n → ℝ),
            StrictMono g →
              (∀ i, 0 < g i) →
              (∀ i, riemannZeta (((1 / 2 : ℝ) : ℂ) + (g i : ℂ) * Complex.I) = 0) →
              ∃ b : ℝ,
                |b| = a ∧
                  |Chebyshev.psi x - x| / Real.sqrt x ≤ triangleWindowCost g (Real.log x) t b

/-- The triangular average estimate before selecting any zeros. The
side may depend on the sign of the psi error. -/
@[expose]
def TriangleRawWindow (x : ℝ) : Prop :=
  ∀ t : ℝ,
    10 ≤ t →
      t + 2 ≤ Real.log x →
        let a := triangleScale (Real.log x) t
        a ≤ 0.0066 →
          Summable (triangleZeroWeight a) →
          ∃ b : ℝ,
            |b| = a ∧
              |Chebyshev.psi x - x| / Real.sqrt x ≤
                t / (2 * Real.pi) * Real.exp (2 * a / 3) +
                  Real.exp (a / 6) * |∑' ρ, triangleSigned (Real.log x) b ρ| +
                  2 / Real.exp (Real.log x / 2)

/-- Under RH, extract any increasing list of positive ordinates from
the full signed average, preserving the side used for the psi bound. -/
theorem triangle_window_of_raw (hRH : RiemannHypothesis) {x : ℝ} (hw : TriangleRawWindow x) :
    TriangleWindow x := by
  intro t ht hl a ha hs n g hm hp hz
  obtain ⟨b, hb, he⟩ := hw t ht hl ha hs
  have h := triangle_signed_le hRH hm hp hz (Real.log x) b (hb.symm ▸ hs)
  rw [hb] at h
  refine ⟨b, hb, he.trans ?_⟩
  exact add_le_add_left (add_le_add_right (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le) _) _

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
