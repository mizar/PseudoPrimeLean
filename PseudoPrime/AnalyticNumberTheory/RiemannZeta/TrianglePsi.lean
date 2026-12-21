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
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.SincPsiScale
import PseudoPrime.AnalyticNumberTheory.Arithmetic.ChebyshevSqrt81Million
import PseudoPrime.Analysis.LogTaylorBounds

/-! # Finite interval and reduction for the 6.649 bound -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- From 101 to one million, the tangent to log at 4 places the
6.649 bound above the unconditional normalized error certificate. -/
theorem psi_6649_million {x : ℝ} (hx : 101 ≤ x) (hu : x ≤ 1000000) :
    |Chebyshev.psi x - x| / Real.sqrt x ≤ sincLogBound 6.649 (Real.log x) := by
  have ha :=
    Analysis.rationalLogIntervalCheck_sound (N := 101) (j := 7) (n := 16) (lo := 9 / 2) (hi := 5)
      (by decide +kernel)
  have hb :=
    Analysis.rationalLogIntervalCheck_sound (N := 4) (j := 2) (n := 16) (lo := 1) (hi := 7 / 5)
      (by decide +kernel)
  norm_num only [Rat.cast_ofNat, Rat.cast_div, Rat.cast_one] at ha hb
  have hl : 9 / 2 ≤ Real.log x := ha.1.trans (Real.log_le_log (by norm_num only) hx)
  have hp : 0 < Real.log x := by linarith only [hl]
  have ht := Real.log_le_sub_one_of_pos (div_pos hp (by norm_num only : (0 : ℝ) < 4))
  rw [Real.log_div hp.ne' (by norm_num only)] at ht
  have hd : 5 ≤ Real.log x - 4 * Real.log (Real.log x) + 6.649 := by linarith only [hb.2, ht]
  apply (Arithmetic.psi81_million (by linarith only [hx] : 17 ≤ x) hu).trans
  unfold sincLogBound
  apply (le_div_iff₀ (mul_pos (by norm_num only) Real.pi_pos)).mpr
  linarith only [mul_le_mul hl hd (by norm_num only) hp.le, Real.pi_lt_d2]

/-- Under RH it suffices to establish the 6.649 branch from one million on.
The finite range uses no hypothesis on zeros. Retain the optimal first branch. -/
theorem psi_6649_of_high (hRH : RiemannHypothesis) {x : ℝ} (hx : 101 ≤ x)
    (hh : 1000000 ≤ x → |Chebyshev.psi x - x| / Real.sqrt x ≤ sincLogBound 6.649 (Real.log x)) :
    |Chebyshev.psi x - x| / Real.sqrt x ≤
      min (leeNosalPsiLog (Real.log x) - psiOptimalMargin) (sincLogBound 6.649 (Real.log x)) := by
  apply le_min (psi_optimal_of_RH hRH hx)
  rcases le_total x 1000000 with hu | hu
  · exact psi_6649_million hx hu
  · exact hh hu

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

/-- For 0 < a ≤ 0.0066 the triangular reciprocal series converges under RH.
The two numerical moments and the finite-cutoff correction are included. -/
theorem triangle_series (hRH : RiemannHypothesis) {a : ℝ} (ha : 0 < a) (hu : a ≤ 0.0066) :
    let q := -Real.log (2 * Real.pi * a)
    Summable (triangleZeroWeight a) ∧
      ∑' ρ, triangleZeroWeight a ρ ≤
        (q ^ 2 + 2 * q * 1.711829 + 4.0448) / (2 * Real.pi) - 7 / 10000 := by
  exact triangle_zero_sum_le hRH triangle_log_moments ha hu

/-- Under RH, the triangular explicit-formula
estimate from one million onwards gives the 6.649 bound for all x ≥ 101.
The stationary comparison and the entire finite interval are proved here. -/
theorem psi_6649_of_triangle (hRH : RiemannHypothesis) {x : ℝ} (hx : 101 ≤ x)
    (hw :
      1000000 ≤ x →
        ∀ t : ℝ,
          10 ≤ t →
            t + 2 ≤ Real.log x →
              let a := triangleScale (Real.log x) t
              a ≤ 0.0066 →
                Summable (triangleZeroWeight a) →
                |Chebyshev.psi x - x| / Real.sqrt x ≤
                  t / (2 * Real.pi) * Real.exp (2 * a / 3) +
                      Real.exp (a / 6) * (∑' ρ, triangleZeroWeight a ρ) +
                      2 / Real.exp (Real.log x / 2) -
                    triangleCredit (Real.log x)) :
    |Chebyshev.psi x - x| / Real.sqrt x ≤
      min (leeNosalPsiLog (Real.log x) - psiOptimalMargin) (sincLogBound 6.649 (Real.log x)) := by
  apply psi_6649_of_high hRH hx
  intro hu
  have hl : 13.815 ≤ Real.log x := by linarith only [(sinc_log_range hu).1]
  apply psi_triangle_of_comparison hRH triangle_log_moments hl (hw hu)
  intro t ht ht' hs
  linarith only [triangle_comparison hl ht ht' hs]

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

/-- The 6.649 minimum follows from the signed window and a finite
phase certificate. Use the empty selection above 760, where the
stationary comparison is already strong enough without cancellation. -/
theorem psi_6649_of_signed (hRH : RiemannHypothesis) {x : ℝ} (hx : 101 ≤ x)
    (hw : 1000000 ≤ x → TriangleWindow x)
    (hp : 1000000 ≤ x → Real.log x ≤ 760 → ∃ n : ℕ, ∃ g : Fin n → ℝ, TrianglePhaseData g) :
    |Chebyshev.psi x - x| / Real.sqrt x ≤
      min (leeNosalPsiLog (Real.log x) - psiOptimalMargin) (sincLogBound 6.649 (Real.log x)) := by
  apply psi_6649_of_triangle hRH hx
  intro hu t ht hl a ha hs
  have he := hw hu t ht hl ha hs
  rcases le_or_gt (Real.log x) 760 with h | h
  · obtain ⟨n, g, hg⟩ := hp hu h
    obtain ⟨b, hb, hc⟩ := he n g hg.1 hg.2.1 hg.2.2.1
    exact hc.trans (triangle_cost_le hg (by linarith only [(sinc_log_range hu).1]) h hl hb ha)
  · let g : Fin 0 → ℝ := Fin.elim0
    obtain ⟨b, _, hc⟩ := he 0 g (fun i ↦ Fin.elim0 i) (fun i ↦ Fin.elim0 i) (fun i ↦ Fin.elim0 i)
    have hz : triangleCredit (Real.log x) = 0 := by
      rw [triangleCredit, ite_eq_right (by linarith only [h] : ¬Real.log x < 20),
        ite_eq_right (not_le.mpr h)]
    rw [hz, sub_zero]
    exact hc.trans_eq (triangle_cost_empty g _ _ b)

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

/-- Under RH, the raw triangular window above one million and a finite
phase certificate through log x = 760 imply the improved minimum. -/
theorem psi_6649_of_raw (hRH : RiemannHypothesis) {x : ℝ} (hx : 101 ≤ x)
    (hw : 1000000 ≤ x → TriangleRawWindow x)
    (hp : 1000000 ≤ x → Real.log x ≤ 760 → ∃ n : ℕ, ∃ g : Fin n → ℝ, TrianglePhaseData g) :
    |Chebyshev.psi x - x| / Real.sqrt x ≤
      min (leeNosalPsiLog (Real.log x) - psiOptimalMargin) (sincLogBound 6.649 (Real.log x)) := by
  exact psi_6649_of_signed hRH hx (fun hu ↦ triangle_window_of_raw hRH (hw hu)) hp

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
