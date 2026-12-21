/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.TriangleCenters
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.TriangleCenters
import all PseudoPrime.AnalyticNumberTheory.RiemannXi.CriticalNormalizedSign

/-! # Root boxes from the signs of endpoint inner products -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- On the height range of the boxes the main Gamma phase changes
by less than one hundredth over two millionths. Use a log ratio
to avoid differentiating the Gamma function. -/
private theorem theta_main_short {a b : ℝ} (ha : 13 ≤ a) (hb : b ≤ 551) (hab : a < b)
    (hw : b - a ≤ 2 / 1000000) : |backlundThetaMain b - backlundThetaMain a| ≤ 1 / 100 := by
  have ha' : 0 < a := by linarith only [ha]
  have hb' := ha'.trans hab
  have hp := mul_pos two_pos Real.pi_pos
  have hq : 1 ≤ a / (2 * Real.pi) := by
    apply (le_div_iff₀ hp).mpr
    linarith only [ha, Real.pi_lt_four]
  have hu : a / (2 * Real.pi) ≤ 551 := by
    apply (div_le_iff₀ hp).mpr
    linarith only [hab, hb, Real.pi_gt_three]
  have hr : 1 ≤ b / a :=
    (le_div_iff₀ ha').mpr
      (by
        rw [one_mul]; exact hab.le)
  have hs : b / a - 1 ≤ 2 / 1000000 := by
    apply sub_le_iff_le_add.mpr
    apply (div_le_iff₀ ha').mpr
    linarith only [hw, ha]
  have h1 :=
    (Real.log_le_sub_one_of_pos (one_pos.trans_le hq)).trans (sub_le_self _ one_pos.le |>.trans hu)
  have h2 := (Real.log_le_sub_one_of_pos (one_pos.trans_le hr)).trans hs
  have he : Real.log (b / (2 * Real.pi)) = Real.log (b / a) + Real.log (a / (2 * Real.pi)) := by
    rw [Real.log_div hb'.ne' hp.ne', Real.log_div hb'.ne' ha'.ne', Real.log_div ha'.ne' hp.ne']
    ring
  rw [backlundThetaMain, backlundThetaMain, he]
  have hm := mul_le_mul hw h1 (Real.log_nonneg hq) (by norm_num only)
  have hn := mul_le_mul hb h2 (Real.log_nonneg hr) (by norm_num only)
  apply abs_le.mpr
  constructor
  · linarith only [hw, mul_nonneg (sub_nonneg.mpr hab.le) (Real.log_nonneg hq),
      mul_nonneg hb'.le (Real.log_nonneg hr)]
  · linarith only [hm, hn, hab]

/-- The exact phase difference lies inside the positive cosine arc.
The two Gamma remainders are individually at most 1/52. -/
private theorem theta_short_cos {a b : ℝ} (ha : 13 ≤ a) (hb : b ≤ 551) (hab : a < b)
    (hw : b - a ≤ 2 / 1000000) : 0 < Real.cos (backlundTheta b - backlundTheta a) := by
  have he (t : ℝ) (ht : 13 ≤ t) : |backlundTheta t - backlundThetaMain t| ≤ 1 / 52 := by
    apply (RiemannXi.gamma_phase_error (by linarith only [ht] : 0 < t)).trans
    apply div_le_div_of_nonneg_left one_pos.le (by norm_num only)
    linarith only [ht]
  have h1 := abs_le.mp (he a ha)
  have h2 := abs_le.mp (he b (ha.trans hab.le))
  have h3 := abs_le.mp (theta_main_short ha hb hab hw)
  apply Real.cos_pos_of_mem_Ioo
  constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, Real.pi_gt_three]

/-- Writing two complex numbers in terms of their real rotations
expresses their scalar product as a cosine times the rotated values. -/
private theorem phase_dot (a b : ℝ) (z w : ℂ) (hz : (Complex.exp (↑a * Complex.I) * z).im = 0)
    (hw : (Complex.exp (↑b * Complex.I) * w).im = 0) :
    z.re * w.re + z.im * w.im =
      Real.cos (b - a) *
        ((Complex.exp (↑a * Complex.I) * z).re * (Complex.exp (↑b * Complex.I) * w).re) := by
  have he :
    Complex.exp (↑(b - a) * Complex.I) *
        ((Complex.exp (↑a * Complex.I) * z) * (starRingEnd ℂ) (Complex.exp (↑b * Complex.I) * w)) =
      z * (starRingEnd ℂ) w := by
    rw [map_mul, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
    calc
      _ =
          (Complex.exp (↑(b - a) * Complex.I) * Complex.exp (↑a * Complex.I) *
              Complex.exp (↑b * -Complex.I)) *
            (z * (starRingEnd ℂ) w) :=
        by ring
      _ = _ := by
        rw [← Complex.exp_add, ← Complex.exp_add, Complex.ofReal_sub,
          show ((b : ℂ) - ↑a) * Complex.I + ↑a * Complex.I + ↑b * -Complex.I = 0 by ring,
          Complex.exp_zero, one_mul]
  have hreal (u : ℂ) (hu : u.im = 0) : u = ↑u.re := by
    simpa only [hu, Complex.ofReal_zero, zero_mul, add_zero] using (Complex.re_add_im u).symm
  rw [hreal _ hz, hreal _ hw, Complex.conj_ofReal, ← Complex.ofReal_mul] at he
  have ht := congrArg Complex.re he
  rw [Complex.re_mul_ofReal, Complex.exp_ofReal_mul_I_re, Complex.mul_re z, Complex.conj_re,
    Complex.conj_im, mul_neg, sub_neg_eq_add] at ht
  exact ht.symm

/-- A negative endpoint dot product forces a critical-line zeta zero
in the short interval. The exact Hardy phases are close enough to
preserve the sign of the product of the two real xi values. -/
theorem triangle_zero_of_dot {a b : ℝ} (ha : 13 ≤ a) (hb : b ≤ 551) (hab : a < b)
    (hw : b - a ≤ 2 / 1000000)
    (hd :
      let z := riemannZeta (↑(1 / 2 : ℝ) + ↑a * Complex.I)
          let w := riemannZeta (↑(1 / 2 : ℝ) + ↑b * Complex.I)
          z.re * w.re + z.im * w.im < 0) :
    ∃ t ∈ Set.Ioo a b, riemannZeta (↑(1 / 2 : ℝ) + ↑t * Complex.I) = 0 := by
  obtain ⟨c, hc, hz, h1⟩ := RiemannXi.xi_rotated_re a
  obtain ⟨d, hd', hw', h2⟩ := RiemannXi.xi_rotated_re b
  dsimp only at hd
  rw [phase_dot _ _ _ _ hz hw'] at hd
  have hh := neg_of_mul_neg_right hd (theta_short_cos ha hb hab hw).le
  apply RiemannXi.exists_critical_zeta_zero_of_sign hab
  dsimp only
  rw [h1, h2]
  rcases mul_neg_iff.mp hh with h | h
  · exact
      Or.inl
        ⟨mul_neg_of_neg_of_pos (neg_neg_of_pos hc) h.1,
          mul_pos_of_neg_of_neg (neg_neg_of_pos hd') h.2⟩
  · exact
      Or.inr
        ⟨mul_neg_of_neg_of_pos (neg_neg_of_pos hd') h.2,
          mul_pos_of_neg_of_neg (neg_neg_of_pos hc) h.1⟩

/-- The exact rational centers lie strictly inside the range where
the short-interval Gamma bound is applied. -/
private theorem centers_range : ∀ i : Fin 300, 14 < triangleCenter i ∧ triangleCenter i < 550 := by
  decide +kernel

/-- Componentwise error budget at an endpoint, including the analytic
tail and the interval evaluation of the finite sum. -/
@[expose]
def TriangleApprox (t : ℝ) (p : ℚ × ℚ) : Prop :=
  let z := riemannZeta (↑(1 / 2 : ℝ) + ↑t * Complex.I)
  |z.re - (p.1 : ℝ)| ≤ 1 / 20000000 ∧ |z.im - (p.2 : ℝ)| ≤ 1 / 20000000

/-- The approximate dot product stays negative after adding the
worst possible errors for both coordinates of each endpoint. -/
@[expose]
def TriangleDotTest (p q : ℚ × ℚ) : Prop :=
  let e : ℚ := 1 / 20000000
  p.1 * q.1 + p.2 * q.2 + e * (|p.1| + |q.1| + |p.2| + |q.2| + 2 * e) < 0

/-- Expand one factor at a time to include the quadratic error. -/
private theorem dot_coordinate {x y p q e : ℝ} (hx : |x - p| ≤ e) (hy : |y - q| ≤ e) :
    x * y ≤ p * q + e * (|p| + |q| + e) := by
  have hu : |y| ≤ e + |q| := by
    have h := abs_add_le (y - q) q
    rw [sub_add_cancel] at h
    exact h.trans (add_le_add_left hy _)
  have h1 := mul_le_mul hx hu (abs_nonneg _) ((abs_nonneg _).trans hx)
  have h2 := mul_le_mul_of_nonneg_left hy (abs_nonneg p)
  rw [← abs_mul] at h1 h2
  linarith only [(abs_le.mp h1).2, (abs_le.mp h2).2]

/-- Rational sign certificates with the stated component error imply
the true negative dot product, without evaluating any Gamma values. -/
theorem triangle_dot_neg {a b : ℝ} {p q : ℚ × ℚ} (ha : TriangleApprox a p) (hb : TriangleApprox b q)
    (h : TriangleDotTest p q) :
    let z := riemannZeta (↑(1 / 2 : ℝ) + ↑a * Complex.I)
    let w := riemannZeta (↑(1 / 2 : ℝ) + ↑b * Complex.I)
    z.re * w.re + z.im * w.im < 0 := by
  unfold TriangleDotTest at h
  dsimp only at h ⊢
  have he := (Rat.cast_lt (K := ℝ)).mpr h
  simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_abs, Rat.cast_div, Rat.cast_one, Rat.cast_zero,
    Rat.cast_ofNat] at he
  linarith only [dot_coordinate ha.1 hb.1, dot_coordinate ha.2 hb.2, he]

/-- A witness pair at each rational box gives rigorous endpoint
enclosures and a rational sign test. No joint table crosses the interface. -/
@[expose]
def TriangleEndpointData : Prop :=
  ∀ i : Fin 300,
    ∃ p q : ℚ × ℚ,
      TriangleApprox ((triangleCenter i : ℝ) - 1 / 1000000) p ∧
        TriangleApprox ((triangleCenter i : ℝ) + 1 / 1000000) q ∧ TriangleDotTest p q

/-- Each box with verified endpoint data contains a critical-line zero.
The proof uses only continuity and the sign relation, independently of RH. -/
theorem triangle_roots_of_endpoints (h : TriangleEndpointData) : TriangleRoots := by
  intro i
  obtain ⟨p, q, hp, hq, ht⟩ := h i
  have hl : (14 : ℝ) < triangleCenter i := by exact_mod_cast (centers_range i).1
  have hu : (triangleCenter i : ℝ) < 550 := by exact_mod_cast (centers_range i).2
  obtain ⟨t, ht', hz⟩ :=
    triangle_zero_of_dot (hd := triangle_dot_neg hp hq ht) (by linarith only [hl])
      (by linarith only [hu]) (by linarith only) (by linarith only)
  exact ⟨t, ⟨ht'.1.le, ht'.2.le⟩, hz⟩

/-- Under RH the rational endpoint tests and finite sine grid imply
the improved psi minimum on the full half-line. -/
theorem psi_6649_of_endpoints (hRH : RiemannHypothesis) {x : ℝ} (hx : 101 ≤ x)
    (hz : TriangleEndpointData) (hg : TriangleSineGrid) :
    |Chebyshev.psi x - x| / Real.sqrt x ≤
      min (leeNosalPsiLog (Real.log x) - psiOptimalMargin) (sincLogBound 6.649 (Real.log x)) := by
  exact psi_6649_of_grid hRH hx (triangle_roots_of_endpoints hz) hg

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
