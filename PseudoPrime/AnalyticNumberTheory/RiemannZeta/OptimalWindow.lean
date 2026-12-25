/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalCharge
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalLogMoments
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalExpBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-! # Averaging a pointwise window estimate with a signed sieve cost -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- The main spectral term before the phase saving. The logarithmic
shift and variance are the certified statistics of the same histogram. -/
@[expose]
noncomputable def spectralMain (L K : ℝ) : ℝ :=
  ((L / 2 - Real.log L + (densityShift + Real.log K)) ^ 2 + densityVariance) / (2 * Real.pi)

/-- The signed average of the sieve charge restores exactly the
difference between the spectral main term and the full averaged bound. -/
theorem averaged_charge_eq (L K a b E : ℝ) :
    spectralMain L K + densityAverage (sieveCharge (L / (2 * Real.pi * K)) (a + b / L) E) + 0.01 -
        gridSaving L =
      averagedBound L K a b E densityShift densityVariance densityMean densityNeg densityProb := by
  rw [density_average_charge, spectralMain, averagedBound]
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- If the signed error R is bounded throughout the window by a shifted
value f plus the charge and a uniform loss e, integrate the comparison.
The spectral estimate must leave room for e out of the allowance 0.01. -/
theorem averaged_of_window {L K a b E R e : ℝ} {f : ℝ → ℝ}
    (hf : ∀ u v, IntervalIntegrable f MeasureTheory.volume u v)
    (hw :
      ∀ r ∈ Set.Icc (-0.624783 : ℝ) 1.375217,
        R ≤ f r + sieveCharge (L / (2 * Real.pi * K)) (a + b / L) E r + e)
    (hs : densityAverage f ≤ spectralMain L K + (0.01 - e) - gridSaving L) :
    R ≤
      averagedBound L K a b E densityShift densityVariance densityMean densityNeg densityProb := by
  let g := sieveCharge (L / (2 * Real.pi * K)) (a + b / L) E
  have hg : ∀ u v, IntervalIntegrable g MeasureTheory.volume u v := charge_integrable _ _ _
  have hfg (u v : ℝ) := (hf u v).add (hg u v)
  have h :=
    density_average_mono (f := fun _ ↦ R) (fun _ _ ↦ intervalIntegrable_const)
      (fun u v ↦ (hfg u v).add (intervalIntegrable_const (c := e))) hw
  rw [density_average_const, density_average_add hfg (fun _ _ ↦ intervalIntegrable_const),
    density_average_add hf hg, density_average_const] at h
  rw [← averaged_charge_eq]
  dsimp only [g] at h
  linarith only [h, hs]

/-- Center x shifted by σ W r / √x on the log scale. The sign σ
is chosen so that the signed central error equals its absolute value. -/
@[expose]
noncomputable def windowPoint (x W σ r : ℝ) : ℝ :=
  x * Real.exp (σ * (W / Real.sqrt x) * r)

/-- The shifted signed error normalized by the fixed central square root.
This normalization leaves the displacement and the sieve cost additive. -/
@[expose]
noncomputable def windowError (x W σ r : ℝ) : ℝ :=
  σ * (Chebyshev.psi (windowPoint x W σ r) - windowPoint x W σ r) / Real.sqrt x

/-- The exponential change of variable is monotone for nonnegative
logarithmic slope and antitone otherwise. Thus even the step function
obtained by composing ψ with it is integrable on compact intervals. -/
theorem window_integrable {x : ℝ} (hx : 0 ≤ x) (W σ a b : ℝ) :
    IntervalIntegrable (windowError x W σ) MeasureTheory.volume a b := by
  have hi :
    IntervalIntegrable (fun r ↦ Chebyshev.psi (windowPoint x W σ r) - windowPoint x W σ r)
      MeasureTheory.volume a b := by
    rcases le_total 0 (σ * (W / Real.sqrt x)) with h | h
    · have hm : Monotone (windowPoint x W σ) := fun _ _ hr ↦
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hr h)) hx
      exact (Chebyshev.psi_mono.comp hm).intervalIntegrable.sub hm.intervalIntegrable
    · have hm : Antitone (windowPoint x W σ) := fun _ _ hr ↦
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hr h)) hx
      exact (Chebyshev.psi_mono.comp_antitone hm).intervalIntegrable.sub hm.intervalIntegrable
  exact (hi.const_mul σ).div_const _

/-- A positive displacement in the signed direction costs no ψ increment.
This is where monotonicity treats both signs without a sieve hypothesis. -/
private theorem window_forward {x W σ r : ℝ} (hx : 0 ≤ x) (hw : 0 ≤ W) (hs : σ = 1 ∨ σ = -1)
    (hr : 0 ≤ r) : σ * (Chebyshev.psi x - Chebyshev.psi (windowPoint x W σ r)) ≤ 0 := by
  have ht := div_nonneg hw (Real.sqrt_nonneg x)
  rcases hs with rfl | rfl
  · have h := Real.one_le_exp (mul_nonneg (mul_nonneg zero_le_one ht) hr)
    rw [one_mul]
    exact sub_nonpos.mpr (Chebyshev.psi_mono (le_mul_of_one_le_right hx h))
  · have h :=
      Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg (by norm_num only : (-1 : ℝ) ≤ 0) ht) hr)
    rw [neg_one_mul, neg_nonpos]
    exact sub_nonneg.mpr (Chebyshev.psi_mono (mul_le_of_le_one_right hx h))

/-- A uniform displacement error δ also bounds the error in the length
of a backward interval. Divide the latter by the positive sieve slope. -/
private theorem window_backward {x y W σ r δ η E : ℝ} (hs : σ = 1 ∨ σ = -1) (hw : 0 ≤ W)
    (hr : r < 0) (hη : 0 < η) (hd : |σ * (y - x) / Real.sqrt x - W * r| ≤ δ)
    (hc : |Chebyshev.psi x - Chebyshev.psi y| / Real.sqrt x ≤ |y - x| / Real.sqrt x / η + E) :
    σ * (Chebyshev.psi x - Chebyshev.psi y) / Real.sqrt x ≤
      W / η * max (-r) 0 + E * negSide r + δ / η := by
  have ha : |σ| = 1 := by rcases hs with rfl | rfl <;> norm_num only
  have h := (abs_sub_abs_le_abs_sub (σ * (y - x) / Real.sqrt x) (W * r)).trans hd
  rw [abs_div, abs_mul, ha, one_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_mul, abs_of_nonneg hw,
    abs_of_neg hr] at h
  have he := le_abs_self (σ * (Chebyshev.psi x - Chebyshev.psi y))
  rw [abs_mul, ha, one_mul] at he
  rw [max_eq_left (neg_nonneg.mpr hr.le), negSide, ite_eq_left hr, mul_one]
  have hl := div_le_div_of_nonneg_right h hη.le
  rw [sub_div] at hl
  simp only [div_eq_mul_inv] at hl hc ⊢
  have hu := div_le_div_of_nonneg_right he (Real.sqrt_nonneg x)
  simp only [div_eq_mul_inv] at hu
  linarith only [hc, hl, hu]

/-- A short-interval bound is needed only on the negative side.
On the positive side apply monotonicity. In both cases the pointwise
allowance for replacing the exponential displacement is δ + δ/η. -/
theorem window_pointwise {x W σ r δ η E : ℝ} (hx : 0 ≤ x) (hw : 0 ≤ W) (hs : σ = 1 ∨ σ = -1)
    (hη : 0 < η) (hd : |σ * (windowPoint x W σ r - x) / Real.sqrt x - W * r| ≤ δ)
    (hc :
      r < 0 →
        |Chebyshev.psi x - Chebyshev.psi (windowPoint x W σ r)| / Real.sqrt x ≤
          |windowPoint x W σ r - x| / Real.sqrt x / η + E) :
    σ * (Chebyshev.psi x - x) / Real.sqrt x ≤
      windowError x W σ r + sieveCharge W η E r + (δ + δ / η) := by
  have h :
    σ * (Chebyshev.psi x - Chebyshev.psi (windowPoint x W σ r)) / Real.sqrt x ≤
      W / η * max (-r) 0 + E * negSide r + δ / η := by
    rcases lt_or_ge r 0 with hr | hr
    · exact window_backward hs hw hr hη hd (hc hr)
    rw [max_eq_right (neg_nonpos.mpr hr), negSide, ite_eq_right (not_lt.mpr hr), mul_zero, mul_zero,
      zero_add, zero_add]
    exact
      (div_nonpos_of_nonpos_of_nonneg (window_forward hx hw hs hr) (Real.sqrt_nonneg x)).trans
        (div_nonneg ((abs_nonneg _).trans hd) hη.le)
  have he := (abs_le.mp hd).2
  rw [windowError, sieveCharge]
  simp only [div_eq_mul_inv] at h he ⊢
  linarith only [h, he]

/-- The displacement is linear up to the quadratic exponential remainder.
The fixed support bound gives the same allowance at every shift and for
both signs. The condition ensures that the exponential input is at most one. -/
theorem window_displacement {x W σ r : ℝ} (hx : 0 < x) (hw : 0 ≤ W) (hs : σ = 1 ∨ σ = -1)
    (hr : r ∈ Set.Icc (-0.624783 : ℝ) 1.375217) (hsmall : 1.376 * W ≤ Real.sqrt x) :
    |σ * (windowPoint x W σ r - x) / Real.sqrt x - W * r| ≤ (1.376 * W) ^ 2 / Real.sqrt x := by
  let z := σ * (W / Real.sqrt x) * r
  have hp := Real.sqrt_pos_of_pos hx
  have ha : |σ| = 1 := by rcases hs with rfl | rfl <;> norm_num only
  have hz : |z| ≤ 1.376 * W / Real.sqrt x := by
    rw [show z = _ from rfl, abs_mul, abs_mul, ha, one_mul, abs_of_nonneg (div_nonneg hw hp.le),
      mul_div_assoc, mul_comm (1.376 : ℝ)]
    exact
      mul_le_mul_of_nonneg_left (abs_le.mpr (by constructor <;> linarith only [hr.1, hr.2]))
        (div_nonneg hw hp.le)
  have he := Real.abs_exp_sub_one_sub_id_le (hz.trans ((div_le_one hp).mpr hsmall))
  have hs' : σ ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num only
  have hz' : σ * Real.sqrt x * z = W * r := by
    calc
      _ = σ ^ 2 * (W / Real.sqrt x * Real.sqrt x) * r := by
        dsimp only [z]; ring
      _ = _ := by rw [hs', div_mul_cancel₀ _ hp.ne', one_mul]
  have hid :
    σ * (windowPoint x W σ r - x) / Real.sqrt x - W * r =
      σ * Real.sqrt x * (Real.exp z - 1 - z) := by
    rw [mul_sub (σ * Real.sqrt x), hz', sub_left_inj, div_eq_iff hp.ne']
    change σ * (x * Real.exp z - x) = _
    rw [show
        σ * Real.sqrt x * (Real.exp z - 1) * Real.sqrt x = σ * Real.sqrt x ^ 2 * (Real.exp z - 1) by
        ring,
      Real.sq_sqrt hx.le]
    ring
  rw [hid, abs_mul, abs_mul, ha, one_mul, abs_of_pos hp]
  have ht := pow_le_pow_left₀ (abs_nonneg z) hz 2
  rw [sq_abs, div_pow, pow_two (Real.sqrt x), ← div_div] at ht
  exact (mul_le_mul_of_nonneg_left (he.trans ht) hp.le).trans_eq (mul_div_cancel₀ _ hp.ne')

/-- The average estimate for either sign follows from the backward
short-interval inequality and the spectral bound for the signed window.
The exponential displacement and the three histogram costs are discharged. -/
theorem signed_window_le {x L K a b E σ : ℝ} (hx : 0 < x) (hl : 0 ≤ L) (hk : 0 < K)
    (hη : 0 < a + b / L) (hs : σ = 1 ∨ σ = -1)
    (hsmall : 1.376 * (L / (2 * Real.pi * K)) ≤ Real.sqrt x)
    (hc :
      ∀ r ∈ Set.Icc (-0.624783 : ℝ) 1.375217,
        r < 0 →
          let y := windowPoint x (L / (2 * Real.pi * K)) σ r
          |Chebyshev.psi x - Chebyshev.psi y| / Real.sqrt x ≤
            |y - x| / Real.sqrt x / (a + b / L) + E)
    (hspec :
      let W := L / (2 * Real.pi * K)
      let δ := (1.376 * W) ^ 2 / Real.sqrt x
      densityAverage (windowError x W σ) ≤
        spectralMain L K + (0.01 - (δ + δ / (a + b / L))) - gridSaving L) :
    σ * (Chebyshev.psi x - x) / Real.sqrt x ≤
      averagedBound L K a b E densityShift densityVariance densityMean densityNeg densityProb := by
  have hw := div_nonneg hl (mul_pos (mul_pos two_pos Real.pi_pos) hk).le
  apply averaged_of_window (window_integrable hx.le _ σ) _ hspec
  intro r hr
  exact window_pointwise hx.le hw hs hη (window_displacement hx hw hs hr hsmall) (hc r hr)

/-- Both choices of K keep the largest normalized displacement below L.
The bound is uniform for all K at least 0.38. -/
theorem window_width_le {L K : ℝ} (hl : 0 ≤ L) (hk : 0.38 ≤ K) :
    1.376 * (L / (2 * Real.pi * K)) ≤ L := by
  have hp : 1.376 ≤ 2 * Real.pi * K := by
    linarith only [mul_le_mul_of_nonneg_left hk Real.pi_pos.le, Real.pi_gt_three]
  rw [← mul_div_assoc, div_le_iff₀ (by linarith only [hp] : 0 < 2 * Real.pi * K)]
  rw [mul_comm (1.376 : ℝ)]
  exact mul_le_mul_of_nonneg_left hp hl

/-- The pointwise linearization and the resulting error in the backward
length together cost at most 10^(-5) for either sieve denominator. -/
theorem window_budget {x K η : ℝ} (hx : 0 < x) (hl : 43 ≤ Real.log x) (hk : 0.38 ≤ K)
    (hη : 1 / 4 ≤ η) :
    let T := 1.376 * (Real.log x / (2 * Real.pi * K))
    let δ := T ^ 2 / Real.sqrt x
    T ≤ Real.sqrt x ∧ δ + δ / η ≤ 0.00001 := by
  intro T δ
  have hL : 0 ≤ Real.log x := by linarith only [hl]
  have ht := window_width_le hL hk
  have hp : 0 ≤ T :=
    mul_nonneg (by norm_num only)
      (div_nonneg hL (mul_nonneg (mul_pos two_pos Real.pi_pos).le (by linarith only [hk])))
  have he := window_sqrt_lower hx hl
  have hd : δ ≤ 0.000002 := by
    apply (div_le_iff₀ (Real.sqrt_pos_of_pos hx)).mpr
    linarith only [he, pow_le_pow_left₀ hp ht 2]
  constructor
  · exact ht.trans (by linarith only [he, hl, mul_le_mul_of_nonneg_right hl hL])
  · have hm :=
      div_le_div_of_nonneg_left (show 0 ≤ δ from div_nonneg (sq_nonneg _) (Real.sqrt_nonneg _))
        (by norm_num only) hη
    linarith only [hd, hm]

/-- Required short-interval inequality only for backward displacements.
W sets the width before scaling by √x, η is the sieve denominator and
E the additive normalized cost. Both signs use the same estimate. -/
@[expose]
def BackwardSieve (x W η E : ℝ) : Prop :=
  ∀ σ : ℝ,
    σ = 1 ∨ σ = -1 →
      ∀ r ∈ Set.Icc (-0.624783 : ℝ) 1.375217,
        r < 0 →
          let y := windowPoint x W σ r
          |Chebyshev.psi x - Chebyshev.psi y| / Real.sqrt x ≤ |y - x| / Real.sqrt x / η + E

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
