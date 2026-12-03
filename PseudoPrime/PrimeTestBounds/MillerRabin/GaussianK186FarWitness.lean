/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianK186AbelBudget
public import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianK186CompCert

/-! # K186 rejecting prime on the far Gaussian range -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Under GRH, an odd uniform Korselt triple with logarithm at least
thirty trillion has a rejecting prime within the Gaussian cutoff. The
compensation integrals use the certified signed dyadic partition. -/
theorem uniform_gaussian_far {n : ℕ} (hn : 1 < n) (ho : Odd n) (hu : UniformKorseltTriple n)
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis)
    (hL : 30000000000000 ≤ Real.log n) :
    HasRejectingPrime n (gaussianWitnessCutoff (Real.log n)) := by
  obtain ⟨hi, hv⟩ := k186_comp_cert_caps
  exact
    uniform_k186_far_of_comp_caps hn ho hu hGRH hL
      (k186_scaled_comp_of_cap (hi.trans (by norm_num only))) (hv.trans (by norm_num only))

/-- Under RH the certified K186 forward bound applies at any tested
cutoff with logarithm at least sixty. The Abel and compensation estimates
depend only on the cutoff. -/
theorem k186_forward_bound_at_cutoff (hRH : RiemannHypothesis) {X : ℝ}
    (hX : 0 < X) (hx : 60 ≤ Real.log X) :
    0.7216056623106 * Real.sqrt X - ((5 + Real.log X) ^ 2 / 12 + 19800) ≤ k186ForwardValue X := by
  let y := Real.sqrt X
  have hy : 0 < y := Real.sqrt_pos.mpr hX
  have hyX : y ^ 2 = X := Real.sq_sqrt hX.le
  have he : Real.exp (Real.log X / 2) = y := by
    dsimp only [y]
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hX]
    congr 1
    ring
  obtain ⟨hi, hv⟩ := k186_comp_cert_caps
  have hraw := k186_forward_raw_of_residual hRH hx (k186_abel_residual_le hRH hx)
  dsimp only at hraw
  rw [Real.exp_log hX, he, ← hyX, add_comm (Real.log (y ^ 2)) 5] at hraw
  have h := k186_forward_le_of_raw hy
    (k186_scaled_comp_of_cap (hi.trans (by norm_num only))) (hv.trans (by norm_num only)) hraw
  rw [hyX] at h
  linarith only [h]

/-- At a quadratic cutoff of coefficient at most one, the forward error
fits the common logarithm-squared budget with coefficient 23. -/
theorem k186_forward_bound_quadratic (hRH : RiemannHypothesis) {c L : ℝ}
    (hc : 0 < c) (hc₁ : c ≤ 1) (hL : 1 ≤ L) (hx : 60 ≤ Real.log (c * L ^ 2)) :
    let X := c * L ^ 2
    0.7216056623106 * Real.sqrt X - 23 * Real.log L ^ 2 ≤ k186ForwardValue X := by
  intro X
  have hL₀ := zero_lt_one.trans_le hL
  have hX : 0 < X := mul_pos hc (pow_pos hL₀ _)
  have hl : Real.log X ≤ 2 * Real.log L := by
    dsimp only [X]
    rw [Real.log_mul hc.ne' (pow_ne_zero _ hL₀.ne'), Real.log_pow, Nat.cast_ofNat]
    exact add_le_of_nonpos_left (Real.log_nonpos hc.le hc₁)
  have hmin : 30 ≤ Real.log L := by linarith only [hx, hl]
  have hz : 5 + Real.log X ≤ 3 * Real.log L := by linarith only [hl, hmin]
  have hsq := pow_le_pow_left₀ (by linarith only [hx] : 0 ≤ 5 + Real.log X) hz 2
  have hconst := pow_le_pow_left₀ (by norm_num only : (0 : ℝ) ≤ 30) hmin 2
  have h := k186_forward_bound_at_cutoff hRH hX hx
  nlinarith only [h, hsq, hconst]

/-- Use the certified K186 forward estimate at one of the phase target
cutoffs. The logarithm-squared budget now charges the forward term at
coefficient 23. The direct loss and phase credit are the remaining inputs. -/
theorem k186_witness_of_certified_forward
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis)
    {n p q r : ℕ} [NeZero p] [NeZero q] [NeZero r] [NeZero n] [Fact p.Prime] [Fact q.Prime]
    [Fact r.Prime] [Fact (2 < p)] [Fact (2 < q)] [Fact (2 < r)] (hn : 1 < n) (ho : Odd n)
    (hu : UniformKorseltTriple n) (hprod : n = p * q * r) (hp : Odd p) (hq : Odd q) (hr : Odd r)
    {c η S C₂ C₃ : ℝ} (hL : 1 ≤ Real.log n) (hC : 0 ≤ 23 + C₂ + C₃)
    (htarget : (c = 0.269999 ∧ η = 1 / 23000 ∧ S = 400000000) ∨
      (c = 0.2499 ∧ η = 1 / 70 ∧ S = 2000000))
    (hstart : (S * (23 + C₂ + C₃)) ^ 2 ≤ Real.log n) :
    let L := Real.log n
    let X := c * L ^ 2
    let a := NumberTheory.complexJacobiNumeratorCharacter (p * q) (hp.mul hq)
    let b := NumberTheory.complexJacobiNumeratorCharacter (p * r) (hp.mul hr)
    let d := NumberTheory.complexJacobiNumeratorCharacter (q * r) (hq.mul hr)
    let K := HighGaussianKernel.k186
    60 ≤ Real.log X →
    k186DirectLoss L X ≤ C₂ * Real.log L ^ 2 →
    η * L - C₃ * Real.log L ^ 2 ≤
      (∑' ρ : ℂ, (‖K.zeroTerm a X ρ‖ + (K.zeroTerm a X ρ).re)) +
      (∑' ρ : ℂ, (‖K.zeroTerm b X ρ‖ + (K.zeroTerm b X ρ).re)) +
      (∑' ρ : ℂ, (‖K.zeroTerm d X ρ‖ + (K.zeroTerm d X ρ).re)) →
    HasRejectingPrime n X := by
  intro L X a b d K hx hl hcredit
  have hc : 0 < c ∧ c ≤ 1 := by
    rcases htarget with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ <;> constructor <;> norm_num only
  have hX₀ : 0 < X := mul_pos hc.1 (pow_pos (zero_lt_one.trans_le hL) _)
  have hpow : Real.exp 60 = Real.exp 10 ^ (6 : ℕ) := by
    rw [← Real.exp_natCast_mul]
    norm_num only
  have hexp : (1000000 : ℝ) ≤ Real.exp 60 := by
    rw [hpow]
    exact (by norm_num only : (1000000 : ℝ) ≤ 11 ^ (6 : ℕ)).trans
      (pow_le_pow_left₀ (by norm_num only) (by
        simpa only [show (10 : ℝ) + 1 = 11 by norm_num only,
          show (1 : ℝ) + 10 = 11 by norm_num only] using Real.add_one_le_exp 10) 6)
  have hX := hexp.trans ((Real.le_log_iff_exp_le hX₀).mp hx)
  have hz : (profileCorrectionStart .k186 : ℝ) ≤ 5 + Real.log X := by
    norm_num only [profileCorrectionStart, Rat.cast_ofNat]
    linarith only [hx]
  exact k186_witness_of_phase_target hGRH hn ho hu hprod hp hq hr hL hC htarget hstart
    hX ((by norm_num only : (30 : ℝ) ≤ 60).trans hx) hz
    (k186_forward_bound_quadratic hGRH.riemann hc.1 hc.2 hL hx) hl hcredit

end PseudoPrime.PrimeTestBounds.MillerRabin
