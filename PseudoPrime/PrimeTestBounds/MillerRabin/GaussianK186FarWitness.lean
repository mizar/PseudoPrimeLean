/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianK186AbelBudget
public import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianK186CompCert
public import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianHighSquareKernel
import all PseudoPrime.PrimeTestBounds.MillerRabin.GaussianHighSquareKernel

public import PseudoPrime.PrimeTestBounds.MillerRabin.UniformZeroPhase
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformWideWindow
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformPairEuler
import all PseudoPrime.LLS.PaperStatements.ShiftedPoleArithmetic
import Mathlib.Algebra.BigOperators.Module
import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianK186AbelSquare
import all PseudoPrime.PrimeTestBounds.MillerRabin.GaussianK186ForwardAbel

/-! # K186 rejecting prime on the far Gaussian range -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Under GRH, an odd uniform Korselt triple with logarithm at least
thirty trillion has a rejecting prime within the Gaussian cutoff. The
compensation integrals use the certified signed dyadic partition. -/
theorem uniform_k186_far_raw {n : ℕ} (hn : 1 < n) (ho : Odd n) (hu : UniformKorseltTriple n)
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis)
    (hL : 30000000000000 ≤ Real.log n) :
    HasRejectingPrime n ((gaussianK186FarScale * Real.log n) ^ 2) := by
  obtain ⟨hi, hv⟩ := k186_comp_cert_caps
  exact
    uniform_k186_far_caps_raw hn ho hu hGRH hL
      (k186_scaled_comp_of_cap (hi.trans (by norm_num only))) (hv.trans (by norm_num only))

/-- The raw far witness also lies within the Gaussian cutoff. -/
theorem uniform_gaussian_far {n : ℕ} (hn : 1 < n) (ho : Odd n) (hu : UniformKorseltTriple n)
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis)
    (hL : 30000000000000 ≤ Real.log n) :
    HasRejectingPrime n (gaussianWitnessCutoff (Real.log n)) := by
  exact
    (uniform_k186_far_raw hn ho hu hGRH hL).mono (gaussian_k186_far_cutoff (by linarith only [hL]))

/-- Under RH the certified K186 forward bound applies at any tested
cutoff with logarithm at least sixty. The Abel and compensation estimates
depend only on the cutoff. -/
theorem k186_forward_bound_at_cutoff (hRH : RiemannHypothesis) {X : ℝ} (hX : 0 < X)
    (hx : 60 ≤ Real.log X) :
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
  have h :=
    k186_forward_le_of_raw hy (k186_scaled_comp_of_cap (hi.trans (by norm_num only)))
      (hv.trans (by norm_num only)) hraw
  rw [hyX] at h
  linarith only [h]

/-- The certified moment and the compensation variation cap give the
finite forward budget throughout the far range, with an additive cost of three. -/
theorem k186_forward_bound_precise (hRH : RiemannHypothesis) {X : ℝ} (hX : 0 < X)
    (hx : 60 ≤ Real.log X) :
    0.7216056623106 * Real.sqrt X -
        (301 / 20000 * Real.log X ^ 2 + (Real.log X + 5) ^ 2 / 6000 + 3) ≤
      k186ForwardValue X := by
  let x := Real.log X
  obtain ⟨hi, hv⟩ := k186_comp_cert_caps
  have hf :=
    k186_finite_forward_le hRH (show 20 ≤ x by linarith only [hx])
      (k186_scaled_comp_of_cap (hi.trans (by norm_num only))) (hv.trans (by norm_num only))
  have he := k186_forward_endpoint_le (show 65 ≤ x + 5 by linarith only [hx])
  have hr :=
    k186_abel_residual_certified hRH (show 30 ≤ x by linarith only [hx]) k186_abel_square_le
  have hroot : Real.exp (x / 2) = Real.sqrt X := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hX]
    congr 1
    dsimp only [x]
    ring
  rw [show Real.exp x = X from Real.exp_log hX, k186FiniteForward, hroot] at hf
  linarith only [he, hr, hf]

/-- At either quadratic phase target the precise forward error is at most
one fifteenth of the squared logarithm of the input logarithm. -/
theorem k186_forward_quadratic_precise (hRH : RiemannHypothesis) {c L : ℝ} (hc : 0 < c)
    (hc₁ : c ≤ 1) (hL : 1 ≤ L) (hx : 60 ≤ Real.log (c * L ^ 2)) :
    let X := c * L ^ 2
    0.7216056623106 * Real.sqrt X - Real.log L ^ 2 / 15 ≤ k186ForwardValue X := by
  intro X
  have hL₀ := zero_lt_one.trans_le hL
  have hX : 0 < X := mul_pos hc (pow_pos hL₀ _)
  have hl : Real.log X ≤ 2 * Real.log L := by
    dsimp only [X]
    rw [Real.log_mul hc.ne' (pow_ne_zero _ hL₀.ne'), Real.log_pow, Nat.cast_ofNat]
    exact add_le_of_nonpos_left (Real.log_nonpos hc.le hc₁)
  have hmin : 30 ≤ Real.log L := by linarith only [hx, hl]
  have hs := pow_le_pow_left₀ (by linarith only [hx] : 0 ≤ Real.log X) hl 2
  have hz : Real.log X + 5 ≤ 3 * Real.log L := by linarith only [hl, hmin]
  have hz₂ := pow_le_pow_left₀ (by linarith only [hx] : 0 ≤ Real.log X + 5) hz 2
  have h30 := pow_le_pow_left₀ (by norm_num only : (0 : ℝ) ≤ 30) hmin 2
  have hf := k186_forward_bound_precise hRH hX hx
  nlinarith only [hs, hz₂, h30, hf]

/-- At a quadratic cutoff of coefficient at most one, the forward error
fits the common logarithm-squared budget with coefficient 23. -/
theorem k186_forward_bound_quadratic (hRH : RiemannHypothesis) {c L : ℝ} (hc : 0 < c) (hc₁ : c ≤ 1)
    (hL : 1 ≤ L) (hx : 60 ≤ Real.log (c * L ^ 2)) :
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
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) {n p q r : ℕ} [NeZero p]
    [NeZero q] [NeZero r] [NeZero n] [Fact p.Prime] [Fact q.Prime] [Fact r.Prime] [Fact (2 < p)]
    [Fact (2 < q)] [Fact (2 < r)] (hn : 1 < n) (ho : Odd n) (hu : UniformKorseltTriple n)
    (hprod : n = p * q * r) (hp : Odd p) (hq : Odd q) (hr : Odd r) {c η S C₂ C₃ : ℝ}
    (hL : 1 ≤ Real.log n) (hC : 0 ≤ 23 + C₂ + C₃)
    (htarget :
      (c = 0.269999 ∧ η = 1 / 23000 ∧ S = 400000000) ∨ (c = 0.2499 ∧ η = 1 / 70 ∧ S = 2000000))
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
    exact
      (by norm_num only : (1000000 : ℝ) ≤ 11 ^ (6 : ℕ)).trans
        (pow_le_pow_left₀ (by norm_num only)
          (by
            simpa only [show (10 : ℝ) + 1 = 11 by norm_num only,
              show (1 : ℝ) + 10 = 11 by norm_num only] using Real.add_one_le_exp 10)
          6)
  have hX := hexp.trans ((Real.le_log_iff_exp_le hX₀).mp hx)
  have hz : (profileCorrectionStart .k186 : ℝ) ≤ 5 + Real.log X := by
    norm_num only [profileCorrectionStart, Rat.cast_ofNat]
    linarith only [hx]
  exact
    k186_witness_of_phase_target hGRH hn ho hu hprod hp hq hr hL hC htarget hstart hX
      ((by norm_num only : (30 : ℝ) ≤ 60).trans hx) hz
      (k186_forward_bound_quadratic hGRH.riemann hc.1 hc.2 hL hx) hl hcredit

/-- The precise forward and direct estimates turn a strict slope comparison
and a phase surplus into a rejecting prime at the chosen far-range cutoff. -/
private theorem k186_witness_of_phase_margin
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) {n p q r : ℕ} [NeZero p]
    [NeZero q] [NeZero r] [NeZero n] [Fact p.Prime] [Fact q.Prime] [Fact r.Prime] [Fact (2 < p)]
    [Fact (2 < q)] [Fact (2 < r)] (hn : 1 < n) (ho : Odd n) (hu : UniformKorseltTriple n)
    (hprod : n = p * q * r) (hp : Odd p) (hq : Odd q) (hr : Odd r) {c η C₃ : ℝ}
    (hlarge : 2 * 10 ^ 12 ≤ Real.log n) (hc : 0.2499 ≤ c ∧ c ≤ 1)
    (hm :
      (3 / 8 - η) * Real.log n + (1 / 4 + C₃) * Real.log (Real.log n) ^ 2 <
        (0.7216056623106 * Real.sqrt c) * Real.log n) :
    let L := Real.log n
    let X := c * L ^ 2
    let a := NumberTheory.complexJacobiNumeratorCharacter (p * q) (hp.mul hq)
    let b := NumberTheory.complexJacobiNumeratorCharacter (p * r) (hp.mul hr)
    let d := NumberTheory.complexJacobiNumeratorCharacter (q * r) (hq.mul hr)
    let K := HighGaussianKernel.k186
    60 ≤ Real.log X →
      ((∀ l : ℕ, l.Prime → (l : ℝ) ≤ X → PrimeTest.StrongMillerRabinPass n (l : ZMod n)) →
        η * L - C₃ * Real.log L ^ 2 ≤
          (∑' ρ : ℂ, (‖K.zeroTerm a X ρ‖ + (K.zeroTerm a X ρ).re)) +
            (∑' ρ : ℂ, (‖K.zeroTerm b X ρ‖ + (K.zeroTerm b X ρ).re)) +
            (∑' ρ : ℂ, (‖K.zeroTerm d X ρ‖ + (K.zeroTerm d X ρ).re))) →
      HasRejectingPrime n X := by
  intro L X a b d K hx hcredit
  have hL : 1 ≤ L := (by norm_num only : (1 : ℝ) ≤ 2 * 10 ^ 12).trans hlarge
  have hmin := hc.1
  have hc : 0 < c ∧ c ≤ 1 := ⟨lt_of_lt_of_le (by norm_num only) hc.1, hc.2⟩
  have hX₀ : 0 < X := mul_pos hc.1 (pow_pos (zero_lt_one.trans_le hL) _)
  have hpow : Real.exp 60 = Real.exp 10 ^ (6 : ℕ) := by
    rw [← Real.exp_natCast_mul]
    norm_num only
  have hexp : (1000000 : ℝ) ≤ Real.exp 60 := by
    rw [hpow]
    exact
      (by norm_num only : (1000000 : ℝ) ≤ 11 ^ (6 : ℕ)).trans
        (pow_le_pow_left₀ (by norm_num only)
          (by
            simpa only [show (10 : ℝ) + 1 = 11 by norm_num only,
              show (1 : ℝ) + 10 = 11 by norm_num only] using Real.add_one_le_exp 10)
          6)
  have hX := hexp.trans ((Real.le_log_iff_exp_le hX₀).mp hx)
  have hz : (profileCorrectionStart .k186 : ℝ) ≤ 5 + Real.log X := by
    norm_num only [profileCorrectionStart, Rat.cast_ofNat]
    linarith only [hx]
  have hanchor : Real.exp 53 ≤ X :=
    (Real.le_log_iff_exp_le hX₀).mp ((by norm_num only : (53 : ℝ) ≤ 60).trans hx)
  have hlog : Real.log X ≤ 2 * Real.log L := by
    rw [show X = c * L ^ 2 from rfl,
      Real.log_mul hc.1.ne' (pow_pos (zero_lt_one.trans_le hL) 2).ne', Real.log_pow, Nat.cast_ofNat]
    exact add_le_of_nonpos_left (Real.log_nonpos hc.1.le hc.2)
  have h30 :=
    pow_le_pow_left₀ (by norm_num only : (0 : ℝ) ≤ 30)
      (show 30 ≤ Real.log L by linarith only [hlog, hx]) 2
  have hcost : (138 : ℝ) ≤ (11 / 60) * Real.log L ^ 2 := by linarith only [h30]
  have hs : Real.sqrt X = Real.sqrt c * L := by
    rw [show X = c * L ^ 2 from rfl, Real.sqrt_mul hc.1.le, Real.sqrt_sq (zero_le_one.trans hL)]
  by_contra h
  have hpass (l : ℕ) (hl : l.Prime) (hle : (l : ℝ) ≤ X) :
    PrimeTest.StrongMillerRabinPass n (l : ZMod n) :=
    Classical.byContradiction (fun hf ↦ h ⟨l, hl, hle, hf⟩)
  have hcredit := hcredit hpass
  obtain ⟨_, _, _, hχ, _, _, _⟩ := pair_data_of_uniform_pass hn ho hu hprod hp hq hr X hpass
  have hbase :=
    k186_base_loss_quadratic_le hGRH.riemann hχ.1 hχ.2.1 hχ.2.2.1 hχ.2.2.2 hmin hlarge
      (by linarith only [hx])
  have hup :=
    k186_direct_surplus_from hGRH hn ho hu hprod hp hq hr hX (Real.exp_pos 53)
      (by
        rw [Real.log_exp]; norm_num only)
      hanchor hz hpass
  have hf := k186_forward_quadratic_precise hGRH.riemann hc.1 hc.2 hL hx
  dsimp only at hf
  rw [show Real.sqrt (c * L ^ 2) = Real.sqrt c * L from hs] at hf
  dsimp only at hup
  change (3 / 8 - η) * L + (1 / 4 + C₃) * Real.log L ^ 2 < (0.7216056623106 * Real.sqrt c) * L at hm
  nlinarith only [hm, hf, hup, hcredit, hbase, k186_far_tail_budget, hcost]

/-- For either quadratic cutoff under GRH, it suffices to establish the required
phase surplus on the branch where all prime bases through the cutoff pass.
The certified analytic terms charge 24 times the squared iterated logarithm. -/
theorem k186_witness_of_pass_phase (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis)
    {n p q r : ℕ} [NeZero p] [NeZero q] [NeZero r] [NeZero n] [Fact p.Prime] [Fact q.Prime]
    [Fact r.Prime] [Fact (2 < p)] [Fact (2 < q)] [Fact (2 < r)] (hn : 1 < n) (ho : Odd n)
    (hu : UniformKorseltTriple n) (hprod : n = p * q * r) (hp : Odd p) (hq : Odd q) (hr : Odd r)
    {c η S C₃ : ℝ} (hlarge : 2 * 10 ^ 12 ≤ Real.log n) (hC : 0 ≤ 24 + C₃)
    (htarget :
      (c = 0.269999 ∧ η = 1 / 23000 ∧ S = 400000000) ∨ (c = 0.2499 ∧ η = 1 / 70 ∧ S = 2000000))
    (hstart : (S * (24 + C₃)) ^ 2 ≤ Real.log n) :
    let L := Real.log n
    let X := c * L ^ 2
    let a := NumberTheory.complexJacobiNumeratorCharacter (p * q) (hp.mul hq)
    let b := NumberTheory.complexJacobiNumeratorCharacter (p * r) (hp.mul hr)
    let d := NumberTheory.complexJacobiNumeratorCharacter (q * r) (hq.mul hr)
    let K := HighGaussianKernel.k186
    60 ≤ Real.log X →
      ((∀ l : ℕ, l.Prime → (l : ℝ) ≤ X → PrimeTest.StrongMillerRabinPass n (l : ZMod n)) →
        η * L - C₃ * Real.log L ^ 2 ≤
          (∑' ρ : ℂ, (‖K.zeroTerm a X ρ‖ + (K.zeroTerm a X ρ).re)) +
            (∑' ρ : ℂ, (‖K.zeroTerm b X ρ‖ + (K.zeroTerm b X ρ).re)) +
            (∑' ρ : ℂ, (‖K.zeroTerm d X ρ‖ + (K.zeroTerm d X ρ).re))) →
      HasRejectingPrime n X := by
  have hL : 1 ≤ Real.log n := (by norm_num only : (1 : ℝ) ≤ 2 * 10 ^ 12).trans hlarge
  have hm :
    (3 / 8 - η) * Real.log n + (24 + C₃) * Real.log (Real.log n) ^ 2 <
      (0.7216056623106 * Real.sqrt c) * Real.log n := by
    rcases htarget with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact (k186_phase_target_comparisons hC hL).1 hstart
    · exact (k186_phase_target_comparisons hC hL).2 hstart
  have hc : 0.2499 ≤ c ∧ c ≤ 1 := by
    rcases htarget with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ <;> constructor <;> norm_num only
  apply k186_witness_of_phase_margin hGRH hn ho hu hprod hp hq hr hlarge hc
  linarith only [hm, sq_nonneg (Real.log (Real.log (n : ℝ)))]

/-- With the certified finite forward estimate, the analytic loss for either
far phase target costs at most one quarter times the squared iterated
logarithm. This reduces the lower threshold in the phase-surplus criterion. -/
theorem k186_witness_of_pass_phase_precise
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) {n p q r : ℕ} [NeZero p]
    [NeZero q] [NeZero r] [NeZero n] [Fact p.Prime] [Fact q.Prime] [Fact r.Prime] [Fact (2 < p)]
    [Fact (2 < q)] [Fact (2 < r)] (hn : 1 < n) (ho : Odd n) (hu : UniformKorseltTriple n)
    (hprod : n = p * q * r) (hp : Odd p) (hq : Odd q) (hr : Odd r) {c η S C₃ : ℝ}
    (hlarge : 2 * 10 ^ 12 ≤ Real.log n) (hC : 0 ≤ 1 / 4 + C₃)
    (htarget : (c = 0.269999 ∧ η = 1 / 23000 ∧ S = 12500) ∨ (c = 0.2499 ∧ η = 1 / 70 ∧ S = 63))
    (hstart : (S * (1 / 4 + C₃)) ^ 2 ≤ Real.log n) :
    let L := Real.log n
    let X := c * L ^ 2
    let a := NumberTheory.complexJacobiNumeratorCharacter (p * q) (hp.mul hq)
    let b := NumberTheory.complexJacobiNumeratorCharacter (p * r) (hp.mul hr)
    let d := NumberTheory.complexJacobiNumeratorCharacter (q * r) (hq.mul hr)
    let K := HighGaussianKernel.k186
    60 ≤ Real.log X →
      ((∀ l : ℕ, l.Prime → (l : ℝ) ≤ X → PrimeTest.StrongMillerRabinPass n (l : ZMod n)) →
        η * L - C₃ * Real.log L ^ 2 ≤
          (∑' ρ : ℂ, (‖K.zeroTerm a X ρ‖ + (K.zeroTerm a X ρ).re)) +
            (∑' ρ : ℂ, (‖K.zeroTerm b X ρ‖ + (K.zeroTerm b X ρ).re)) +
            (∑' ρ : ℂ, (‖K.zeroTerm d X ρ‖ + (K.zeroTerm d X ρ).re))) →
      HasRejectingPrime n X := by
  have hc : 0.2499 ≤ c ∧ c ≤ 1 := by
    rcases htarget with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ <;> constructor <;> norm_num only
  apply k186_witness_of_phase_margin hGRH hn ho hu hprod hp hq hr hlarge hc
  rcases htarget with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact (k186_phase_far_comparisons hC hlarge).1 hstart
  · exact (k186_phase_far_comparisons hC hlarge).2 hstart

/-- At either quadratic phase target, the certified forward and direct error budgets
charge a combined coefficient of 24 against the square of the iterated logarithm.
For a sufficiently large uniform triple under GRH, a phase surplus meeting the
stated lower bound then gives a rejecting prime by the target cutoff. -/
theorem k186_witness_of_certified_budgets
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) {n p q r : ℕ} [NeZero p]
    [NeZero q] [NeZero r] [NeZero n] [Fact p.Prime] [Fact q.Prime] [Fact r.Prime] [Fact (2 < p)]
    [Fact (2 < q)] [Fact (2 < r)] (hn : 1 < n) (ho : Odd n) (hu : UniformKorseltTriple n)
    (hprod : n = p * q * r) (hp : Odd p) (hq : Odd q) (hr : Odd r) {c η S C₃ : ℝ}
    (hlarge : 2 * 10 ^ 12 ≤ Real.log n) (hC : 0 ≤ 24 + C₃)
    (htarget :
      (c = 0.269999 ∧ η = 1 / 23000 ∧ S = 400000000) ∨ (c = 0.2499 ∧ η = 1 / 70 ∧ S = 2000000))
    (hstart : (S * (24 + C₃)) ^ 2 ≤ Real.log n) :
    let L := Real.log n
    let X := c * L ^ 2
    let a := NumberTheory.complexJacobiNumeratorCharacter (p * q) (hp.mul hq)
    let b := NumberTheory.complexJacobiNumeratorCharacter (p * r) (hp.mul hr)
    let d := NumberTheory.complexJacobiNumeratorCharacter (q * r) (hq.mul hr)
    let K := HighGaussianKernel.k186
    60 ≤ Real.log X →
      η * L - C₃ * Real.log L ^ 2 ≤
        (∑' ρ : ℂ, (‖K.zeroTerm a X ρ‖ + (K.zeroTerm a X ρ).re)) +
          (∑' ρ : ℂ, (‖K.zeroTerm b X ρ‖ + (K.zeroTerm b X ρ).re)) +
          (∑' ρ : ℂ, (‖K.zeroTerm d X ρ‖ + (K.zeroTerm d X ρ).re)) →
      HasRejectingPrime n X := by
  intro L X a b d K hx hcredit
  exact
    k186_witness_of_pass_phase hGRH hn ho hu hprod hp hq hr hlarge hC htarget hstart hx
      (fun _ ↦ hcredit)

/-- At either quadratic cutoff under GRH, a lower bound for the weighted mass of
zeros in the phase window gives a rejecting prime. Absolute summability and the
pointwise window inequality convert this mass to the required phase surplus. -/
theorem k186_witness_of_phase_window_mass
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) {n p q r : ℕ} [NeZero p]
    [NeZero q] [NeZero r] [NeZero n] [Fact p.Prime] [Fact q.Prime] [Fact r.Prime] [Fact (2 < p)]
    [Fact (2 < q)] [Fact (2 < r)] (hn : 1 < n) (ho : Odd n) (hu : UniformKorseltTriple n)
    (hprod : n = p * q * r) (hp : Odd p) (hq : Odd q) (hr : Odd r) {c η S C₃ : ℝ} (δ : ℝ)
    (hlarge : 2 * 10 ^ 12 ≤ Real.log n) (hC : 0 ≤ 24 + C₃)
    (htarget :
      (c = 0.269999 ∧ η = 1 / 23000 ∧ S = 400000000) ∨ (c = 0.2499 ∧ η = 1 / 70 ∧ S = 2000000))
    (hstart : (S * (24 + C₃)) ^ 2 ≤ Real.log n) :
    let L := Real.log n
    let X := c * L ^ 2
    let a := NumberTheory.complexJacobiNumeratorCharacter (p * q) (hp.mul hq)
    let b := NumberTheory.complexJacobiNumeratorCharacter (p * r) (hp.mul hr)
    let d := NumberTheory.complexJacobiNumeratorCharacter (q * r) (hq.mul hr)
    let K := HighGaussianKernel.k186
    let mass := fun z : ℂ → ℂ ↦
      ∑' ρ : ℂ, ({i | δ * ‖z i‖ ≤ ‖z i‖ + (z i).re} : Set ℂ).indicator (fun i ↦ ‖z i‖) ρ
    60 ≤ Real.log X →
      ((∀ l : ℕ, l.Prime → (l : ℝ) ≤ X → PrimeTest.StrongMillerRabinPass n (l : ZMod n)) →
        η * L - C₃ * Real.log L ^ 2 ≤
          δ * (mass (K.zeroTerm a X) + mass (K.zeroTerm b X) + mass (K.zeroTerm d X))) →
      HasRejectingPrime n X := by
  intro L X a b d K mass hx hm
  apply k186_witness_of_pass_phase hGRH hn ho hu hprod hp hq hr hlarge hC htarget hstart hx
  intro hpass
  obtain ⟨hab, had, hbd, ha, hb, hd, _⟩ := pair_data_of_uniform_pass hn ho hu hprod hp hq hr X hpass
  have hc : 0 < c := by rcases htarget with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ <;> norm_num only
  have hL : 0 < L := (by norm_num only : (0 : ℝ) < 2 * 10 ^ 12).trans_le hlarge
  have hX : 0 < X := mul_pos hc (pow_pos hL 2)
  have hwindow {m : ℕ} [NeZero m] (hm : 2 ≤ m) {χ : DirichletCharacter ℂ m} (hp : χ.IsPrimitive)
    (hn : χ ≠ 1) :
    δ * mass (K.zeroTerm χ X) ≤ ∑' ρ : ℂ, (‖K.zeroTerm χ X ρ‖ + (K.zeroTerm χ X ρ).re) :=
    phase_surplus_ge_complex_mass _ _ δ (high_gaussian_zero_summable K hm hGRH hp hn hX).norm
      (fun _ hi ↦ hi)
  have hmass := hm hpass
  rw [mul_add, mul_add] at hmass
  exact
    hmass.trans
      (add_le_add (add_le_add (hwindow hab ha.1 ha.2.1) (hwindow had hb.1 hb.2.1))
        (hwindow hbd hd.1 hd.2.1))

/-- At either quadratic cutoff under GRH, a lower bound for the sum of normalized
squared imaginary zero terms supplies the phase surplus and hence a rejecting prime.
The bound is needed only when all prime bases through the cutoff pass. -/
theorem k186_witness_of_im_energy (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis)
    {n p q r : ℕ} [NeZero p] [NeZero q] [NeZero r] [NeZero n] [Fact p.Prime] [Fact q.Prime]
    [Fact r.Prime] [Fact (2 < p)] [Fact (2 < q)] [Fact (2 < r)] (hn : 1 < n) (ho : Odd n)
    (hu : UniformKorseltTriple n) (hprod : n = p * q * r) (hp : Odd p) (hq : Odd q) (hr : Odd r)
    {c η S C₃ : ℝ} (hlarge : 2 * 10 ^ 12 ≤ Real.log n) (hC : 0 ≤ 24 + C₃)
    (htarget :
      (c = 0.269999 ∧ η = 1 / 23000 ∧ S = 400000000) ∨ (c = 0.2499 ∧ η = 1 / 70 ∧ S = 2000000))
    (hstart : (S * (24 + C₃)) ^ 2 ≤ Real.log n) :
    let L := Real.log n
    let X := c * L ^ 2
    let a := NumberTheory.complexJacobiNumeratorCharacter (p * q) (hp.mul hq)
    let b := NumberTheory.complexJacobiNumeratorCharacter (p * r) (hp.mul hr)
    let d := NumberTheory.complexJacobiNumeratorCharacter (q * r) (hq.mul hr)
    let K := HighGaussianKernel.k186
    let energy := fun z : ℂ → ℂ ↦ ∑' ρ : ℂ, (z ρ).im ^ 2 / (2 * ‖z ρ‖)
    60 ≤ Real.log X →
      ((∀ l : ℕ, l.Prime → (l : ℝ) ≤ X → PrimeTest.StrongMillerRabinPass n (l : ZMod n)) →
        η * L - C₃ * Real.log L ^ 2 ≤
          energy (K.zeroTerm a X) + energy (K.zeroTerm b X) + energy (K.zeroTerm d X)) →
      HasRejectingPrime n X := by
  intro L X a b d K energy hx hm
  apply k186_witness_of_pass_phase hGRH hn ho hu hprod hp hq hr hlarge hC htarget hstart hx
  intro hpass
  obtain ⟨hab, had, hbd, ha, hb, hd, _⟩ := pair_data_of_uniform_pass hn ho hu hprod hp hq hr X hpass
  have hc : 0 < c := by rcases htarget with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ <;> norm_num only
  have hL : 0 < L := (by norm_num only : (0 : ℝ) < 2 * 10 ^ 12).trans_le hlarge
  have hX : 0 < X := mul_pos hc (pow_pos hL 2)
  have henergy {m : ℕ} [NeZero m] (hm : 2 ≤ m) {χ : DirichletCharacter ℂ m} (hp : χ.IsPrimitive)
    (hn : χ ≠ 1) :
    energy (K.zeroTerm χ X) ≤ ∑' ρ : ℂ, (‖K.zeroTerm χ X ρ‖ + (K.zeroTerm χ X ρ).re) :=
    phase_surplus_ge_im_energy _ (high_gaussian_zero_summable K hm hGRH hp hn hX).norm
  have hmass := hm hpass
  exact
    hmass.trans
      (add_le_add (add_le_add (henergy hab ha.1 ha.2.1) (henergy had hb.1 hb.2.1))
        (henergy hbd hd.1 hd.2.1))

/-- Under GRH, a lower bound on absolute zero mass minus the real doubled-phase
sum supplies a rejecting prime at either quadratic cutoff. The margin is
four times the normalized imaginary energy on the branch where all bases pass. -/
theorem k186_witness_of_second_harmonic
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) {n p q r : ℕ} [NeZero p]
    [NeZero q] [NeZero r] [NeZero n] [Fact p.Prime] [Fact q.Prime] [Fact r.Prime] [Fact (2 < p)]
    [Fact (2 < q)] [Fact (2 < r)] (hn : 1 < n) (ho : Odd n) (hu : UniformKorseltTriple n)
    (hprod : n = p * q * r) (hp : Odd p) (hq : Odd q) (hr : Odd r) {c η S C₃ : ℝ}
    (hlarge : 2 * 10 ^ 12 ≤ Real.log n) (hC : 0 ≤ 24 + C₃)
    (htarget :
      (c = 0.269999 ∧ η = 1 / 23000 ∧ S = 400000000) ∨ (c = 0.2499 ∧ η = 1 / 70 ∧ S = 2000000))
    (hstart : (S * (24 + C₃)) ^ 2 ≤ Real.log n) :
    let L := Real.log n
    let X := c * L ^ 2
    let a := NumberTheory.complexJacobiNumeratorCharacter (p * q) (hp.mul hq)
    let b := NumberTheory.complexJacobiNumeratorCharacter (p * r) (hp.mul hr)
    let d := NumberTheory.complexJacobiNumeratorCharacter (q * r) (hq.mul hr)
    let K := HighGaussianKernel.k186
    let margin := fun z : ℂ → ℂ ↦ (∑' ρ : ℂ, ‖z ρ‖) - (∑' ρ : ℂ, phaseDouble (z ρ)).re
    60 ≤ Real.log X →
      ((∀ l : ℕ, l.Prime → (l : ℝ) ≤ X → PrimeTest.StrongMillerRabinPass n (l : ZMod n)) →
        4 * (η * L - C₃ * Real.log L ^ 2) ≤
          margin (K.zeroTerm a X) + margin (K.zeroTerm b X) + margin (K.zeroTerm d X)) →
      HasRejectingPrime n X := by
  intro L X a b d K margin hx hm
  apply k186_witness_of_im_energy hGRH hn ho hu hprod hp hq hr hlarge hC htarget hstart hx
  intro hpass
  obtain ⟨hab, had, hbd, ha, hb, hd, _⟩ := pair_data_of_uniform_pass hn ho hu hprod hp hq hr X hpass
  have hc : 0 < c := by rcases htarget with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ <;> norm_num only
  have hL : 0 < L := (by norm_num only : (0 : ℝ) < 2 * 10 ^ 12).trans_le hlarge
  have hX : 0 < X := mul_pos hc (pow_pos hL 2)
  have hsum {m : ℕ} [NeZero m] (hm : 2 ≤ m) {χ : DirichletCharacter ℂ m} (hp : χ.IsPrimitive)
    (hn : χ ≠ 1) :
    (∑' ρ : ℂ, (K.zeroTerm χ X ρ).im ^ 2 / (2 * ‖K.zeroTerm χ X ρ‖)) =
      margin (K.zeroTerm χ X) / 4 :=
    tsum_im_energy_eq_phaseDouble _ (high_gaussian_zero_summable K hm hGRH hp hn hX).norm
  dsimp only
  rw [hsum hab ha.1 ha.2.1, hsum had hb.1 hb.2.1, hsum hbd hd.1 hd.2.1]
  linarith only [hm hpass]

/-- At either quadratic cutoff under GRH, a lower bound on the sum of the three
squared-kernel credits gives a rejecting prime. The bound is needed only on the
branch where all prime bases pass, and uses the certified amplitude cap 26/25. -/
theorem k186_witness_of_square_credit (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis)
    {n p q r : ℕ} [NeZero p] [NeZero q] [NeZero r] [NeZero n] [Fact p.Prime] [Fact q.Prime]
    [Fact r.Prime] [Fact (2 < p)] [Fact (2 < q)] [Fact (2 < r)] (hn : 1 < n) (ho : Odd n)
    (hu : UniformKorseltTriple n) (hprod : n = p * q * r) (hp : Odd p) (hq : Odd q) (hr : Odd r)
    {c η S C₃ : ℝ} (hlarge : 2 * 10 ^ 12 ≤ Real.log n) (hC : 0 ≤ 24 + C₃)
    (htarget :
      (c = 0.269999 ∧ η = 1 / 23000 ∧ S = 400000000) ∨ (c = 0.2499 ∧ η = 1 / 70 ∧ S = 2000000))
    (hstart : (S * (24 + C₃)) ^ 2 ≤ Real.log n) :
    let L := Real.log n
    let X := c * L ^ 2
    let a := NumberTheory.complexJacobiNumeratorCharacter (p * q) (hp.mul hq)
    let b := NumberTheory.complexJacobiNumeratorCharacter (p * r) (hp.mul hr)
    let d := NumberTheory.complexJacobiNumeratorCharacter (q * r) (hq.mul hr)
    let K := HighGaussianKernel.k186
    let credit := fun {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m) ↦
      ∑' ρ : ℂ,
        let z := Complex.I * (ρ.im : ℂ)
        let mult := (MeromorphicOn.divisor χ.completedLFunction Set.univ ρ : ℝ)
        mult * ((K.massExtension z).re ^ 2 - (K.phaseKernel z ^ 2 * ((X : ℂ) ^ z) ^ 2).re) /
          (104 / 25)
    60 ≤ Real.log X →
      ((∀ l : ℕ, l.Prime → (l : ℝ) ≤ X → PrimeTest.StrongMillerRabinPass n (l : ZMod n)) →
        η * L - C₃ * Real.log L ^ 2 ≤ credit a + credit b + credit d) →
      HasRejectingPrime n X := by
  intro L X a b d K credit hx hm
  apply k186_witness_of_pass_phase hGRH hn ho hu hprod hp hq hr hlarge hC htarget hstart hx
  intro hpass
  obtain ⟨hab, had, hbd, ha, hb, hd, _⟩ := pair_data_of_uniform_pass hn ho hu hprod hp hq hr X hpass
  have hc : 0 < c := by rcases htarget with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ <;> norm_num only
  have hL : 0 < L := (by norm_num only : (0 : ℝ) < 2 * 10 ^ 12).trans_le hlarge
  have hX : 0 < X := mul_pos hc (pow_pos hL 2)
  have henergy {m : ℕ} [NeZero m] (hm : 2 ≤ m) {χ : DirichletCharacter ℂ m} (hp : χ.IsPrimitive)
    (hn : χ ≠ 1) : credit χ ≤ ∑' ρ : ℂ, (‖K.zeroTerm χ X ρ‖ + (K.zeroTerm χ X ρ).re) :=
    k186_square_credit hm hGRH hp hn hX
  have hmass := hm hpass
  exact
    hmass.trans
      (add_le_add (add_le_add (henergy hab ha.1 ha.2.1) (henergy had hb.1 hb.2.1))
        (henergy hbd hd.1 hd.2.1))

/-- A uniform additive constant suffices to turn the finite squared-kernel
Mangoldt lower bound into a rejecting prime for either planned quadratic cutoff.
The slope is the required phase credit scaled by 104/25, less the combined
conductor slope 11/50. -/
theorem k186_witness_of_square_arithmetic :
    ∃ C : ℝ,
      0 ≤ C ∧
        ∀ (_hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) {n p q r : ℕ} [NeZero p]
          [NeZero q] [NeZero r] [NeZero n] [Fact p.Prime] [Fact q.Prime] [Fact r.Prime]
          [Fact (2 < p)] [Fact (2 < q)] [Fact (2 < r)] (_hn : 1 < n) (_ho : Odd n)
          (_hu : UniformKorseltTriple n) (_hprod : n = p * q * r) (hp : Odd p) (hq : Odd q)
          (hr : Odd r) {c η S C₃ : ℝ} (_hlarge : 2 * 10 ^ 12 ≤ Real.log n) (_hC : 0 ≤ 24 + C₃)
          (_htarget :
            (c = 0.269999 ∧ η = 1 / 23000 ∧ S = 400000000) ∨
              (c = 0.2499 ∧ η = 1 / 70 ∧ S = 2000000))
          (_hstart : (S * (24 + C₃)) ^ 2 ≤ Real.log n),
          let L := Real.log n
          let X := c * L ^ 2
          let a := NumberTheory.complexJacobiNumeratorCharacter (p * q) (hp.mul hq)
          let b := NumberTheory.complexJacobiNumeratorCharacter (p * r) (hp.mul hr)
          let d := NumberTheory.complexJacobiNumeratorCharacter (q * r) (hq.mul hr)
          let K := HighGaussianKernel.k186
          60 ≤ Real.log X →
            ((∀ l : ℕ, l.Prime → (l : ℝ) ≤ X → PrimeTest.StrongMillerRabinPass n (l : ZMod n)) →
              ((104 / 25) * η - 11 / 50) * L - (104 / 25) * C₃ * Real.log L ^ 2 + 3 * C ≤
                (squareKernelArithmetic K a X).re + (squareKernelArithmetic K b X).re +
                  (squareKernelArithmetic K d X).re) →
            HasRejectingPrime n X := by
  obtain ⟨C, hC₀, hphase⟩ := k186_phase_credit_of_arithmetic
  refine ⟨C, hC₀, ?_⟩
  intro hGRH n p q r _ _ _ _ _ _ _ _ _ _ hn ho hu hprod hp hq hr c η S C₃ hlarge hC htarget hstart L
    X a b d K hx harith
  apply k186_witness_of_pass_phase hGRH hn ho hu hprod hp hq hr hlarge hC htarget hstart hx
  intro hpass
  obtain ⟨hab, had, hbd, ha, hb, hd, _⟩ := pair_data_of_uniform_pass hn ho hu hprod hp hq hr X hpass
  have hc : 0.2499 ≤ c := by rcases htarget with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ <;> norm_num only
  have hL : 1 ≤ L := (by norm_num only : (1 : ℝ) ≤ 2 * 10 ^ 12).trans hlarge
  have hLX : L ≤ X := by
    have h₁ := mul_le_mul_of_nonneg_right hc (sq_nonneg L)
    have h₂ :=
      mul_nonneg (show 0 ≤ L from zero_le_one.trans hL)
        (show 0 ≤ 0.2499 * L - 1 by linarith only [hlarge])
    change L ≤ c * L ^ 2
    nlinarith only [h₁, h₂]
  have hp₀ : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hq₀ : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hr₀ : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne r)
  have hlog : L = Real.log p + Real.log q + Real.log r := by
    dsimp only [L]
    rw [hprod, Nat.cast_mul, Nat.cast_mul, Real.log_mul (mul_ne_zero hp₀ hq₀) hr₀,
      Real.log_mul hp₀ hq₀]
  have hpq : Real.log (p * q : ℕ) = Real.log p + Real.log q := by
    rw [Nat.cast_mul, Real.log_mul hp₀ hq₀]
  have hpr : Real.log (p * r : ℕ) = Real.log p + Real.log r := by
    rw [Nat.cast_mul, Real.log_mul hp₀ hr₀]
  have hqr : Real.log (q * r : ℕ) = Real.log q + Real.log r := by
    rw [Nat.cast_mul, Real.log_mul hq₀ hr₀]
  have hnon (m : ℕ) [NeZero m] : 0 ≤ Real.log m :=
    Real.log_nonneg (Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (NeZero.ne m)))
  have hcut (m : ℕ) [NeZero m] (hm : Real.log m ≤ L) : ‖Complex.log (m : ℂ)‖ ≤ X := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg m), Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (hnon m)]
    exact hm.trans hLX
  have h₁ :=
    hphase hab hGRH ha.1 ha.2.1 (hL.trans hLX) (hcut (p * q) (by linarith only [hlog, hpq, hnon r]))
  have h₂ :=
    hphase had hGRH hb.1 hb.2.1 (hL.trans hLX) (hcut (p * r) (by linarith only [hlog, hpr, hnon q]))
  have h₃ :=
    hphase hbd hGRH hd.1 hd.2.1 (hL.trans hLX) (hcut (q * r) (by linarith only [hlog, hqr, hnon p]))
  linarith only [harith hpass, h₁, h₂, h₃, hlog, hpq, hpr, hqr]

/-- The correction to the squared-kernel arithmetic sum on primes above
the original cutoff, before accounting for ramified prime squares. -/
noncomputable def k186SquarePrimeCorrection {q : ℕ} (χ : DirichletCharacter ℂ q) (X : ℝ) : ℂ :=
  let K := HighGaussianKernel.k186
  let s := Finset.Ioc 0 ⌊X ^ 2 * Real.exp 10⌋₊
  ∑ p ∈ s.filter (fun p : ℕ ↦ p.Prime ∧ X < (p : ℝ)),
    ((ArithmeticFunction.vonMangoldt p / Real.sqrt p : ℝ) : ℂ) * (χ p - 1) *
      Analysis.inverseMellin (fun z ↦ K.phaseKernel z ^ 2) 0 ((p : ℝ) / X ^ 2)

/-- Once the higher prime powers are accounted for, one character's
arithmetic sum differs from the principal and prime terms by a small
ramified-square correction. -/
theorem k186_square_prime_error {q : ℕ} (hq : q ≠ 0) (χ : DirichletCharacter ℂ q) (hi : χ⁻¹ = χ)
    {X : ℝ} (hX : Real.exp 10 ≤ X) (hsmall : ∀ p : ℕ, p.Prime → (p : ℝ) ≤ X → χ p = 1) :
    ‖squareKernelArithmetic .k186 χ X -
          squareKernelArithmetic .k186 (1 : DirichletCharacter ℂ 1) X -
          k186SquarePrimeCorrection χ X‖ ≤
      (39 / 200) * Real.log q / X := by
  have h := k186_square_prime_residual hq χ hi hX hsmall
  unfold squareKernelArithmetic k186SquarePrimeCorrection
  dsimp only at h ⊢
  simp only [MulChar.one_apply (isUnit_of_subsingleton (_ : ZMod 1)), mul_one]
  exact h

/-- For a passing uniform triple, the three squared-kernel arithmetic
sums are bounded below by three principal sums plus the prime corrections.
The three ramified errors total at most 39 log(n)/(100 X). -/
theorem k186_three_prime_arithmetic {n p q r : ℕ} [NeZero n] [NeZero p] [NeZero q] [NeZero r]
    [Fact p.Prime] [Fact q.Prime] [Fact r.Prime] [Fact (2 < p)] [Fact (2 < q)] [Fact (2 < r)]
    (hn : 1 < n) (ho : Odd n) (hu : UniformKorseltTriple n) (hprod : n = p * q * r) (hp : Odd p)
    (hq : Odd q) (hr : Odd r) {X : ℝ} (hX : Real.exp 10 ≤ X)
    (hpass : ∀ l : ℕ, l.Prime → (l : ℝ) ≤ X → PrimeTest.StrongMillerRabinPass n (l : ZMod n)) :
    let a := NumberTheory.complexJacobiNumeratorCharacter (p * q) (hp.mul hq)
    let b := NumberTheory.complexJacobiNumeratorCharacter (p * r) (hp.mul hr)
    let d := NumberTheory.complexJacobiNumeratorCharacter (q * r) (hq.mul hr)
    let K := HighGaussianKernel.k186
    3 * (squareKernelArithmetic K (1 : DirichletCharacter ℂ 1) X).re +
          (k186SquarePrimeCorrection a X).re +
          (k186SquarePrimeCorrection b X).re +
          (k186SquarePrimeCorrection d X).re -
        (39 / 100) * Real.log n / X ≤
      (squareKernelArithmetic K a X).re + (squareKernelArithmetic K b X).re +
        (squareKernelArithmetic K d X).re := by
  intro a b d K
  obtain ⟨_, _, _, ha, hb, hd, hsmall⟩ := pair_data_of_uniform_pass hn ho hu hprod hp hq hr X hpass
  have h₁ :=
    k186_square_prime_error (NeZero.ne (p * q)) a ha.2.2.1 hX (fun l hl hlX ↦ (hsmall l hl hlX).1)
  have h₂ :=
    k186_square_prime_error (NeZero.ne (p * r)) b hb.2.2.1 hX (fun l hl hlX ↦ (hsmall l hl hlX).2.1)
  have h₃ :=
    k186_square_prime_error (NeZero.ne (q * r)) d hd.2.2.1 hX (fun l hl hlX ↦ (hsmall l hl hlX).2.2)
  have hreal (z : ℂ) : -‖z‖ ≤ z.re := (neg_le_neg (Complex.abs_re_le_norm z)).trans (neg_abs_le _)
  have h₁ := (neg_le_neg h₁).trans (hreal _)
  have h₂ := (neg_le_neg h₂).trans (hreal _)
  have h₃ := (neg_le_neg h₃).trans (hreal _)
  have hp₀ : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hq₀ : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hr₀ : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne r)
  have hlog :
    Real.log (p * q : ℕ) + Real.log (p * r : ℕ) + Real.log (q * r : ℕ) = 2 * Real.log n := by
    rw [hprod, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul]
    rw [Real.log_mul hp₀ hq₀, Real.log_mul hp₀ hr₀, Real.log_mul hq₀ hr₀,
      Real.log_mul (mul_ne_zero hp₀ hq₀) hr₀, Real.log_mul hp₀ hq₀]
    ring
  have hlogs := congrArg (fun y : ℝ ↦ (39 / 200) * y / X) hlog
  simp only [Complex.sub_re] at h₁ h₂ h₃
  dsimp only [K]
  simp only [div_eq_mul_inv] at h₁ h₂ h₃ hlogs ⊢
  nlinarith only [h₁, h₂, h₃, hlogs]

end PseudoPrime.PrimeTestBounds.MillerRabin
