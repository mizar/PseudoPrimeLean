/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianK186AbelBudget
public import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianK186CompCert
public import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianK186PhaseMoment
public import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianHighSquareKernel
import all PseudoPrime.PrimeTestBounds.MillerRabin.GaussianHighSquareKernel

public import PseudoPrime.PrimeTestBounds.MillerRabin.UniformZeroPhase
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformWideWindow
import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianDirectMiddleWitness
public import PseudoPrime.PrimeTestBounds.MillerRabin.UniformPairEuler
import all PseudoPrime.LLS.PaperStatements.ShiftedPoleArithmetic
public import PseudoPrime.AnalyticNumberTheory.Arithmetic.CharacterLogIntegral
public import PseudoPrime.AnalyticNumberTheory.DirichletLFunction.ShortIntervalPsiGRH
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
    (hlarge : 2 * 10 ^ 12 ≤ Real.log n) (hc : 0.245 ≤ c ∧ c ≤ 1)
    (hm :
      (3 / 8 - η) * Real.log n + (11 / 50 + C₃) * Real.log (Real.log n) ^ 2 <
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
  have hcost : (138 : ℝ) ≤ (23 / 150) * Real.log L ^ 2 := by linarith only [h30]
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
  change _ < (0.7216056623106 * Real.sqrt c) * L at hm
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
  have hc : 0.245 ≤ c ∧ c ≤ 1 := by
    rcases htarget with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ <;> constructor <;> norm_num only
  apply k186_witness_of_phase_margin hGRH hn ho hu hprod hp hq hr hlarge hc
  linarith only [hm, sq_nonneg (Real.log (Real.log (n : ℝ)))]

/-- With the certified finite forward estimate, the analytic loss for either
far phase target costs at most 11/50 times the squared iterated
logarithm. This reduces the lower threshold in the phase-surplus criterion. -/
theorem k186_witness_of_pass_phase_precise
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) {n p q r : ℕ} [NeZero p]
    [NeZero q] [NeZero r] [NeZero n] [Fact p.Prime] [Fact q.Prime] [Fact r.Prime] [Fact (2 < p)]
    [Fact (2 < q)] [Fact (2 < r)] (hn : 1 < n) (ho : Odd n) (hu : UniformKorseltTriple n)
    (hprod : n = p * q * r) (hp : Odd p) (hq : Odd q) (hr : Odd r) {c η S C₃ : ℝ}
    (hlarge : 2 * 10 ^ 12 ≤ Real.log n) (hC : 0 ≤ 11 / 50 + C₃)
    (htarget : (c = 0.269999 ∧ η = 1 / 23000 ∧ S = 10000) ∨ (c = 0.2499 ∧ η = 1 / 70 ∧ S = 50))
    (hstart : (S * (11 / 50 + C₃)) ^ 2 ≤ Real.log n) :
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
  have hc : 0.245 ≤ c ∧ c ≤ 1 := by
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

/-- If the smaller of two K186 cutoffs has enough forward margin, relative
phase separation can supply a rejecting prime by the larger cutoff. The
same cutoff is used for all three pair characters. -/
theorem k186_witness_of_two_phase_windows
    (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) {n p q r : ℕ} [NeZero p] [NeZero q]
    [NeZero r] [NeZero n] [Fact p.Prime] [Fact q.Prime] [Fact r.Prime] [Fact (2 < p)] [Fact (2 < q)]
    [Fact (2 < r)] (hn : 1 < n) (ho : Odd n) (hu : UniformKorseltTriple n) (hprod : n = p * q * r)
    (hp : Odd p) (hq : Odd q) (hr : Odd r) {c t η C₃ δ : ℝ} (ht : t ∈ Set.Ioc 0 1)
    (hc : c ∈ Set.Ioc 0 1) (hct : 0.245 ≤ c * t) (hlarge : 2 * 10 ^ 12 ≤ Real.log n) (s : Set ℂ)
    (hs : ∀ ρ ∈ s, ‖1 + (t : ℂ) ^ (Complex.I * (ρ.im : ℂ))‖ ≤ 2 - δ)
    (hm :
      (3 / 8 - η) * Real.log n + (11 / 50 + C₃) * Real.log (Real.log n) ^ 2 <
        (0.7216056623106 * Real.sqrt (c * t)) * Real.log n) :
    let L := Real.log n
    let X := c * L ^ 2
    let a := NumberTheory.complexJacobiNumeratorCharacter (p * q) (hp.mul hq)
    let b := NumberTheory.complexJacobiNumeratorCharacter (p * r) (hp.mul hr)
    let d := NumberTheory.complexJacobiNumeratorCharacter (q * r) (hq.mul hr)
    let K := HighGaussianKernel.k186
    let mass := fun z : ℂ → ℂ ↦ ∑' i, s.indicator (fun j ↦ ‖z j‖) i
    60 ≤ Real.log (X * t) →
      ((∀ l : ℕ, l.Prime → (l : ℝ) ≤ X → PrimeTest.StrongMillerRabinPass n (l : ZMod n)) →
        2 * (η * L - C₃ * Real.log L ^ 2) ≤
          δ * (mass (K.zeroTerm a X) + mass (K.zeroTerm b X) + mass (K.zeroTerm d X))) →
      HasRejectingPrime n X := by
  intro L X a b d K mass hx hmass
  have hL : 0 < L := (by norm_num only : (0 : ℝ) < 2 * 10 ^ 12).trans_le hlarge
  have hX : 0 < X := mul_pos hc.1 (sq_pos_of_pos hL)
  have hy : X * t ≤ X := mul_le_of_le_one_right hX.le ht.2
  have htc : c * t ≤ c := mul_le_of_le_one_right hc.1.le ht.2
  have hlog : 60 ≤ Real.log X := hx.trans (Real.log_le_log (mul_pos hX ht.1) hy)
  have he : X * t = c * t * L ^ 2 := by
    dsimp only [X]; ring
  by_contra h
  have hpass (l : ℕ) (hl : l.Prime) (hle : (l : ℝ) ≤ X) :
    PrimeTest.StrongMillerRabinPass n (l : ZMod n) :=
    Classical.byContradiction (fun hf ↦ h ⟨l, hl, hle, hf⟩)
  obtain ⟨hpq, hpr, hqr, ha, hb, hd, _⟩ := pair_data_of_uniform_pass hn ho hu hprod hp hq hr X hpass
  have h₁ := high_gaussian_surplus_two_cutoffs K hpq hg ha.1 ha.2.1 hX ht.1 s hs
  have h₂ := high_gaussian_surplus_two_cutoffs K hpr hg hb.1 hb.2.1 hX ht.1 s hs
  have h₃ := high_gaussian_surplus_two_cutoffs K hqr hg hd.1 hd.2.1 hX ht.1 s hs
  let E (y : ℝ) :=
    (∑' ρ : ℂ, (‖K.zeroTerm a y ρ‖ + (K.zeroTerm a y ρ).re)) +
      (∑' ρ : ℂ, (‖K.zeroTerm b y ρ‖ + (K.zeroTerm b y ρ).re)) +
      (∑' ρ : ℂ, (‖K.zeroTerm d y ρ‖ + (K.zeroTerm d y ρ).re))
  have hpair : 2 * (η * L - C₃ * Real.log L ^ 2) ≤ E X + E (X * t) := by
    have hcredit := hmass hpass
    rw [mul_add, mul_add] at hcredit
    dsimp only [E, mass] at hcredit ⊢
    linarith only [hcredit, h₁, h₂, h₃]
  by_cases hcredit : η * L - C₃ * Real.log L ^ 2 ≤ E X
  · have hm' :=
      hm.trans_le
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt htc) (by norm_num only)) hL.le)
    exact
      h
        (k186_witness_of_phase_margin hg hn ho hu hprod hp hq hr hlarge ⟨hct.trans htc, hc.2⟩ hm'
          hlog (fun _ ↦ hcredit))
  · have hcredit' : η * L - C₃ * Real.log L ^ 2 ≤ E (X * t) := by
      linarith only [hpair, lt_of_not_ge hcredit]
    rw [he] at hx hcredit'
    have hw :=
      k186_witness_of_phase_margin hg hn ho hu hprod hp hq hr hlarge ⟨hct, htc.trans hc.2⟩ hm hx
        (fun _ ↦ hcredit')
    exact h (hw.mono (he ▸ hy))

/-- The first symmetric ordinate band for the ratio of two cutoffs. Its
relative rotation has nonpositive real part throughout the band. -/
noncomputable def relativePhaseBand (t : ℝ) : Set ℂ :=
  {ρ | Real.pi / 2 ≤ |Real.log t| * |ρ.im| ∧ |Real.log t| * |ρ.im| ≤ Real.pi + Real.pi / 2}

/-- The continuous K186 kernel mass in the relative phase band is bounded
by `2 (log t)^2 / (3 π)`. This measures how much of the continuous kernel
mass remains available when the two cutoffs are close. -/
theorem relative_phase_band_integral_le {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    (∫ v in {v : ℝ | Complex.I * (v : ℂ) ∈ relativePhaseBand t},
        (HighGaussianKernel.k186.massExtension (Complex.I * (v : ℂ))).re) ≤
      2 * Real.log t ^ 2 / (3 * Real.pi) := by
  let A := Real.pi / (2 * |Real.log t|)
  have hlog : 0 < |Real.log t| := abs_pos.mpr (Real.log_neg ht.1 ht.2).ne
  have hA : 0 < A := div_pos Real.pi_pos (mul_pos (by norm_num only) hlog)
  let s := {v : ℝ | Complex.I * (v : ℂ) ∈ relativePhaseBand t}
  have he :
    s =
      {v : ℝ | Real.pi / 2 ≤ |Real.log t| * |v| ∧ |Real.log t| * |v| ≤ Real.pi + Real.pi / 2} := by
    ext v
    simp only [s, Set.mem_ofPred_eq, relativePhaseBand, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, Complex.ofReal_re, zero_mul, one_mul, zero_add]
  have hmeas : MeasurableSet s := by
    rw [he]
    have h : Continuous (fun v : ℝ ↦ |Real.log t| * |v|) := continuous_const.mul continuous_abs
    exact
      (measurableSet_le measurable_const h.measurable).inter
        (measurableSet_le h.measurable measurable_const)
  have hb (v : ℝ) (hv : v ∈ s) : A ≤ |v| := by
    rw [he, Set.mem_ofPred_eq] at hv
    exact (div_le_iff₀ (mul_pos (by norm_num only) hlog)).mpr (by linarith only [hv.1])
  refine (k186_mass_band_integral_le hA hmeas hb).trans_eq ?_
  dsimp only [A]
  rw [div_pow, mul_pow, sq_abs]
  field_simp [Real.pi_pos.ne', (abs_pos.mp hlog)]
  ring

/-- In the continuous density model with aggregate density `L / π`,
the first symmetric band supplies less credit per unit `L` than the
principal slope loses when moving to the smaller cutoff. This comparison
uses the continuous kernel and does not bound a character's discrete zero sum. -/
theorem k186_band_model_credit_lt {t α c : ℝ} (ht : t ∈ Set.Ioo 0 1) (ht₀ : 9 / 10 ≤ t) (hc : 0 ≤ c)
    (hα : α * Real.sqrt c ≤ 3 / 8) :
    (7 / (24 * Real.pi)) *
        (∫ v in {v : ℝ | Complex.I * (v : ℂ) ∈ relativePhaseBand t},
          (HighGaussianKernel.k186.massExtension (Complex.I * (v : ℂ))).re) <
      3 / 8 - α * Real.sqrt (c * t) := by
  have hlog : |Real.log t| ≤ 10 / 9 * (1 - t) := by
    rw [abs_of_nonpos (Real.log_nonpos ht.1.le ht.2.le), ← Real.log_inv]
    refine (Real.log_le_sub_one_of_pos (inv_pos.mpr ht.1)).trans ?_
    rw [inv_eq_one_div, div_sub_one ht.1.ne']
    exact
      (div_le_iff₀ ht.1).mpr
        (by
          have h := mul_le_mul_of_nonneg_left ht₀ (sub_nonneg.mpr ht.2.le)
          nlinarith only [h])
  have hs := pow_le_pow_left₀ (abs_nonneg _) hlog 2
  rw [sq_abs, mul_pow] at hs
  have hsmall : Real.log t ^ 2 ≤ (10 / 9 : ℝ) ^ 2 * (1 - t) :=
    hs.trans
      (mul_le_mul_of_nonneg_left
        (by
          have h := mul_le_mul_of_nonneg_left (sub_le_self 1 ht.1.le) (sub_nonneg.mpr ht.2.le)
          nlinarith only [h])
        (sq_nonneg _))
  have hp : 0 < Real.pi := Real.pi_pos
  have hpi : (9 : ℝ) ≤ Real.pi ^ 2 := by
    simpa only [show (3 : ℝ) ^ 2 = 9 by norm_num only] using
      pow_le_pow_left₀ (by norm_num only : (0 : ℝ) ≤ 3) Real.pi_gt_three.le 2
  have hcoef : 7 / (36 * Real.pi ^ 2) ≤ (7 / 324 : ℝ) := by
    apply div_le_div_of_nonneg_left (by norm_num only) (by norm_num only)
    linarith only [hpi]
  have hsqrt : 3 / 16 * (1 - t) ≤ 3 / 8 - α * Real.sqrt (c * t) := by
    rw [Real.sqrt_mul hc]
    have ha := mul_le_mul_of_nonneg_right hα (Real.sqrt_nonneg t)
    have hb := sq_nonneg (1 - Real.sqrt t)
    nlinarith only [ha, hb, Real.sq_sqrt ht.1.le]
  calc
    _ ≤ (7 / (24 * Real.pi)) * (2 * Real.log t ^ 2 / (3 * Real.pi)) :=
      mul_le_mul_of_nonneg_left (relative_phase_band_integral_le ht)
        (div_nonneg (by norm_num only) (mul_nonneg (by norm_num only) hp.le))
    _ = (7 / (36 * Real.pi ^ 2)) * Real.log t ^ 2 := by
      field_simp [hp.ne']
      ring
    _ ≤ (7 / 324 : ℝ) * ((10 / 9) ^ 2 * (1 - t)) :=
      mul_le_mul hcoef hsmall (sq_nonneg _) (by norm_num only)
    _ < 3 / 16 * (1 - t) := by
      have h := sub_pos.mpr ht.2
      linarith only [h]
    _ ≤ _ := hsqrt

/-- In the relative phase band, the chord to one is at most `17/12`,
giving the rational separation `7/12` for the two-cutoff argument. -/
theorem relative_phase_band_bound {t : ℝ} (ht : 0 < t) {ρ : ℂ} (hρ : ρ ∈ relativePhaseBand t) :
    ‖1 + (t : ℂ) ^ (Complex.I * (ρ.im : ℂ))‖ ≤ 2 - 7 / 12 := by
  let w := (t : ℂ) ^ (Complex.I * (ρ.im : ℂ))
  have hw : ‖w‖ = 1 := by
    simp only [w, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.mul_re, Complex.I_re,
      Complex.ofReal_im, zero_mul, mul_zero, sub_zero, Real.rpow_zero]
  have hangle : w.re = Real.cos (Real.log t * ρ.im) := by
    dsimp only [w]
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne'), ← Complex.ofReal_log ht.le,
      show (Real.log t : ℂ) * (Complex.I * (ρ.im : ℂ)) = ((Real.log t * ρ.im : ℝ) : ℂ) * Complex.I
        by
        rw [Complex.ofReal_mul]; ring,
      Complex.exp_ofReal_mul_I_re]
  have hcos : w.re ≤ 0 := by
    rw [hangle, ← Real.cos_abs, abs_mul]
    exact Real.cos_nonpos_of_pi_div_two_le_of_le hρ.1 hρ.2
  have hnorm : ‖w‖ ^ 2 = 1 := by rw [hw, one_pow]
  have hsum : ‖1 + w‖ ^ 2 ≤ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply] at hnorm ⊢
    simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, zero_add]
    nlinarith only [hnorm, hcos]
  change ‖1 + w‖ ≤ 2 - 7 / 12
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by norm_num only)
  exact hsum.trans (by norm_num only)

/-- A lower bound for the kernel on a symmetric height interval converts
a difference of completed zero counts into selected relative phase mass.
The lower endpoint is excluded by taking the difference of the two ledgers. -/
theorem relative_phase_mass_ge_count (K : HighGaussianKernel) {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    {χ : DirichletCharacter ℂ q} (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis)
    (hp : χ.IsPrimitive) (hne : χ ≠ 1) {X t A B μ : ℝ} (hX : 0 < X) (hA : 0 ≤ A) (hAB : A ≤ B)
    (hlo : Real.pi / 2 ≤ |Real.log t| * A) (hhi : |Real.log t| * B ≤ Real.pi + Real.pi / 2)
    (hμ : ∀ v : ℝ, A < |v| → |v| ≤ B → μ ≤ (K.massExtension (Complex.I * (v : ℂ))).re) :
    μ *
        (AnalyticNumberTheory.DirichletLFunction.completedZeroCount χ hne (1 / 2) B -
          AnalyticNumberTheory.DirichletLFunction.completedZeroCount χ hne (1 / 2) A) ≤
      ∑' ρ, (relativePhaseBand t).indicator (fun z ↦ ‖K.zeroTerm χ X z‖) ρ := by
  classical
  let Z (T : ℝ) :=
    AnalyticNumberTheory.DirichletLFunction.completedZerosInRectangle χ hne
      (((1 / 2 : ℝ) : ℂ) - T * Complex.I) ((1 : ℂ) + T * Complex.I)
  let m (ρ : ℂ) := (analyticOrderNatAt (DirichletCharacter.completedLFunction χ) ρ : ℝ)
  let f := (relativePhaseBand t).indicator (fun z ↦ ‖K.zeroTerm χ X z‖)
  have hmem {T : ℝ} (hT : 0 ≤ T) (ρ : ℂ) :
    ρ ∈ Z T ↔
      1 / 2 ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| ≤ T ∧ DirichletCharacter.completedLFunction χ ρ = 0 := by
    rw [AnalyticNumberTheory.DirichletLFunction.mem_completedZeroCountRegion_iff
        (by norm_num only : (1 / 2 : ℝ) ≤ 1) hT]
    constructor
    · rintro ⟨h₁, h₂, h₃, h₄, h₅⟩
      exact ⟨h₁, h₂, abs_le.mpr ⟨h₃, h₄⟩, h₅⟩
    · rintro ⟨h₁, h₂, h₃, h₄⟩
      exact ⟨h₁, h₂, (abs_le.mp h₃).1, (abs_le.mp h₃).2, h₄⟩
  have hB := hA.trans hAB
  have hsub : Z A ⊆ Z B := by
    intro ρ hρ
    obtain ⟨h₁, h₂, hi, hz⟩ := (hmem hA ρ).mp hρ
    exact (hmem hB ρ).mpr ⟨h₁, h₂, hi.trans hAB, hz⟩
  have hdiff :
    (∑ ρ ∈ Z B \ Z A, m ρ) =
      AnalyticNumberTheory.DirichletLFunction.completedZeroCount χ hne (1 / 2) B -
        AnalyticNumberTheory.DirichletLFunction.completedZeroCount χ hne (1 / 2) A := by
    change _ = (∑ ρ ∈ Z B, m ρ) - ∑ ρ ∈ Z A, m ρ
    exact eq_sub_of_add_eq (Finset.sum_sdiff hsub)
  rw [← hdiff, Finset.mul_sum]
  have hf := (high_gaussian_zero_summable K hq hg hp hne hX).norm.indicator (relativePhaseBand t)
  refine (Finset.sum_le_sum (g := f) ?_).trans (hf.sum_le_tsum _ (fun ρ _ ↦ ?_))
  · intro ρ hρ
    obtain ⟨hρB, hρA⟩ := Finset.mem_sdiff.mp hρ
    obtain ⟨h₁, h₂, hi, hz⟩ := (hmem hB ρ).mp hρB
    have hIA : A < |ρ.im| := lt_of_not_ge fun h ↦ hρA ((hmem hA ρ).mpr ⟨h₁, h₂, h, hz⟩)
    have hb : ρ ∈ relativePhaseBand t :=
      ⟨hlo.trans (mul_le_mul_of_nonneg_left hIA.le (abs_nonneg _)),
        (mul_le_mul_of_nonneg_left hi (abs_nonneg _)).trans hhi⟩
    change _ ≤ (relativePhaseBand t).indicator _ ρ
    rw [Set.indicator_of_mem hb, high_gaussian_zero_term_norm K hne hX,
      AnalyticNumberTheory.DirichletLFunction.completed_divisor_eq_orderNat hne, Int.cast_natCast]
    rw [mul_comm μ]
    exact mul_le_mul_of_nonneg_left (hμ ρ.im hIA hi) (Nat.cast_nonneg _)
  · change 0 ≤ (relativePhaseBand t).indicator _ ρ
    by_cases hb : ρ ∈ relativePhaseBand t
    · rw [Set.indicator_of_mem hb]
      exact norm_nonneg _
    · rw [Set.indicator_of_notMem hb]

/-- A K186 rejecting prime follows from enough mass in the symmetric
ordinate band, with no phase condition depending on the argument of the kernel. -/
theorem k186_witness_of_ordinate_band (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis)
    {n p q r : ℕ} [NeZero p] [NeZero q] [NeZero r] [NeZero n] [Fact p.Prime] [Fact q.Prime]
    [Fact r.Prime] [Fact (2 < p)] [Fact (2 < q)] [Fact (2 < r)] (hn : 1 < n) (ho : Odd n)
    (hu : UniformKorseltTriple n) (hprod : n = p * q * r) (hp : Odd p) (hq : Odd q) (hr : Odd r)
    {c t η C₃ : ℝ} (ht : t ∈ Set.Ioc 0 1) (hc : c ∈ Set.Ioc 0 1) (hct : 0.245 ≤ c * t)
    (hlarge : 2 * 10 ^ 12 ≤ Real.log n)
    (hm :
      (3 / 8 - η) * Real.log n + (11 / 50 + C₃) * Real.log (Real.log n) ^ 2 <
        (0.7216056623106 * Real.sqrt (c * t)) * Real.log n) :
    let L := Real.log n
    let X := c * L ^ 2
    let a := NumberTheory.complexJacobiNumeratorCharacter (p * q) (hp.mul hq)
    let b := NumberTheory.complexJacobiNumeratorCharacter (p * r) (hp.mul hr)
    let d := NumberTheory.complexJacobiNumeratorCharacter (q * r) (hq.mul hr)
    let K := HighGaussianKernel.k186
    let mass := fun z : ℂ → ℂ ↦ ∑' i, (relativePhaseBand t).indicator (fun j ↦ ‖z j‖) i
    60 ≤ Real.log (X * t) →
      ((∀ l : ℕ, l.Prime → (l : ℝ) ≤ X → PrimeTest.StrongMillerRabinPass n (l : ZMod n)) →
        2 * (η * L - C₃ * Real.log L ^ 2) ≤
          7 / 12 * (mass (K.zeroTerm a X) + mass (K.zeroTerm b X) + mass (K.zeroTerm d X))) →
      HasRejectingPrime n X := by
  exact
    k186_witness_of_two_phase_windows hg hn ho hu hprod hp hq hr ht hc hct hlarge
      (relativePhaseBand t) (fun _ hρ ↦ relative_phase_band_bound ht.1 hρ) hm

/-- The multiplicity count in the symmetric height interval `A < |Im ρ| ≤ B`,
restricted to the completed zero ledgers starting at real part one half. -/
noncomputable def phaseBandCount {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m) (hne : χ ≠ 1)
    (A B : ℝ) : ℝ :=
  AnalyticNumberTheory.DirichletLFunction.completedZeroCount χ hne (1 / 2) B -
    AnalyticNumberTheory.DirichletLFunction.completedZeroCount χ hne (1 / 2) A

/-- A lower bound on the three ordinary rectangular count differences,
together with a pointwise kernel floor in their height band, suffices for
the K186 two-cutoff witness under the forward margin at the smaller cutoff. -/
theorem k186_witness_of_band_count (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis)
    {n p q r : ℕ} [NeZero p] [NeZero q] [NeZero r] [NeZero n] [Fact p.Prime] [Fact q.Prime]
    [Fact r.Prime] [Fact (2 < p)] [Fact (2 < q)] [Fact (2 < r)] (hn : 1 < n) (ho : Odd n)
    (hu : UniformKorseltTriple n) (hprod : n = p * q * r) (hp : Odd p) (hq : Odd q) (hr : Odd r)
    {c t η C₃ A B μ : ℝ} (ht : t ∈ Set.Ioc 0 1) (hc : c ∈ Set.Ioc 0 1) (hct : 0.245 ≤ c * t)
    (hlarge : 2 * 10 ^ 12 ≤ Real.log n) (hA : 0 ≤ A) (hAB : A ≤ B)
    (hlo : Real.pi / 2 ≤ |Real.log t| * A) (hhi : |Real.log t| * B ≤ Real.pi + Real.pi / 2)
    (hμ :
      ∀ v : ℝ,
        A < |v| → |v| ≤ B → μ ≤ (HighGaussianKernel.k186.massExtension (Complex.I * (v : ℂ))).re)
    (hm :
      (3 / 8 - η) * Real.log n + (11 / 50 + C₃) * Real.log (Real.log n) ^ 2 <
        (0.7216056623106 * Real.sqrt (c * t)) * Real.log n) :
    let L := Real.log n
    let X := c * L ^ 2
    let a := NumberTheory.complexJacobiNumeratorCharacter (p * q) (hp.mul hq)
    let b := NumberTheory.complexJacobiNumeratorCharacter (p * r) (hp.mul hr)
    let d := NumberTheory.complexJacobiNumeratorCharacter (q * r) (hq.mul hr)
    60 ≤ Real.log (X * t) →
      ((∀ l : ℕ, l.Prime → (l : ℝ) ≤ X → PrimeTest.StrongMillerRabinPass n (l : ZMod n)) →
        ∀ (ha : a ≠ 1) (hb : b ≠ 1) (hd : d ≠ 1),
          2 * (η * L - C₃ * Real.log L ^ 2) ≤
            7 / 12 *
              (μ * (phaseBandCount a ha A B + phaseBandCount b hb A B + phaseBandCount d hd A B))) →
      HasRejectingPrime n X := by
  intro L X a b d hx hcount
  apply k186_witness_of_ordinate_band hg hn ho hu hprod hp hq hr ht hc hct hlarge hm hx
  intro hpass
  have hL : 0 < L := (by norm_num only : (0 : ℝ) < 2 * 10 ^ 12).trans_le hlarge
  have hX : 0 < X := mul_pos hc.1 (sq_pos_of_pos hL)
  obtain ⟨hpq, hpr, hqr, ha, hb, hd, _⟩ := pair_data_of_uniform_pass hn ho hu hprod hp hq hr X hpass
  have h₁ := relative_phase_mass_ge_count .k186 hpq hg ha.1 ha.2.1 hX hA hAB hlo hhi hμ
  have h₂ := relative_phase_mass_ge_count .k186 hpr hg hb.1 hb.2.1 hX hA hAB hlo hhi hμ
  have h₃ := relative_phase_mass_ge_count .k186 hqr hg hd.1 hd.2.1 hX hA hAB hlo hhi hμ
  apply (hcount hpass ha.2.1 hb.2.1 hd.2.1).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num only)
  rw [mul_add, mul_add]
  exact add_le_add (add_le_add h₁ h₂) h₃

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

/-- The square-kernel reduction uses any error budget at least 11/50,
with the same conductor slope and uniform additive constant. -/
private theorem k186_witness_of_square_budget {E : ℝ} (hE : 11 / 50 ≤ E) :
    ∃ C : ℝ,
      0 ≤ C ∧
        ∀ (_hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) {n p q r : ℕ} [NeZero p]
          [NeZero q] [NeZero r] [NeZero n] [Fact p.Prime] [Fact q.Prime] [Fact r.Prime]
          [Fact (2 < p)] [Fact (2 < q)] [Fact (2 < r)] (_hn : 1 < n) (_ho : Odd n)
          (_hu : UniformKorseltTriple n) (_hprod : n = p * q * r) (hp : Odd p) (hq : Odd q)
          (hr : Odd r) {c η S C₃ : ℝ} (_hlarge : 2 * 10 ^ 12 ≤ Real.log n) (_hC : 0 ≤ E + C₃)
          (_htarget :
            (c = 0.269999 ∧ η = 1 / 23000 ∧ 10000 ≤ S) ∨ (c = 0.2499 ∧ η = 1 / 70 ∧ 50 ≤ S))
          (_hstart : (S * (E + C₃)) ^ 2 ≤ Real.log n),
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
  have hL₁ : 1 ≤ L := (by norm_num only : (1 : ℝ) ≤ 2 * 10 ^ 12).trans hlarge
  have hm : (3 / 8 - η) * L + (E + C₃) * Real.log L ^ 2 < (0.7216056623106 * Real.sqrt c) * L := by
    rcases htarget with ⟨rfl, rfl, hS⟩ | ⟨rfl, rfl, hS⟩
    · apply (k186_phase_far_comparisons hC hlarge).1
      exact (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hS hC) 2).trans hstart
    · apply (k186_phase_far_comparisons hC hlarge).2
      exact (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hS hC) 2).trans hstart
  have hm' :
    (3 / 8 - η) * L + (11 / 50 + C₃) * Real.log L ^ 2 < (0.7216056623106 * Real.sqrt c) * L := by
    have hb := mul_le_mul_of_nonneg_right (add_le_add_right hE C₃) (sq_nonneg (Real.log L))
    linarith only [hm, hb]
  have hc' : 0.245 ≤ c ∧ c ≤ 1 := by
    rcases htarget with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ <;> constructor <;> norm_num only
  apply k186_witness_of_phase_margin hGRH hn ho hu hprod hp hq hr hlarge hc' hm' hx
  intro hpass
  obtain ⟨hab, had, hbd, ha, hb, hd, _⟩ := pair_data_of_uniform_pass hn ho hu hprod hp hq hr X hpass
  have hc : 0.2499 ≤ c := by rcases htarget with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ <;> norm_num only
  have hLX : L ≤ X := by
    have h₁ := mul_le_mul_of_nonneg_right hc (sq_nonneg L)
    have h₂ :=
      mul_nonneg (show 0 ≤ L from zero_le_one.trans hL₁)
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
    hphase hab hGRH ha.1 ha.2.1 (hL₁.trans hLX)
      (hcut (p * q) (by linarith only [hlog, hpq, hnon r]))
  have h₂ :=
    hphase had hGRH hb.1 hb.2.1 (hL₁.trans hLX)
      (hcut (p * r) (by linarith only [hlog, hpr, hnon q]))
  have h₃ :=
    hphase hbd hGRH hd.1 hd.2.1 (hL₁.trans hLX)
      (hcut (q * r) (by linarith only [hlog, hqr, hnon p]))
  linarith only [harith hpass, h₁, h₂, h₃, hlog, hpq, hpr, hqr]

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
  obtain ⟨C, hC, hw⟩ := k186_witness_of_square_budget (E := 24) (by norm_num only)
  refine ⟨C, hC, ?_⟩
  intro hGRH n p q r _ _ _ _ _ _ _ _ _ _ hn ho hu hprod hp hq hr c η S C₃ hlarge hc htarget hstart
  apply hw hGRH hn ho hu hprod hp hq hr hlarge hc (S := S) _ hstart
  rcases htarget with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl, by norm_num only⟩
  · exact Or.inr ⟨rfl, rfl, by norm_num only⟩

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

/-- If no conductor prime square lies in the support, the prime correction is
the exact difference of the twisted and principal squared-kernel sums. -/
private theorem k186_square_prime_exact {q : ℕ} (hq : q ≠ 0) (χ : DirichletCharacter ℂ q)
    (hi : χ⁻¹ = χ) {X : ℝ} (hX : Real.exp 10 ≤ X)
    (hsmall : ∀ p : ℕ, p.Prime → (p : ℝ) ≤ X → χ p = 1)
    (hno : ∀ p ∈ q.primeFactors, X ^ 2 * Real.exp 10 < (p : ℝ) ^ 2) :
    squareKernelArithmetic .k186 χ X - squareKernelArithmetic .k186 (1 : DirichletCharacter ℂ 1) X =
      k186SquarePrimeCorrection χ X := by
  let K := HighGaussianKernel.k186
  let s := Finset.Ioc 0 ⌊X ^ 2 * Real.exp 10⌋₊
  let W (m : ℕ) := Analysis.inverseMellin (fun z ↦ K.phaseKernel z ^ 2) 0 ((m : ℝ) / X ^ 2)
  let R := q.primeFactors.filter (fun p : ℕ ↦ X < (p : ℝ) ∧ p ^ 2 ∈ s)
  have hR : R = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro l hl
    obtain ⟨hq', _, hs⟩ := Finset.mem_filter.mp hl
    have hb : ((l ^ 2 : ℕ) : ℝ) ≤ X ^ 2 * Real.exp 10 :=
      (Nat.cast_le.mpr (Finset.mem_Ioc.mp hs).2).trans (Nat.floor_le (by positivity))
    exact (hno l hq').not_ge (by simpa only [Nat.cast_pow] using hb)
  have h := square_cutoff_twist_split hq χ hi hX hsmall (fun m ↦ W m / (Real.sqrt m : ℂ))
  change
    _ =
      _ -
        (∑ p ∈ R,
          (ArithmeticFunction.vonMangoldt (p ^ 2) : ℂ) *
            (W (p ^ 2) / (Real.sqrt (p ^ 2 : ℕ) : ℂ))) at h
  rw [hR, Finset.sum_empty, sub_zero] at h
  have hterm (m : ℕ) (z : ℂ) :
    (ArithmeticFunction.vonMangoldt m : ℂ) * z * (W m / (Real.sqrt m : ℂ)) =
      ((ArithmeticFunction.vonMangoldt m / Real.sqrt m : ℝ) : ℂ) * z * W m := by
    simp only [div_eq_mul_inv, Complex.ofReal_mul, Complex.ofReal_inv]
    ring
  have hterm' (m : ℕ) :
    (ArithmeticFunction.vonMangoldt m : ℂ) * (W m / (Real.sqrt m : ℂ)) =
      ((ArithmeticFunction.vonMangoldt m / Real.sqrt m : ℝ) : ℂ) * W m := by
    simpa only [mul_one] using hterm m 1
  simp only [hterm, hterm'] at h
  unfold squareKernelArithmetic k186SquarePrimeCorrection
  simp only [MulChar.one_apply (isUnit_of_subsingleton (_ : ZMod 1)), mul_one]
  exact h

/-- The coprime window also excludes any square of a conductor prime from
the squared-kernel support. -/
private theorem k186_no_ramified_square {n m l : ℕ} (hu : UniformKorseltTriple n)
    (hL : 184 ≤ Real.log n) {c : ℝ} (hc : 0 ≤ c) (hc₁ : c ≤ 1) (hm : m ∣ n)
    (hl : l ∈ m.primeFactors) : (c * Real.log n ^ 2) ^ 2 * Real.exp 10 < (l : ℝ) ^ 2 := by
  by_contra! h
  have hl' := Nat.mem_primeFactors.mp hl
  have hcast : (1 : ℝ) ≤ l := Nat.one_le_cast.mpr hl'.1.pos
  have hl_sq : (l : ℝ) ≤ (l : ℝ) ^ 2 := by
    nlinarith only [mul_le_mul_of_nonneg_left hcast (Nat.cast_nonneg l)]
  have hcop := uniform_k186_window_coprime hu hL ⟨hc, hc₁⟩ hl'.1.pos (hl_sq.trans h)
  exact (hl'.1.coprime_iff_not_dvd.mp hcop) (hl'.2.1.trans hm)

/-- An unramified quadratic Jacobi character takes one of the two signs. -/
private theorem k186_jacobi_sign {m l : ℕ} [NeZero m] (hm : Odd m) (hcop : l.Coprime m) :
    NumberTheory.complexJacobiNumeratorCharacter m hm l = 1 ∨
      NumberTheory.complexJacobiNumeratorCharacter m hm l = -1 := by
  have hj : (l : ℤ).gcd m = 1 := by
    rw [Int.gcd_natCast_natCast]; exact hcop.gcd_eq_one
  have he : NumberTheory.complexJacobiNumeratorCharacter m hm l = (jacobiSym (l : ℤ) m : ℂ) := by
    simpa only [Int.cast_natCast] using
      NumberTheory.complexJacobiNumeratorCharacter_apply_int m hm (l : ℤ)
  rw [he]
  exact
    (jacobiSym.eq_one_or_neg_one hj).imp (fun h ↦ by rw [h, Int.cast_one])
      (fun h ↦ by rw [h, Int.cast_neg, Int.cast_one])

/-- At an unramified argument the sum of the three Jacobi pair values is
three when all are one, and minus one otherwise. -/
private theorem k186_pair_prime_signs {p q r l : ℕ} [NeZero p] [NeZero q] [NeZero r] (hp : Odd p)
    (hq : Odd q) (hr : Odd r) (h₁ : l.Coprime p) (h₂ : l.Coprime q) (h₃ : l.Coprime r) :
    let a := NumberTheory.complexJacobiNumeratorCharacter (p * q) (hp.mul hq) l
    let b := NumberTheory.complexJacobiNumeratorCharacter (p * r) (hp.mul hr) l
    let d := NumberTheory.complexJacobiNumeratorCharacter (q * r) (hq.mul hr) l
    a + b + d - 3 = if a = 1 ∧ b = 1 ∧ d = 1 then 0 else -4 := by
  have hne : (-1 : ℂ) ≠ 1 := by
    intro h
    have hh := congrArg Complex.re h
    norm_num only [Complex.neg_re, Complex.one_re] at hh
  dsimp only
  rw [pair_jacobi_value_mul hp hq, pair_jacobi_value_mul hp hr, pair_jacobi_value_mul hq hr]
  rcases k186_jacobi_sign hp h₁ with hpa | hpa <;> rcases k186_jacobi_sign hq h₂ with hqa | hqa <;>
    rcases k186_jacobi_sign hr h₃ with hra | hra <;>
    norm_num only [hpa, hqa, hra, mul_one, one_mul, neg_mul, mul_neg, neg_neg, hne, hne.symm,
      one_ne_zero, and_self, and_false, false_and, ite_true, ite_false]

/-- For either planned K186 cutoff under GRH, a lower bound on the principal
sum plus the corrections from primes above the cutoff yields a rejecting prime.
The wide coprime window excludes ramified prime squares from the support. -/
theorem k186_witness_of_prime_corrections :
    ∃ C : ℝ,
      0 ≤ C ∧
        ∀ (_hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) {n p q r : ℕ} [NeZero n]
          [NeZero p] [NeZero q] [NeZero r] [Fact p.Prime] [Fact q.Prime] [Fact r.Prime]
          [Fact (2 < p)] [Fact (2 < q)] [Fact (2 < r)] (_hn : 1 < n) (_ho : Odd n)
          (_hu : UniformKorseltTriple n) (_hprod : n = p * q * r) (hp : Odd p) (hq : Odd q)
          (hr : Odd r) {c η S C₃ : ℝ} (_hlarge : 2 * 10 ^ 12 ≤ Real.log n) (_hC : 0 ≤ 11 / 50 + C₃)
          (_htarget :
            (c = 0.269999 ∧ η = 1 / 23000 ∧ S = 10000) ∨ (c = 0.2499 ∧ η = 1 / 70 ∧ S = 50))
          (_hstart : (S * (11 / 50 + C₃)) ^ 2 ≤ Real.log n),
          let L := Real.log n
          let X := c * L ^ 2
          let a := NumberTheory.complexJacobiNumeratorCharacter (p * q) (hp.mul hq)
          let b := NumberTheory.complexJacobiNumeratorCharacter (p * r) (hp.mul hr)
          let d := NumberTheory.complexJacobiNumeratorCharacter (q * r) (hq.mul hr)
          60 ≤ Real.log X →
            ((∀ l : ℕ, l.Prime → (l : ℝ) ≤ X → PrimeTest.StrongMillerRabinPass n (l : ZMod n)) →
              ((104 / 25) * η - 11 / 50) * L - (104 / 25) * C₃ * Real.log L ^ 2 + 3 * C ≤
                3 * (squareKernelArithmetic .k186 (1 : DirichletCharacter ℂ 1) X).re +
                  (k186SquarePrimeCorrection a X).re +
                  (k186SquarePrimeCorrection b X).re +
                  (k186SquarePrimeCorrection d X).re) →
            HasRejectingPrime n X := by
  obtain ⟨C, hC, hw⟩ := k186_witness_of_square_budget (E := 11 / 50) le_rfl
  refine ⟨C, hC, ?_⟩
  intro hGRH n p q r _ _ _ _ _ _ _ _ _ _ hn ho hu hprod hp hq hr c η S C₃ hlarge hC₃ htarget hstart
    L X a b d hx hprime
  have ht : (c = 0.269999 ∧ η = 1 / 23000 ∧ 10000 ≤ S) ∨ (c = 0.2499 ∧ η = 1 / 70 ∧ 50 ≤ S) := by
    rcases htarget with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl, le_rfl⟩
    · exact Or.inr ⟨rfl, rfl, le_rfl⟩
  apply hw hGRH hn ho hu hprod hp hq hr hlarge hC₃ ht hstart hx
  intro hpass
  have hc : 0 < c := by rcases htarget with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ <;> norm_num only
  have hX : 0 < X := mul_pos hc (pow_pos (by linarith only [hlarge] : 0 < Real.log n) 2)
  have hexp : Real.exp 10 ≤ X := by
    rw [← Real.exp_log hX]
    exact Real.exp_le_exp.mpr (by linarith only [hx])
  have hc₁ : c ≤ 1 := by rcases htarget with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ <;> norm_num only
  obtain ⟨_, _, _, ha, hb, hd, hs⟩ := pair_data_of_uniform_pass hn ho hu hprod hp hq hr X hpass
  have hq₁ : p * q ∣ n := hprod ▸ dvd_mul_right (p * q) r
  have hq₂ : p * r ∣ n := by
    rw [hprod, mul_right_comm]
    exact dvd_mul_right (p * r) q
  have hq₃ : q * r ∣ n := by
    rw [hprod, mul_assoc]; exact dvd_mul_left (q * r) p
  have h₁ :=
    k186_square_prime_exact (NeZero.ne (p * q)) a ha.2.2.1 hexp (fun l hl hlX ↦ (hs l hl hlX).1)
      (fun _ hl ↦ k186_no_ramified_square hu (by linarith only [hlarge]) hc.le hc₁ hq₁ hl)
  have h₂ :=
    k186_square_prime_exact (NeZero.ne (p * r)) b hb.2.2.1 hexp (fun l hl hlX ↦ (hs l hl hlX).2.1)
      (fun _ hl ↦ k186_no_ramified_square hu (by linarith only [hlarge]) hc.le hc₁ hq₂ hl)
  have h₃ :=
    k186_square_prime_exact (NeZero.ne (q * r)) d hd.2.2.1 hexp (fun l hl hlX ↦ (hs l hl hlX).2.2)
      (fun _ hl ↦ k186_no_ramified_square hu (by linarith only [hlarge]) hc.le hc₁ hq₃ hl)
  have hre₁ := congrArg Complex.re h₁
  have hre₂ := congrArg Complex.re h₂
  have hre₃ := congrArg Complex.re h₃
  simp only [Complex.sub_re] at hre₁ hre₂ hre₃
  linarith only [hprime hpass, hre₁, hre₂, hre₃]

/-- The real exponential-polynomial profile of the squared high Gaussian
kernel on its support. The reversed logarithmic coordinate is 10 minus log u. -/
noncomputable def highGaussianSquareProfile (K : HighGaussianKernel) (u : ℝ) : ℝ :=
  let s := Finset.range (2 * K.degree + 1)
  let k (ij : ℕ × ℕ) := K.logPower ij.1 + K.logPower ij.2 + 1
  (u * Real.exp (-10)) ^ (K.pole : ℝ) *
    ∑ ij ∈ s ×ˢ s,
      (K.expandedCoeff ij.1 : ℝ) * (K.expandedCoeff ij.2 : ℝ) * (10 - Real.log u) ^ k ij /
        ((k ij).factorial : ℝ)

/-- The inverse transform is the real profile throughout the support used in
the finite square-kernel sums. -/
theorem high_gaussian_square_profile_eq (K : HighGaussianKernel) {u : ℝ} (hu : 0 < u)
    (ht : u ≤ Real.exp 10) :
    Analysis.inverseMellin (fun z ↦ K.phaseKernel z ^ 2) 0 u =
      (highGaussianSquareProfile K u : ℂ) := by
  rw [high_gaussian_square_inverse_eq K hu ht]
  simp only [highGaussianSquareProfile, LLS.PaperStatements.shiftedPolePolynomial,
    Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_div, Complex.ofReal_pow,
    Complex.ofReal_natCast, Complex.ofReal_ratCast]

/-- The weighted prime sum above X over primes where a Jacobi pair value
differs from one. Its weight is the real part of the squared inverse profile. -/
noncomputable def k186PrimeDeficit {u v w : ℕ} (a : DirichletCharacter ℂ u)
    (b : DirichletCharacter ℂ v) (d : DirichletCharacter ℂ w) (X : ℝ) : ℝ :=
  let s := Finset.Ioc 0 ⌊X ^ 2 * Real.exp 10⌋₊
  let K := HighGaussianKernel.k186
  ∑ l ∈ s.filter (fun l : ℕ ↦ l.Prime ∧ X < (l : ℝ) ∧ ¬(a l = 1 ∧ b l = 1 ∧ d l = 1)),
    (ArithmeticFunction.vonMangoldt l / Real.sqrt l) *
      (Analysis.inverseMellin (fun z ↦ K.phaseKernel z ^ 2) 0 ((l : ℝ) / X ^ 2)).re

/-- The finite prime deficit can be evaluated using the real logarithmic
polynomial and exponential, with the same prime selection as the transform sum. -/
theorem k186_prime_deficit_real {u v w : ℕ} (a : DirichletCharacter ℂ u)
    (b : DirichletCharacter ℂ v) (d : DirichletCharacter ℂ w) {X : ℝ} (hX : 0 < X) :
    k186PrimeDeficit a b d X =
      ∑
        l ∈
          (Finset.Ioc 0 ⌊X ^ 2 * Real.exp 10⌋₊).filter
            (fun l : ℕ ↦ l.Prime ∧ X < (l : ℝ) ∧ ¬(a l = 1 ∧ b l = 1 ∧ d l = 1)),
        (ArithmeticFunction.vonMangoldt l / Real.sqrt l) *
          highGaussianSquareProfile .k186 ((l : ℝ) / X ^ 2) := by
  unfold k186PrimeDeficit
  apply Finset.sum_congr rfl
  intro l hl
  have hm := Finset.mem_Ioc.mp (Finset.mem_filter.mp hl).1
  have hb : (l : ℝ) ≤ X ^ 2 * Real.exp 10 :=
    (Nat.cast_le.mpr hm.2).trans (Nat.floor_le (by positivity))
  rw [high_gaussian_square_profile_eq _ (div_pos (Nat.cast_pos.mpr hm.1) (sq_pos_of_pos hX))
      ((div_le_iff₀ (sq_pos_of_pos hX)).mpr (by rwa [mul_comm])),
    Complex.ofReal_re]

/-- Throughout the unramified support, the sum of the three prime corrections
is minus four times the single deficit sum. -/
private theorem k186_prime_corrections_eq {n p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]
    (hu : UniformKorseltTriple n) (hprod : n = p * q * r) (hp : Odd p) (hq : Odd q) (hr : Odd r)
    (hL : 184 ≤ Real.log n) {c : ℝ} (hc : 0 ≤ c) (hc₁ : c ≤ 1) :
    let X := c * Real.log n ^ 2
    let a := NumberTheory.complexJacobiNumeratorCharacter (p * q) (hp.mul hq)
    let b := NumberTheory.complexJacobiNumeratorCharacter (p * r) (hp.mul hr)
    let d := NumberTheory.complexJacobiNumeratorCharacter (q * r) (hq.mul hr)
    (k186SquarePrimeCorrection a X).re + (k186SquarePrimeCorrection b X).re +
        (k186SquarePrimeCorrection d X).re =
      -4 * k186PrimeDeficit a b d X := by
  classical
  intro X a b d
  let s := Finset.Ioc 0 ⌊X ^ 2 * Real.exp 10⌋₊
  let P := s.filter (fun l : ℕ ↦ l.Prime ∧ X < (l : ℝ))
  let bad (l : ℕ) := ¬(a l = 1 ∧ b l = 1 ∧ d l = 1)
  let W (l : ℕ) :=
    Analysis.inverseMellin (fun z ↦ HighGaussianKernel.k186.phaseKernel z ^ 2) 0 ((l : ℝ) / X ^ 2)
  let A (l : ℕ) := ArithmeticFunction.vonMangoldt l / Real.sqrt l
  have hfilter : s.filter (fun l : ℕ ↦ l.Prime ∧ X < (l : ℝ) ∧ bad l) = P.filter bad := by
    ext l
    simp only [P, Finset.mem_filter, and_assoc]
  unfold k186SquarePrimeCorrection k186PrimeDeficit
  dsimp only
  change
    ((∑ l ∈ P, (A l : ℂ) * (a l - 1) * W l).re + (∑ l ∈ P, (A l : ℂ) * (b l - 1) * W l).re +
        (∑ l ∈ P, (A l : ℂ) * (d l - 1) * W l).re) =
      -4 * ∑ l ∈ s.filter (fun l : ℕ ↦ l.Prime ∧ X < (l : ℝ) ∧ bad l), A l * (W l).re
  rw [hfilter, Finset.sum_filter (s := P), Finset.mul_sum]
  simp only [Complex.re_sum]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro l hl
  have hmem := Finset.mem_Ioc.mp (Finset.mem_filter.mp hl).1
  have hbound : (l : ℝ) ≤ X ^ 2 * Real.exp 10 :=
    (Nat.cast_le.mpr hmem.2).trans (Nat.floor_le (by positivity))
  have hcop := uniform_k186_window_coprime hu hL ⟨hc, hc₁⟩ hmem.1 hbound
  rw [hprod, Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_right] at hcop
  have hsign := k186_pair_prime_signs hp hq hr hcop.1.1 hcop.1.2 hcop.2
  change a l + b l + d l - 3 = (if a l = 1 ∧ b l = 1 ∧ d l = 1 then 0 else -4) at hsign
  have he :
    (A l : ℂ) * (a l - 1) * W l + (A l : ℂ) * (b l - 1) * W l + (A l : ℂ) * (d l - 1) * W l =
      (A l : ℂ) * (a l + b l + d l - 3) * W l := by
    ring
  rw [← Complex.add_re, ← Complex.add_re, he, hsign]
  change
    ((A l : ℂ) * (if a l = 1 ∧ b l = 1 ∧ d l = 1 then 0 else -4) * W l).re =
      -4 * (if bad l then A l * (W l).re else 0)
  by_cases hb : a l = 1 ∧ b l = 1 ∧ d l = 1
  · have hnot : ¬bad l := not_not.mpr hb
    rw [ite_eq_left hb, ite_eq_right hnot, mul_zero, zero_mul, Complex.zero_re, mul_zero]
  · have hbad : bad l := hb
    rw [ite_eq_right hb, ite_eq_left hbad]
    have hf : (A l : ℂ) * (-4) = ((-4 * A l : ℝ) : ℂ) := by
      rw [Complex.ofReal_mul]
      norm_num only [Complex.ofReal_neg, Complex.ofReal_ofNat]
      ring
    rw [hf, Complex.mul_re]
    simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    ring

/-- For either planned far-range coefficient, it suffices to lower-bound
three principal sums less four times the weighted prime deficit.
The three pair-character sums enter through this one finite prime sum. -/
theorem k186_witness_of_prime_deficit :
    ∃ C : ℝ,
      0 ≤ C ∧
        ∀ (_hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) {n p q r : ℕ} [NeZero n]
          [NeZero p] [NeZero q] [NeZero r] [Fact p.Prime] [Fact q.Prime] [Fact r.Prime]
          [Fact (2 < p)] [Fact (2 < q)] [Fact (2 < r)] (_hn : 1 < n) (_ho : Odd n)
          (_hu : UniformKorseltTriple n) (_hprod : n = p * q * r) (hp : Odd p) (hq : Odd q)
          (hr : Odd r) {c η S C₃ : ℝ} (_hlarge : 2 * 10 ^ 12 ≤ Real.log n) (_hC : 0 ≤ 11 / 50 + C₃)
          (_htarget :
            (c = 0.269999 ∧ η = 1 / 23000 ∧ S = 10000) ∨ (c = 0.2499 ∧ η = 1 / 70 ∧ S = 50))
          (_hstart : (S * (11 / 50 + C₃)) ^ 2 ≤ Real.log n),
          let L := Real.log n
          let X := c * L ^ 2
          let a := NumberTheory.complexJacobiNumeratorCharacter (p * q) (hp.mul hq)
          let b := NumberTheory.complexJacobiNumeratorCharacter (p * r) (hp.mul hr)
          let d := NumberTheory.complexJacobiNumeratorCharacter (q * r) (hq.mul hr)
          60 ≤ Real.log X →
            ((∀ l : ℕ, l.Prime → (l : ℝ) ≤ X → PrimeTest.StrongMillerRabinPass n (l : ZMod n)) →
              ((104 / 25) * η - 11 / 50) * L - (104 / 25) * C₃ * Real.log L ^ 2 + 3 * C ≤
                3 * (squareKernelArithmetic .k186 (1 : DirichletCharacter ℂ 1) X).re -
                  4 * k186PrimeDeficit a b d X) →
            HasRejectingPrime n X := by
  obtain ⟨C, hC, hw⟩ := k186_witness_of_prime_corrections
  refine ⟨C, hC, ?_⟩
  intro hGRH n p q r _ _ _ _ _ _ _ _ _ _ hn ho hu hprod hp hq hr c η S C₃ hlarge hC₃ htarget hstart
    L X a b d hx hdeficit
  apply hw hGRH hn ho hu hprod hp hq hr hlarge hC₃ htarget hstart hx
  intro hpass
  have hc : 0 ≤ c := by rcases htarget with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ <;> norm_num only
  have hc₁ : c ≤ 1 := by rcases htarget with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ <;> norm_num only
  have he := k186_prime_corrections_eq hu hprod hp hq hr (by linarith only [hlarge]) hc hc₁
  linarith only [hdeficit hpass, he]

/-- Under GRH the principal sum is supplied by its uniform lower bound,
leaving only an upper bound on the real prime deficit for either far cutoff. -/
theorem k186_witness_of_deficit_bound
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) :
    ∃ C : ℝ,
      0 ≤ C ∧
        ∀ {n p q r : ℕ} [NeZero n] [NeZero p] [NeZero q] [NeZero r] [Fact p.Prime] [Fact q.Prime]
          [Fact r.Prime] [Fact (2 < p)] [Fact (2 < q)] [Fact (2 < r)] (_hn : 1 < n) (_ho : Odd n)
          (_hu : UniformKorseltTriple n) (_hprod : n = p * q * r) (hp : Odd p) (hq : Odd q)
          (hr : Odd r) {c η S C₃ : ℝ} (_hlarge : 2 * 10 ^ 12 ≤ Real.log n) (_hC : 0 ≤ 11 / 50 + C₃)
          (_htarget :
            (c = 0.269999 ∧ η = 1 / 23000 ∧ S = 10000) ∨ (c = 0.2499 ∧ η = 1 / 70 ∧ S = 50))
          (_hstart : (S * (11 / 50 + C₃)) ^ 2 ≤ Real.log n),
          let L := Real.log n
          let X := c * L ^ 2
          let a := NumberTheory.complexJacobiNumeratorCharacter (p * q) (hp.mul hq)
          let b := NumberTheory.complexJacobiNumeratorCharacter (p * r) (hp.mul hr)
          let d := NumberTheory.complexJacobiNumeratorCharacter (q * r) (hq.mul hr)
          60 ≤ Real.log X →
            ((∀ l : ℕ, l.Prime → (l : ℝ) ≤ X → PrimeTest.StrongMillerRabinPass n (l : ZMod n)) →
              k186PrimeDeficit a b d X ≤
                (33 / 400) * X + (11 / 200 - (26 / 25) * η) * L + (26 / 25) * C₃ * Real.log L ^ 2 -
                  C) →
            HasRejectingPrime n X := by
  obtain ⟨C, hC, hw⟩ := k186_witness_of_prime_deficit
  obtain ⟨D, hD, hp⟩ := k186_square_principal_lower hGRH.riemann
  refine ⟨(3 / 4) * (C + D), by positivity, ?_⟩
  intro n p q r _ _ _ _ _ _ _ _ _ _ hn ho hu hprod hp₀ hq₀ hr₀ c η S C₃ hlarge hC₃ htarget hstart L
    X a b d hx hdeficit
  apply hw hGRH hn ho hu hprod hp₀ hq₀ hr₀ hlarge hC₃ htarget hstart hx
  intro hpass
  have hc : 0 < c := by rcases htarget with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ <;> norm_num only
  have hX : 0 < X := mul_pos hc (pow_pos (by linarith only [hlarge] : 0 < Real.log n) 2)
  have hX₁ := (Real.log_pos_iff hX.le).mp (by linarith only [hx] : 0 < Real.log X)
  linarith only [hp hX₁.le, hdeficit hpass]

/-- The unweighted K186 prefix through N. A prime above X with a nontrivial
pair value contributes minus its Mangoldt weight. All other arguments
contribute three times their Mangoldt weight. -/
noncomputable def k186MangoldtPrefix {u v w : ℕ} (a : DirichletCharacter ℂ u)
    (b : DirichletCharacter ℂ v) (d : DirichletCharacter ℂ w) (X : ℝ) (N : ℕ) : ℝ :=
  ∑ m ∈ Finset.range (N + 1),
    (if m.Prime ∧ X < (m : ℝ) ∧ ¬(a m = 1 ∧ b m = 1 ∧ d m = 1) then -1 else 3) *
      ArithmeticFunction.vonMangoldt m

/-- The sum of the three ordinary twisted Mangoldt prefixes. -/
noncomputable def k186PairMangoldt {u v w : ℕ} (a : DirichletCharacter ℂ u)
    (b : DirichletCharacter ℂ v) (d : DirichletCharacter ℂ w) (N : ℕ) : ℝ :=
  ((AnalyticNumberTheory.Arithmetic.characterMangoldtSum (N : ℝ) a) +
      (AnalyticNumberTheory.Arithmetic.characterMangoldtSum (N : ℝ) b) +
      (AnalyticNumberTheory.Arithmetic.characterMangoldtSum (N : ℝ) d)).re

/-- Sum the three explicit GRH bounds for primitive pair-character prefixes. -/
noncomputable def k186PairBound (u v w N : ℕ) : ℝ :=
  AnalyticNumberTheory.DirichletLFunction.characterMangoldtBudget u N +
    AnalyticNumberTheory.DirichletLFunction.characterMangoldtBudget v N +
    AnalyticNumberTheory.DirichletLFunction.characterMangoldtBudget w N

/-- Under GRH the three primitive, nonprincipal pair characters give a
two-sided envelope at any checkpoint from 2^24 onward. -/
theorem k186_pair_abs_le_GRH {u v w N : ℕ} [NeZero u] [NeZero v] [NeZero w]
    (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) {a : DirichletCharacter ℂ u}
    {b : DirichletCharacter ℂ v} {d : DirichletCharacter ℂ w} (ha : 2 ≤ u ∧ a.IsPrimitive ∧ a ≠ 1)
    (hb : 2 ≤ v ∧ b.IsPrimitive ∧ b ≠ 1) (hd : 2 ≤ w ∧ d.IsPrimitive ∧ d ≠ 1)
    (hN : (2 : ℝ) ^ 24 ≤ N) : |k186PairMangoldt a b d N| ≤ k186PairBound u v w N := by
  have h₁ :=
    AnalyticNumberTheory.DirichletLFunction.characterMangoldt_le_budget ha.1 hg ha.2.1 ha.2.2 hN
  have h₂ :=
    AnalyticNumberTheory.DirichletLFunction.characterMangoldt_le_budget hb.1 hg hb.2.1 hb.2.2 hN
  have h₃ :=
    AnalyticNumberTheory.DirichletLFunction.characterMangoldt_le_budget hd.1 hg hd.2.1 hd.2.2 hN
  unfold k186PairMangoldt k186PairBound
  exact
    (Complex.abs_re_le_norm _).trans
      ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h₁ h₂)) h₃))

/-- The prime-power correction supported on nonprime arguments with a
nontrivial pair value. Non-prime-powers have zero Mangoldt weight. -/
noncomputable def k186PowerDeficit {u v w : ℕ} (a : DirichletCharacter ℂ u)
    (b : DirichletCharacter ℂ v) (d : DirichletCharacter ℂ w) (N : ℕ) : ℝ :=
  ∑ m ∈ (Finset.Ioc 0 N).filter (fun m : ℕ ↦ ¬m.Prime ∧ ¬(a m = 1 ∧ b m = 1 ∧ d m = 1)),
    ArithmeticFunction.vonMangoldt m

/-- The unweighted prefix is the ordinary pair-character sum plus a
nonnegative prime-power correction when the low primes have trivial pair values. -/
theorem k186_prefix_pair_sum {n p q r N : ℕ} [NeZero p] [NeZero q] [NeZero r]
    (hu : UniformKorseltTriple n) (hprod : n = p * q * r) (hp : Odd p) (hq : Odd q) (hr : Odd r)
    (hL : 184 ≤ Real.log n) {c : ℝ} (hc : 0 ≤ c) (hc₁ : c ≤ 1)
    (hN : (N : ℝ) ≤ (c * Real.log n ^ 2) ^ 2 * Real.exp 10) :
    let X := c * Real.log n ^ 2
    let a := NumberTheory.complexJacobiNumeratorCharacter (p * q) (hp.mul hq)
    let b := NumberTheory.complexJacobiNumeratorCharacter (p * r) (hp.mul hr)
    let d := NumberTheory.complexJacobiNumeratorCharacter (q * r) (hq.mul hr)
    (∀ l : ℕ, l.Prime → (l : ℝ) ≤ X → a l = 1 ∧ b l = 1 ∧ d l = 1) →
      k186MangoldtPrefix a b d X N = k186PairMangoldt a b d N + 4 * k186PowerDeficit a b d N := by
  classical
  intro X a b d hsmall
  let I := Finset.Ioc 0 N
  have hsubset : I ⊆ Finset.range (N + 1) := fun m hm ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Ioc.mp hm).2)
  unfold k186MangoldtPrefix
  rw [←
    Finset.sum_subset hsubset
      (fun m hm hnI ↦ by
        have hm₀ : m = 0 :=
          Nat.eq_zero_of_not_pos
            (fun h ↦ hnI (Finset.mem_Ioc.mpr ⟨h, Nat.le_of_lt_succ (Finset.mem_range.mp hm)⟩))
        rw [hm₀, ArithmeticFunction.map_zero, mul_zero])]
  unfold k186PairMangoldt k186PowerDeficit AnalyticNumberTheory.Arithmetic.characterMangoldtSum
  simp only [Nat.floor_natCast, Complex.add_re, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  rw [Finset.sum_filter, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ←
    Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m hm
  have hmem := Finset.mem_Ioc.mp hm
  have hcop :=
    uniform_k186_window_coprime hu hL ⟨hc, hc₁⟩ hmem.1 ((Nat.cast_le.mpr hmem.2).trans hN)
  rw [hprod, Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_right] at hcop
  have hs := congrArg Complex.re (k186_pair_prime_signs hp hq hr hcop.1.1 hcop.1.2 hcop.2)
  change (a m + b m + d m - 3).re = (if a m = 1 ∧ b m = 1 ∧ d m = 1 then (0 : ℂ) else -4).re at hs
  by_cases htriv : a m = 1 ∧ b m = 1 ∧ d m = 1
  · rw [ite_eq_right (fun h ↦ h.2.2 htriv), ite_eq_right (fun h ↦ h.2 htriv)]
    simp only [htriv.1, htriv.2.1, htriv.2.2, Complex.one_re, mul_one, mul_zero, add_zero]
    ring
  · have htrace : (a m).re + (b m).re + (d m).re = -1 := by
      simp only [Complex.sub_re, Complex.add_re, ite_eq_right htriv, Complex.neg_re,
        show (3 : ℂ).re = 3 from rfl, show (4 : ℂ).re = 4 from rfl] at hs
      linarith only [hs]
    have hmul := congrArg (fun t : ℝ ↦ ArithmeticFunction.vonMangoldt m * t) htrace
    by_cases hprime : m.Prime
    · have hX : X < (m : ℝ) := lt_of_not_ge (fun h ↦ htriv (hsmall m hprime h))
      simp only [hprime, hX, htriv, not_false_eq_true, and_self, ite_true, not_true_eq_false,
        false_and, ite_false, mul_zero, add_zero]
      linarith only [hmul]
    · simp only [hprime, htriv, not_false_eq_true, false_and, and_self, ite_false, ite_true]
      linarith only [hmul]

/-- The prime-power correction is bounded by the ordinary prime-power
Mangoldt mass, so it can be bounded without twisting by any character. -/
theorem k186_power_deficit_bounds {u v w : ℕ} (a : DirichletCharacter ℂ u)
    (b : DirichletCharacter ℂ v) (d : DirichletCharacter ℂ w) (N : ℕ) :
    0 ≤ k186PowerDeficit a b d N ∧
      k186PowerDeficit a b d N ≤ Chebyshev.psi N - Chebyshev.theta N := by
  classical
  unfold k186PowerDeficit Chebyshev.psi Chebyshev.theta
  rw [Nat.floor_natCast]
  constructor
  · exact Finset.sum_nonneg (fun _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg)
  · let I := Finset.Ioc 0 N
    have hθ :
      ∑ m ∈ I.filter Nat.Prime, Real.log m =
        ∑ m ∈ I.filter Nat.Prime, ArithmeticFunction.vonMangoldt m :=
      Finset.sum_congr rfl
        (fun m hm ↦ (ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hm).2).symm)
    rw [hθ, ← Finset.sum_filter_add_sum_filter_not I Nat.Prime ArithmeticFunction.vonMangoldt]
    apply le_sub_iff_add_le.mpr
    rw [add_comm]
    apply add_le_add_right
    exact
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun _ hm ↦
          Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hm).1, (Finset.mem_filter.mp hm).2.1⟩)
        (fun _ _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg)

/-- The far sampling range contains no cubes or higher powers of primes
above X. Unramified squares contribute no deficit, so the correction vanishes. -/
theorem k186_power_deficit_eq_zero {n p q r N : ℕ} [NeZero p] [NeZero q] [NeZero r]
    (hu : UniformKorseltTriple n) (hprod : n = p * q * r) (hp : Odd p) (hq : Odd q) (hr : Odd r)
    (hL : 184 ≤ Real.log n) {c : ℝ} (hc : 0 ≤ c) (hc₁ : c ≤ 1)
    (hX : Real.exp 10 ≤ c * Real.log n ^ 2)
    (hN : (N : ℝ) ≤ (c * Real.log n ^ 2) ^ 2 * Real.exp 10) :
    let X := c * Real.log n ^ 2
    let a := NumberTheory.complexJacobiNumeratorCharacter (p * q) (hp.mul hq)
    let b := NumberTheory.complexJacobiNumeratorCharacter (p * r) (hp.mul hr)
    let d := NumberTheory.complexJacobiNumeratorCharacter (q * r) (hq.mul hr)
    (∀ l : ℕ, l.Prime → (l : ℝ) ≤ X → a l = 1 ∧ b l = 1 ∧ d l = 1) →
      k186PowerDeficit a b d N = 0 := by
  classical
  intro X a b d hsmall
  unfold k186PowerDeficit
  apply Finset.sum_eq_zero
  intro m hm
  by_contra hweight
  obtain ⟨l, k, hl, hk, rfl⟩ :=
    (isPrimePow_nat_iff m).mp (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hweight)
  obtain ⟨hm, hnprime, hbad⟩ := Finset.mem_filter.mp hm
  have hpow : (l : ℝ) ^ k ≤ X ^ 2 * Real.exp 10 := by
    rw [← Nat.cast_pow]
    exact (Nat.cast_le.mpr (Finset.mem_Ioc.mp hm).2).trans hN
  have hmap {v : ℕ} (χ : DirichletCharacter ℂ v) (j : ℕ) :
    χ (↑(l ^ j) : ZMod v) = χ (l : ZMod v) ^ j := by rw [Nat.cast_pow, map_pow]
  apply hbad
  by_cases hk₂ : k ≤ 2
  · have hk' : k = 2 := by
      have hne : k ≠ 1 := fun h ↦ hnprime (by simpa only [h, pow_one] using hl)
      omega
    have hlN : (l : ℝ) ≤ X ^ 2 * Real.exp 10 :=
      (le_self_pow₀ (Nat.one_le_cast.mpr hl.one_le) hk.ne').trans hpow
    have hcop := uniform_k186_window_coprime hu hL ⟨hc, hc₁⟩ hl.pos hlN
    rw [hprod, Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_right] at hcop
    have hsquare {v : ℕ} [NeZero v] (hv : Odd v) (hc' : l.Coprime v) :
      NumberTheory.complexJacobiNumeratorCharacter v hv (↑(l ^ 2) : ZMod v) = 1 := by
      rw [hmap]
      rcases k186_jacobi_sign hv hc' with h | h
      · rw [h, one_pow]
      · rw [h]; norm_num only
    rw [hk']
    exact
      ⟨hsquare (hp.mul hq) (Nat.coprime_mul_iff_right.mpr ⟨hcop.1.1, hcop.1.2⟩),
        hsquare (hp.mul hr) (Nat.coprime_mul_iff_right.mpr ⟨hcop.1.1, hcop.2⟩),
        hsquare (hq.mul hr) (Nat.coprime_mul_iff_right.mpr ⟨hcop.1.2, hcop.2⟩)⟩
  · have hcube : (l : ℝ) ^ 3 ≤ X ^ 3 :=
      ((pow_le_pow_right₀ (Nat.one_le_cast.mpr hl.one_le) (by omega : 3 ≤ k)).trans hpow).trans
        ((mul_le_mul_of_nonneg_left hX (sq_nonneg X)).trans_eq (by ring))
    have hlX : (l : ℝ) ≤ X :=
      le_of_pow_le_pow_left₀ (by decide) ((Real.exp_pos 10).le.trans hX) hcube
    obtain ⟨ha, hb, hd⟩ := hsmall l hl hlX
    exact ⟨by rw [hmap, ha, one_pow], by rw [hmap, hb, one_pow], by rw [hmap, hd, one_pow]⟩

/-- The real K186 sampling weight after removing the Mangoldt coefficient. -/
noncomputable def k186SampleWeight (X : ℝ) (m : ℕ) : ℝ :=
  highGaussianSquareProfile .k186 ((m : ℝ) / X ^ 2) / Real.sqrt m

/-- The rational-coefficient shape of the squared inverse kernel, viewed as a real polynomial
in the reversed logarithmic coordinate. -/
noncomputable def k186SamplePoly : Polynomial ℝ :=
  let K := HighGaussianKernel.k186
  let s := Finset.range (2 * K.degree + 1)
  ∑ ij ∈ s ×ˢ s,
    let k := K.logPower ij.1 + K.logPower ij.2 + 1
    Polynomial.monomial k ((K.expandedCoeff ij.1 : ℝ) * (K.expandedCoeff ij.2 : ℝ) / k.factorial)

/-- The reversed logarithmic coordinate for a sample m at cutoff X. -/
noncomputable def k186SampleLog (X : ℝ) (m : ℕ) : ℝ :=
  10 - Real.log ((m : ℝ) / X ^ 2)

/-- After scaling by the positive factor exp(-5)/X, the sample weight is an
exponential times the squared-kernel polynomial in its reversed coordinate. -/
theorem k186_sample_weight_log {X : ℝ} (hX : 0 < X) {m : ℕ} (hm : 0 < m) :
    k186SampleWeight X m =
      Real.exp (-5) / X *
        (Real.exp (-(9 / 4 : ℝ) * k186SampleLog X m) *
          k186SamplePoly.eval (k186SampleLog X m)) := by
  let u := (m : ℝ) / X ^ 2
  let z := k186SampleLog X m
  let K := HighGaussianKernel.k186
  have hm₀ : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hu : 0 < u := div_pos hm₀ (sq_pos_of_pos hX)
  have hlog : Real.log m = Real.log X * 2 + (10 - z) := by
    dsimp only [z, k186SampleLog]
    rw [Real.log_div hm₀.ne' (pow_ne_zero _ hX.ne'), Real.log_pow, Nat.cast_ofNat]
    ring
  have hlogu : Real.log (u * Real.exp (-10)) = -z := by
    rw [Real.log_mul hu.ne' (Real.exp_ne_zero _), Real.log_exp]
    change Real.log u - 10 = -(10 - Real.log u)
    ring
  have hsqrt : Real.sqrt m = X * Real.exp (5 - z / 2) := by
    calc
      _ = Real.exp (Real.log (m : ℝ) * (1 / 2)) := by
        rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hm₀]
      _ = Real.exp (Real.log X + (5 - z / 2)) := by
        rw [hlog]; congr 1; ring
      _ = _ := by rw [Real.exp_add, Real.exp_log hX]
  have hrat : (K.pole : ℝ) = 11 / 4 := by
    norm_num only [K, HighGaussianKernel.pole, Rat.cast_div, Rat.cast_ofNat]
  have he :
    Real.exp (-z * (11 / 4 : ℝ)) / (X * Real.exp (5 - z / 2)) =
      Real.exp (-5) / X * Real.exp (-(9 / 4 : ℝ) * z) := by
    rw [mul_comm X _, div_mul_eq_div_div, ← Real.exp_sub,
      show -z * (11 / 4 : ℝ) - (5 - z / 2) = -5 + (-(9 / 4 : ℝ) * z) by ring, Real.exp_add]
    ring
  have hpoly :
    k186SamplePoly.eval z =
      ∑ ij ∈ (Finset.range (2 * K.degree + 1)) ×ˢ (Finset.range (2 * K.degree + 1)),
          let k := K.logPower ij.1 + K.logPower ij.2 + 1
          (K.expandedCoeff ij.1 : ℝ) * (K.expandedCoeff ij.2 : ℝ) * z ^ k / k.factorial := by
    simp only [k186SamplePoly, K, Polynomial.eval_finsetSum, Polynomial.eval_monomial]
    exact Finset.sum_congr rfl (fun _ _ ↦ by ring)
  change
    (u * Real.exp (-10)) ^ (K.pole : ℝ) *
          (∑ ij ∈ (Finset.range (2 * K.degree + 1)) ×ˢ (Finset.range (2 * K.degree + 1)),
            let k := K.logPower ij.1 + K.logPower ij.2 + 1
            (K.expandedCoeff ij.1 : ℝ) * (K.expandedCoeff ij.2 : ℝ) * z ^ k / k.factorial) /
        Real.sqrt m =
      Real.exp (-5) / X * (Real.exp (-(9 / 4 : ℝ) * z) * k186SamplePoly.eval z)
  rw [← hpoly, hsqrt, Real.rpow_def_of_pos (mul_pos hu (Real.exp_pos _)), hlogu, hrat]
  rw [mul_div_right_comm, he]
  ring

/-- This polynomial determines the derivative sign of the exponentially weighted
squared-kernel profile in the reversed logarithmic coordinate. -/
noncomputable def k186SampleSlope : Polynomial ℝ :=
  k186SamplePoly.derivative - Polynomial.C (9 / 4 : ℝ) * k186SamplePoly

/-- Remove the common seventh power of the reversed coordinate from the square profile. -/
private noncomputable def k186SampleCoreOn (s : Finset ℕ) : Polynomial ℝ :=
  let K := HighGaussianKernel.k186
  ∑ ij ∈ s ×ˢ s,
    Polynomial.monomial (80 - ij.1 + (80 - ij.2))
      ((K.expandedCoeff ij.1 : ℝ) * (K.expandedCoeff ij.2 : ℝ) /
        (K.logPower ij.1 + K.logPower ij.2 + 1).factorial)

/-- The core over all numerator indices of K186. -/
private noncomputable abbrev k186SampleCore : Polynomial ℝ :=
  k186SampleCoreOn (Finset.range 81)

/-- The inverse-square profile vanishes to order at least seven at the edge of the support. -/
private theorem k186_sample_poly_factor : k186SamplePoly = Polynomial.X ^ 7 * k186SampleCore := by
  simp only [k186SamplePoly, k186SampleCore, k186SampleCoreOn, HighGaussianKernel.degree,
    Nat.reduceMul, Nat.reduceAdd, Finset.mul_sum, Polynomial.X_pow_mul_monomial]
  apply Finset.sum_congr rfl
  intro ij _
  let K := HighGaussianKernel.k186
  let c :=
    (K.expandedCoeff ij.1 : ℝ) * (K.expandedCoeff ij.2 : ℝ) /
      (K.logPower ij.1 + K.logPower ij.2 + 1).factorial
  exact
    congrArg (fun k ↦ Polynomial.monomial k c)
      (by
        change (80 - ij.1 + 3) + (80 - ij.2 + 3) + 1 = (80 - ij.1 + (80 - ij.2)) + 7
        rw [show (7 : ℕ) = 3 + 3 + 1 from rfl]
        ac_rfl)

/-- Only the pair of top numerator coefficients contributes to the constant term
after the seventh power has been removed. -/
private theorem k186_sample_core_on_pos (s : Finset ℕ) (hs : ∀ i ∈ s, i ≤ 80) (h80 : 80 ∈ s) :
    0 < (k186SampleCoreOn s).eval 0 := by
  simp only [k186SampleCoreOn, Polynomial.eval_finsetSum, Polynomial.eval_monomial]
  rw [Finset.sum_eq_single ((80, 80) : ℕ × ℕ)]
  · have hrat : 0 < HighGaussianKernel.k186.expandedCoeffRat 80 := by decide +kernel
    have h : 0 < (HighGaussianKernel.k186.expandedCoeff 80 : ℝ) := by
      rw [high_expanded_coeff_rat]
      exact Rat.cast_pos.mpr hrat
    simp only [Nat.sub_self, add_zero, pow_zero, mul_one]
    exact div_pos (mul_pos h h) (Nat.cast_pos.mpr (Nat.factorial_pos _))
  · intro ij hij hne
    obtain ⟨hi, hj⟩ := Finset.mem_product.mp hij
    have hi₀ := hs ij.1 hi
    have hj₀ := hs ij.2 hj
    have he : 80 - ij.1 + (80 - ij.2) ≠ 0 := by
      intro h
      obtain ⟨h₁, h₂⟩ := Nat.add_eq_zero_iff.mp h
      exact
        hne
          (Prod.ext (le_antisymm hi₀ (Nat.sub_eq_zero_iff_le.mp h₁))
            (le_antisymm hj₀ (Nat.sub_eq_zero_iff_le.mp h₂)))
    rw [zero_pow he, mul_zero]
  · intro h
    exact False.elim (h (Finset.mem_product.mpr ⟨h80, h80⟩))

/-- The slope polynomial has a common sixth power and a positive constant
in the remaining factor. -/
private noncomputable def k186SampleSlopeCore : Polynomial ℝ :=
  Polynomial.C 7 * k186SampleCore +
    Polynomial.X * (k186SampleCore.derivative - Polynomial.C (9 / 4 : ℝ) * k186SampleCore)

/-- Factor the slope before bounding its terms near the edge. -/
private theorem k186_sample_slope_factor :
    k186SampleSlope = Polynomial.X ^ 6 * k186SampleSlopeCore := by
  rw [k186SampleSlope, k186_sample_poly_factor, Polynomial.derivative_mul,
    Polynomial.derivative_X_pow, k186SampleSlopeCore]
  norm_num only [Nat.cast_ofNat, Nat.reduceSub]
  ring

/-- An explicit positive radius in the reversed coordinate on which the slope
is nonnegative. The denominator controls the absolute sum of the core coefficients. -/
noncomputable def k186SampleEdgeRadius : ℝ :=
  let Q := k186SampleSlopeCore
  min 1 (Q.eval 0 / ((∑ i ∈ Finset.range (Q.natDegree + 1), |Q.coeff i|) + 1))

/-- The endpoint radius is strictly positive because the core slope has positive constant term. -/
theorem k186_sample_edge_radius_pos : 0 < k186SampleEdgeRadius := by
  have hQ : 0 < k186SampleSlopeCore.eval 0 := by
    simp only [k186SampleSlopeCore, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, zero_mul, add_zero]
    exact
      mul_pos (by norm_num only)
        (k186_sample_core_on_pos (Finset.range 81)
          (fun _ hi ↦ Nat.le_of_lt_succ (Finset.mem_range.mp hi))
          (Finset.mem_range.mpr (by decide)))
  exact
    lt_min zero_lt_one
      (div_pos hQ
        (add_pos_of_nonneg_of_pos (Finset.sum_nonneg (fun _ _ ↦ abs_nonneg _)) zero_lt_one))

/-- The slope polynomial is nonnegative throughout the explicit endpoint interval. -/
theorem k186_sample_edge_slope {z : ℝ} (hz : 0 ≤ z) (hR : z ≤ k186SampleEdgeRadius) :
    0 ≤ k186SampleSlope.eval z := by
  let Q := k186SampleSlopeCore
  let S := Finset.range (Q.natDegree + 1)
  let A := ∑ i ∈ S, |Q.coeff i|
  have hA : 0 ≤ A := Finset.sum_nonneg (fun _ _ ↦ abs_nonneg _)
  have hR' : z ≤ min 1 (Q.eval 0 / (A + 1)) := hR
  have hz₁ := hR'.trans (min_le_left _ _)
  have hcost :=
    (le_div_iff₀ (add_pos_of_nonneg_of_pos hA zero_lt_one)).mp (hR'.trans (min_le_right _ _))
  have hdiff : -(A * z) ≤ Q.eval z - Q.eval 0 := by
    dsimp only [A]
    rw [Polynomial.eval_eq_sum_range z, Polynomial.eval_eq_sum_range 0, ← Finset.sum_sub_distrib,
      Finset.sum_mul, ← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : i = 0
    · simp only [hi, pow_zero, mul_one, sub_self, neg_nonpos]
      exact mul_nonneg (abs_nonneg _) hz
    · rw [zero_pow hi, mul_zero, sub_zero]
      have hw : z ^ i ≤ z := by
        simpa only [pow_one] using pow_le_pow_of_le_one hz hz₁ (Nat.one_le_iff_ne_zero.mpr hi)
      have h₁ := mul_le_mul_of_nonneg_left hw (abs_nonneg (Q.coeff i))
      have h₂ := mul_le_mul_of_nonneg_right (neg_abs_le (Q.coeff i)) (pow_nonneg hz i)
      linarith only [h₁, h₂]
  rw [k186_sample_slope_factor, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
  exact
    mul_nonneg (pow_nonneg hz 6)
      (by
        change 0 ≤ Q.eval z; nlinarith only [hcost, hdiff, hz])

/-- The derivative of the reversed-coordinate weight has the sign of the slope polynomial. -/
private theorem k186_sample_profile_deriv (z : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Real.exp (-(9 / 4 : ℝ) * y) * k186SamplePoly.eval y)
      (Real.exp (-(9 / 4 : ℝ) * z) * k186SampleSlope.eval z) z := by
  have he := ((hasDerivAt_id z).const_mul (-(9 / 4) : ℝ)).exp
  convert he.mul (k186SamplePoly.hasDerivAt z) using 1
  · rfl
  · simp only [k186SampleSlope, id_eq, mul_one, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_C]
    ring

/-- Positive sample indices are reversed by the logarithmic change of coordinates. -/
private theorem k186_sample_log_antitone {X : ℝ} (hX : 0 < X) {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    k186SampleLog X b ≤ k186SampleLog X a := by
  apply sub_le_sub_left
  exact
    Real.log_le_log (div_pos (Nat.cast_pos.mpr ha) (sq_pos_of_pos hX))
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr hab) (sq_nonneg X))

/-- A sign certificate for the slope polynomial between adjacent sample coordinates
certifies the opposite direction for the sample weights in the original ordering. -/
theorem k186_sample_order_of_slope {X : ℝ} (hX : 0 < X) {m : ℕ} (hm : 0 < m) :
    let I := Set.Icc (k186SampleLog X (m + 1)) (k186SampleLog X m)
    ((∀ z ∈ I, k186SampleSlope.eval z ≤ 0) → k186SampleWeight X m ≤ k186SampleWeight X (m + 1)) ∧
      ((∀ z ∈ I, 0 ≤ k186SampleSlope.eval z) →
        k186SampleWeight X (m + 1) ≤ k186SampleWeight X m) := by
  intro I
  have hm₁ := Nat.succ_pos m
  rw [k186_sample_weight_log hX hm, k186_sample_weight_log hX hm₁]
  have hx := k186_sample_log_antitone hX hm (Nat.le_succ m)
  have hleft : k186SampleLog X (m + 1) ∈ I := ⟨le_rfl, hx⟩
  have hright : k186SampleLog X m ∈ I := ⟨hx, le_rfl⟩
  have hfac : 0 ≤ Real.exp (-5) / X := div_nonneg (Real.exp_nonneg _) hX.le
  have hcont : ContinuousOn (fun z ↦ Real.exp (-(9 / 4 : ℝ) * z) * k186SamplePoly.eval z) I :=
    fun z _ ↦ (k186_sample_profile_deriv z).continuousAt.continuousWithinAt
  have hdiff :
    DifferentiableOn ℝ (fun z ↦ Real.exp (-(9 / 4 : ℝ) * z) * k186SamplePoly.eval z) (interior I) :=
    fun z _ ↦ (k186_sample_profile_deriv z).differentiableAt.differentiableWithinAt
  constructor
  · intro hs
    apply mul_le_mul_of_nonneg_left _ hfac
    apply (antitoneOn_of_deriv_nonpos (convex_Icc _ _) hcont hdiff ?_) hleft hright hx
    intro z hz
    rw [(k186_sample_profile_deriv z).deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) (hs z (interior_subset hz))
  · intro hs
    apply mul_le_mul_of_nonneg_left _ hfac
    apply (monotoneOn_of_deriv_nonneg (convex_Icc _ _) hcont hdiff ?_) hleft hright hx
    intro z hz
    rw [(k186_sample_profile_deriv z).deriv]
    exact mul_nonneg (Real.exp_nonneg _) (hs z (interior_subset hz))

/-- A derivative magnitude bound over a reversed-coordinate cell controls the adjacent
sample-weight differences even when the derivative changes sign. -/
private theorem k186_sample_diff_of_deriv {X : ℝ} (hX : 0 < X) {m : ℕ} (hm : 0 < m) {M : ℝ}
    (hM :
      ∀ z ∈ Set.Icc (k186SampleLog X (m + 1)) (k186SampleLog X m),
        Real.exp (-(9 / 4 : ℝ) * z) * |k186SampleSlope.eval z| ≤ M) :
    |k186SampleWeight X (m + 1) - k186SampleWeight X m| ≤
      (Real.exp (-5) / X * M) * (k186SampleLog X m - k186SampleLog X (m + 1)) := by
  have hz := k186_sample_log_antitone hX hm (Nat.le_succ m)
  have hv :=
    norm_image_sub_le_of_norm_deriv_le_segment'
      (fun z _ ↦ (k186_sample_profile_deriv z).hasDerivWithinAt)
      (fun z h ↦ by
        simpa only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_nonneg _)] using
          hM z (Set.Ico_subset_Icc_self h))
      (k186SampleLog X m) (Set.right_mem_Icc.mpr hz)
  rw [k186_sample_weight_log hX hm, k186_sample_weight_log hX (Nat.succ_pos m), ← mul_sub, abs_mul,
    abs_of_nonneg (div_nonneg (Real.exp_nonneg _) hX.le), abs_sub_comm, mul_assoc]
  exact
    mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs] using hv)
      (div_nonneg (Real.exp_nonneg _) hX.le)

/-- A terminal block inside the support satisfies the slope sign condition for the
decreasing-weight branch of the cell Abel bound if its left coordinate is in the edge radius. -/
theorem k186_sample_edge_cell {X : ℝ} (hX : 0 < X) {a b : ℕ} (hb : 0 < b)
    (hwin : (b : ℝ) ≤ X ^ 2 * Real.exp 10) (hR : k186SampleLog X a ≤ k186SampleEdgeRadius) :
    ∀ z ∈ Set.Icc (k186SampleLog X b) (k186SampleLog X a), 0 ≤ k186SampleSlope.eval z := by
  have hu : 0 < (b : ℝ) / X ^ 2 := div_pos (Nat.cast_pos.mpr hb) (sq_pos_of_pos hX)
  have hU : (b : ℝ) / X ^ 2 ≤ Real.exp 10 :=
    (div_le_iff₀ (sq_pos_of_pos hX)).mpr (by simpa only [mul_comm] using hwin)
  have hL : 0 ≤ k186SampleLog X b := by
    have h := Real.log_le_log hu hU
    rw [Real.log_exp] at h
    exact sub_nonneg.mpr h
  exact fun _ hz ↦ k186_sample_edge_slope (hL.trans hz.1) (hz.2.trans hR)

/-- Discrete Abel summation for the exact principal sum less four times the
prime deficit. The prefix includes the prime-power terms of the principal sum. -/
theorem k186_prime_deficit_abel {u v w : ℕ} (a : DirichletCharacter ℂ u)
    (b : DirichletCharacter ℂ v) (d : DirichletCharacter ℂ w) {X : ℝ} (hX : 1 ≤ X) :
    let N := ⌊X ^ 2 * Real.exp 10⌋₊
    let W := k186SampleWeight X
    let P := k186MangoldtPrefix a b d X
    3 * (squareKernelArithmetic .k186 (1 : DirichletCharacter ℂ 1) X).re -
        4 * k186PrimeDeficit a b d X =
      W N * P N - ∑ m ∈ Finset.Ioc 0 (N - 1), (W (m + 1) - W m) * P m := by
  classical
  intro N W P
  let I := Finset.Ioc 0 N
  let B (m : ℕ) := m.Prime ∧ X < (m : ℝ) ∧ ¬(a m = 1 ∧ b m = 1 ∧ d m = 1)
  let f (m : ℕ) := (if B m then -1 else 3) * ArithmeticFunction.vonMangoldt m
  have hX₀ := zero_lt_one.trans_le hX
  have hprincipal :
    (squareKernelArithmetic .k186 (1 : DirichletCharacter ℂ 1) X).re =
      ∑ m ∈ I, W m * ArithmeticFunction.vonMangoldt m := by
    unfold squareKernelArithmetic
    rw [Complex.re_sum]
    apply Finset.sum_congr rfl
    intro m hm
    obtain ⟨hm₀, hmN⟩ := Finset.mem_Ioc.mp hm
    have hb : (m : ℝ) ≤ X ^ 2 * Real.exp 10 :=
      (Nat.cast_le.mpr hmN).trans (Nat.floor_le (by positivity))
    rw [high_gaussian_square_profile_eq _ (div_pos (Nat.cast_pos.mpr hm₀) (sq_pos_of_pos hX₀))
        ((div_le_iff₀ (sq_pos_of_pos hX₀)).mpr (by rwa [mul_comm]))]
    simp only [MulChar.one_apply (isUnit_of_subsingleton (_ : ZMod 1)), mul_one,
      ← Complex.ofReal_mul, Complex.ofReal_re, W, k186SampleWeight, div_eq_mul_inv]
    ring
  have hd :
    k186PrimeDeficit a b d X = ∑ m ∈ I.filter B, W m * ArithmeticFunction.vonMangoldt m := by
    rw [k186_prime_deficit_real _ _ _ hX₀]
    apply Finset.sum_congr rfl
    intro m _
    dsimp only [W, k186SampleWeight]
    ring
  have hsum :
    3 * (∑ m ∈ I, W m * ArithmeticFunction.vonMangoldt m) -
        4 * (∑ m ∈ I.filter B, W m * ArithmeticFunction.vonMangoldt m) =
      ∑ m ∈ I, W m * f m := by
    rw [Finset.sum_filter, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro m _
    let z := W m * ArithmeticFunction.vonMangoldt m
    change
      3 * z - 4 * (if B m then z else 0) =
        W m * ((if B m then -1 else 3) * ArithmeticFunction.vonMangoldt m)
    by_cases hm : B m
    · rw [ite_eq_left hm, ite_eq_left hm]
      dsimp only [z]
      ring
    · rw [ite_eq_right hm, ite_eq_right hm]
      dsimp only [z]
      ring
  have hN : 0 < N := by
    have he : 1 ≤ Real.exp 10 := by linarith only [Real.add_one_le_exp 10]
    apply Nat.le_floor
    rw [Nat.cast_one]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hX) he
  have h := Finset.sum_Ioc_by_parts W f hN
  have hf₀ : f 0 = 0 := by
    change _ * ArithmeticFunction.vonMangoldt 0 = 0
    rw [ArithmeticFunction.map_zero, mul_zero]
  simp only [smul_eq_mul, zero_add, Finset.range_one, Finset.sum_singleton, hf₀, mul_zero,
    sub_zero] at h
  rw [hprincipal, hd, hsum]
  exact h

/-- The signed coefficient of prefix m in the discrete Abel expression.
At the last sample the coefficient is the endpoint weight itself. -/
noncomputable def k186AbelCoeff (X : ℝ) (N m : ℕ) : ℝ :=
  if m = N then k186SampleWeight X m else k186SampleWeight X m - k186SampleWeight X (m + 1)

/-- A lower Abel estimate that reads only the envelope selected by each coefficient.
At zero coefficient either envelope gives the same zero term. -/
noncomputable def k186AbelLower (X : ℝ) (N : ℕ) (lo hi : ℕ → ℝ) : ℝ :=
  let W := k186SampleWeight X
  W N * (if 0 ≤ W N then lo N else hi N) -
    ∑ m ∈ Finset.Ioc 0 (N - 1),
      let δ := W (m + 1) - W m
      δ * (if 0 ≤ δ then hi m else lo m)

/-- The sum of the successive sample-weight differences on a half-open interval is the
difference between its endpoint weights. -/
private theorem k186_diff_sum (W : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    (∑ m ∈ Finset.Ico a b, (W (m + 1) - W m)) = W b - W a := by
  rw [Finset.sum_Ico_eq_sub _ hab]
  have ht (n : ℕ) : (∑ m ∈ Finset.range n, (W (m + 1) - W m)) = W n - W 0 := by
    simpa only [← Finset.sum_neg_distrib, neg_sub] using
      congrArg Neg.neg (Finset.sum_range_sub' W n)
  rw [ht a, ht b]
  ring

/-- A cell whose weight changes in one direction needs only a constant bound on the
corresponding prefix envelope. Its total charge is the endpoint weight difference
times that constant. -/
private theorem k186_abel_cell_upper (X : ℝ) {a b : ℕ} (hab : a ≤ b) (lo hi : ℕ → ℝ) (C : ℝ)
    (h :
      (∀ m ∈ Finset.Ico a b, k186SampleWeight X m ≤ k186SampleWeight X (m + 1) ∧ hi m ≤ C) ∨
        (∀ m ∈ Finset.Ico a b, k186SampleWeight X (m + 1) ≤ k186SampleWeight X m ∧ C ≤ lo m)) :
    (∑ m ∈ Finset.Ico a b,
        let δ := k186SampleWeight X (m + 1) - k186SampleWeight X m
        δ * (if 0 ≤ δ then hi m else lo m)) ≤
      (k186SampleWeight X b - k186SampleWeight X a) * C := by
  rw [← k186_diff_sum (k186SampleWeight X) hab, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro m hm
  let δ := k186SampleWeight X (m + 1) - k186SampleWeight X m
  change δ * (if 0 ≤ δ then hi m else lo m) ≤ δ * C
  rcases h with hup | hdown
  · obtain ⟨hδ, hC⟩ := hup m hm
    have hδ₀ : 0 ≤ δ := sub_nonneg.mpr hδ
    rw [ite_eq_left hδ₀]
    exact mul_le_mul_of_nonneg_left hC hδ₀
  · obtain ⟨hδ, hC⟩ := hdown m hm
    have hδ₀ : δ ≤ 0 := sub_nonpos.mpr hδ
    by_cases hz : 0 ≤ δ
    · simp only [le_antisymm hδ₀ hz, zero_mul, le_refl]
    · rw [ite_eq_right hz]
      exact mul_le_mul_of_nonpos_left hC hδ₀

/-- The total sample-weight variation of a block is bounded by the derivative cap
times the length of the block in the reversed logarithmic coordinate. -/
private theorem k186_cell_variation {X : ℝ} (hX : 0 < X) {a b : ℕ} (ha : 0 < a) (hab : a ≤ b)
    {M : ℝ}
    (hM :
      ∀ z ∈ Set.Icc (k186SampleLog X b) (k186SampleLog X a),
        Real.exp (-(9 / 4 : ℝ) * z) * |k186SampleSlope.eval z| ≤ M) :
    (∑ m ∈ Finset.Ico a b, |k186SampleWeight X (m + 1) - k186SampleWeight X m|) ≤
      (Real.exp (-5) / X * M) * (k186SampleLog X a - k186SampleLog X b) := by
  rw [← neg_sub (k186SampleLog X b) (k186SampleLog X a), ← k186_diff_sum (k186SampleLog X) hab, ←
    Finset.sum_neg_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro m hm
  obtain ⟨ham, hmb⟩ := Finset.mem_Ico.mp hm
  rw [neg_sub]
  apply k186_sample_diff_of_deriv hX (ha.trans_le ham)
  intro z hz
  exact
    hM z
      ⟨(k186_sample_log_antitone hX (Nat.succ_pos m) hmb).trans hz.1,
        hz.2.trans (k186_sample_log_antitone hX ha ham)⟩

/-- On a block with possibly mixed weight directions, combine the signed endpoint change
with an upper bound for total variation and constants bounding the two prefix envelopes. -/
private theorem k186_abel_cell_variation (X : ℝ) {a b : ℕ} (hab : a ≤ b) (lo hi : ℕ → ℝ) (A B V : ℝ)
    (hV : (∑ m ∈ Finset.Ico a b, |k186SampleWeight X (m + 1) - k186SampleWeight X m|) ≤ V)
    (hC : ∀ m ∈ Finset.Ico a b, A ≤ lo m ∧ hi m ≤ B) :
    (∑ m ∈ Finset.Ico a b,
        let δ := k186SampleWeight X (m + 1) - k186SampleWeight X m
        δ * (if 0 ≤ δ then hi m else lo m)) ≤
      (k186SampleWeight X b - k186SampleWeight X a) * ((A + B) / 2) + V * (|B - A| / 2) := by
  let W := k186SampleWeight X
  let D (m : ℕ) := W (m + 1) - W m
  have hterm (m : ℕ) (hm : m ∈ Finset.Ico a b) :
    D m * (if 0 ≤ D m then hi m else lo m) ≤ D m * ((A + B) / 2) + |D m| * (|B - A| / 2) := by
    obtain ⟨hlo, hhi⟩ := hC m hm
    by_cases hs : 0 ≤ D m
    · rw [ite_eq_left hs, abs_of_nonneg hs]
      exact
        (mul_le_mul_of_nonneg_left hhi hs).trans
          (by nlinarith only [mul_le_mul_of_nonneg_left (le_abs_self (B - A)) hs])
    · have hn := (lt_of_not_ge hs).le
      rw [ite_eq_right hs, abs_of_nonpos hn]
      exact
        (mul_le_mul_of_nonpos_left hlo hn).trans
          (by nlinarith only [mul_le_mul_of_nonpos_left (le_abs_self (B - A)) hn])
  calc
    _ ≤ ∑ m ∈ Finset.Ico a b, (D m * ((A + B) / 2) + |D m| * (|B - A| / 2)) :=
      Finset.sum_le_sum hterm
    _ = (W b - W a) * ((A + B) / 2) + (∑ m ∈ Finset.Ico a b, |D m|) * (|B - A| / 2) := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, k186_diff_sum W hab]
    _ ≤ _ :=
      add_le_add le_rfl
        (mul_le_mul_of_nonneg_right hV
          (show 0 ≤ |B - A| / 2 from div_nonneg (abs_nonneg _) (by norm_num only)))

/-- Bound the signed Abel expression by a finite partition into cells of one weight
direction. The last sample is kept as its own endpoint term. -/
theorem k186_abel_lower_of_cells {ι : Type*} (X : ℝ) (N : ℕ) (lo hi : ℕ → ℝ) (J : Finset ι)
    (a b : ι → ℕ) (C : ι → ℝ)
    (hdis : (↑J : Set ι).PairwiseDisjoint (fun j ↦ Finset.Ico (a j) (b j)))
    (hcover : J.biUnion (fun j ↦ Finset.Ico (a j) (b j)) = Finset.Ioc 0 (N - 1))
    (hcell :
      ∀ j ∈ J,
        a j ≤ b j ∧
          ((∀ m ∈ Finset.Ico (a j) (b j),
              k186SampleWeight X m ≤ k186SampleWeight X (m + 1) ∧ hi m ≤ C j) ∨
            (∀ m ∈ Finset.Ico (a j) (b j),
              k186SampleWeight X (m + 1) ≤ k186SampleWeight X m ∧ C j ≤ lo m))) :
    k186SampleWeight X N * (if 0 ≤ k186SampleWeight X N then lo N else hi N) -
        ∑ j ∈ J, (k186SampleWeight X (b j) - k186SampleWeight X (a j)) * C j ≤
      k186AbelLower X N lo hi := by
  dsimp only [k186AbelLower]
  rw [← hcover, Finset.sum_biUnion hdis]
  exact
    sub_le_sub_left
      (Finset.sum_le_sum
        (fun j hj ↦ k186_abel_cell_upper X (hcell j hj).1 lo hi (C j) (hcell j hj).2))
      _

/-- Bound the arithmetic correction by discrete Abel summation.
A coefficient of positive sign needs a lower prefix bound, and a negative
coefficient needs an upper prefix bound. Zero coefficients need neither. -/
theorem k186_arithmetic_of_prefix_envelopes {u v w : ℕ} (a : DirichletCharacter ℂ u)
    (b : DirichletCharacter ℂ v) (d : DirichletCharacter ℂ w) {X : ℝ} (hX : 1 ≤ X) (lo hi : ℕ → ℝ) :
    let N := ⌊X ^ 2 * Real.exp 10⌋₊
    (∀ m ≤ N,
        (0 < k186AbelCoeff X N m → lo m ≤ k186MangoldtPrefix a b d X m) ∧
          (k186AbelCoeff X N m < 0 → k186MangoldtPrefix a b d X m ≤ hi m)) →
      k186AbelLower X N lo hi ≤
        3 * (squareKernelArithmetic .k186 (1 : DirichletCharacter ℂ 1) X).re -
          4 * k186PrimeDeficit a b d X := by
  intro N h
  let W := k186SampleWeight X
  rw [k186_prime_deficit_abel a b d hX]
  unfold k186AbelLower
  apply sub_le_sub
  · have hN := h N le_rfl
    rw [k186AbelCoeff, ite_eq_left rfl] at hN
    change W N * (if 0 ≤ W N then lo N else hi N) ≤ W N * k186MangoldtPrefix a b d X N
    rcases lt_trichotomy (W N) 0 with hn | hz | hp
    · rw [ite_eq_right (not_le.mpr hn)]
      exact mul_le_mul_of_nonpos_left (hN.2 hn) hn.le
    · rw [hz, zero_mul, zero_mul]
    · rw [ite_eq_left hp.le]
      exact mul_le_mul_of_nonneg_left (hN.1 hp) hp.le
  · apply Finset.sum_le_sum
    intro m hm
    have hmN := (Finset.mem_Ioc.mp hm).2
    have hne : m ≠ N :=
      (lt_of_le_of_lt hmN
          (Nat.sub_lt ((Finset.mem_Ioc.mp hm).1.trans_le (hmN.trans (Nat.sub_le _ _)))
            Nat.one_pos)).ne
    have hb := h m (hmN.trans (Nat.sub_le _ _))
    rw [k186AbelCoeff, ite_eq_right hne] at hb
    let δ := W (m + 1) - W m
    change δ * k186MangoldtPrefix a b d X m ≤ δ * (if 0 ≤ δ then hi m else lo m)
    rcases lt_trichotomy δ 0 with hn | hz | hp
    · rw [ite_eq_right (not_le.mpr hn)]
      have hd : W (m + 1) - W m < 0 := hn
      exact mul_le_mul_of_nonpos_left (hb.1 (by linarith only [hd])) hn.le
    · rw [hz, zero_mul, zero_mul]
    · rw [ite_eq_left hp.le]
      have hd : 0 < W (m + 1) - W m := hp
      exact mul_le_mul_of_nonneg_left (hb.2 (by linarith only [hd])) hp.le

/-- Below the trial cutoff the prefix is exactly three times the principal
Mangoldt sum, including at the cutoff itself. -/
theorem k186_mangoldt_prefix_small {u v w N : ℕ} (a : DirichletCharacter ℂ u)
    (b : DirichletCharacter ℂ v) (d : DirichletCharacter ℂ w) {X : ℝ} (hN : (N : ℝ) ≤ X) :
    k186MangoldtPrefix a b d X N = 3 * Chebyshev.psi N := by
  classical
  unfold k186MangoldtPrefix Chebyshev.psi
  rw [Nat.floor_natCast, Finset.mul_sum]
  have hsubset : Finset.Ioc 0 N ⊆ Finset.range (N + 1) := fun m hm ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Ioc.mp hm).2)
  rw [←
    Finset.sum_subset hsubset
      (fun m hm hnI ↦ by
        have hm₀ : m = 0 :=
          Nat.eq_zero_of_not_pos
            (fun h ↦ hnI (Finset.mem_Ioc.mpr ⟨h, Nat.le_of_lt_succ (Finset.mem_range.mp hm)⟩))
        rw [hm₀, ArithmeticFunction.map_zero, mul_zero])]
  apply Finset.sum_congr rfl
  intro m hm
  have h := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hm).2).trans hN
  rw [ite_eq_right (fun hh ↦ (not_lt_of_ge h) hh.2.1)]

/-- Include the zero argument in the principal Mangoldt prefix. -/
private theorem k186_psi_eq_range (N : ℕ) :
    Chebyshev.psi N = ∑ m ∈ Finset.range (N + 1), ArithmeticFunction.vonMangoldt m := by
  rw [Chebyshev.psi, Nat.floor_natCast]
  apply Finset.sum_subset
  · exact fun m hm ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Ioc.mp hm).2)
  · intro m hm hnI
    have hm₀ : m = 0 :=
      Nat.eq_zero_of_not_pos
        (fun h ↦ hnI (Finset.mem_Ioc.mpr ⟨h, Nat.le_of_lt_succ (Finset.mem_range.mp hm)⟩))
    rw [hm₀, ArithmeticFunction.map_zero]

/-- The composite Mangoldt mass, with a zero term added at the origin. -/
private theorem k186_composite_eq_range (N : ℕ) :
    Chebyshev.psi N - Chebyshev.theta N =
      ∑ m ∈ Finset.range (N + 1), if m.Prime then 0 else ArithmeticFunction.vonMangoldt m := by
  classical
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast, Finset.sum_filter]
  simp only [ite_not]
  apply Finset.sum_subset
  · exact fun m hm ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Ioc.mp hm).2)
  · intro m hm hnI
    have hm₀ : m = 0 :=
      Nat.eq_zero_of_not_pos
        (fun h ↦ hnI (Finset.mem_Ioc.mpr ⟨h, Nat.le_of_lt_succ (Finset.mem_range.mp hm)⟩))
    rw [hm₀, ArithmeticFunction.map_zero, ite_self]

/-- The K186 prefix increment loses at most one prime mass and gains
three composite Mangoldt masses. Its upper bound is three total masses. -/
theorem k186_prefix_increment_bounds {u v w : ℕ} (a : DirichletCharacter ℂ u)
    (b : DirichletCharacter ℂ v) (d : DirichletCharacter ℂ w) (X : ℝ) {M N : ℕ} (hMN : M ≤ N) :
    let A := Chebyshev.psi N - Chebyshev.psi M
    let B := Chebyshev.theta N - Chebyshev.theta M
    3 * A - 4 * B ≤ k186MangoldtPrefix a b d X N - k186MangoldtPrefix a b d X M ∧
      k186MangoldtPrefix a b d X N - k186MangoldtPrefix a b d X M ≤ 3 * A := by
  classical
  intro A B
  let I := Finset.Ico (M + 1) (N + 1)
  let f (m : ℕ) :=
    (if m.Prime ∧ X < (m : ℝ) ∧ ¬(a m = 1 ∧ b m = 1 ∧ d m = 1) then -1 else 3) *
      ArithmeticFunction.vonMangoldt m
  have hA : A = ∑ m ∈ I, ArithmeticFunction.vonMangoldt m := by
    dsimp only [A, I]
    rw [k186_psi_eq_range N, k186_psi_eq_range M, ←
      Finset.sum_range_add_sum_Ico _ (Nat.succ_le_succ hMN), add_sub_cancel_left]
  have hP : k186MangoldtPrefix a b d X N - k186MangoldtPrefix a b d X M = ∑ m ∈ I, f m := by
    change (∑ m ∈ Finset.range (N + 1), f m) - (∑ m ∈ Finset.range (M + 1), f m) = _
    rw [← Finset.sum_range_add_sum_Ico f (Nat.succ_le_succ hMN), add_sub_cancel_left]
  let g (m : ℕ) := if m.Prime then 0 else ArithmeticFunction.vonMangoldt m
  have hB : A - B = ∑ m ∈ I, g m := by
    dsimp only [A, B, I]
    rw [show
        Chebyshev.psi N - Chebyshev.psi M - (Chebyshev.theta N - Chebyshev.theta M) =
          (Chebyshev.psi N - Chebyshev.theta N) - (Chebyshev.psi M - Chebyshev.theta M)
        by ring,
      k186_composite_eq_range N, k186_composite_eq_range M]
    change (∑ m ∈ Finset.range (N + 1), g m) - (∑ m ∈ Finset.range (M + 1), g m) = _
    rw [← Finset.sum_range_add_sum_Ico g (Nat.succ_le_succ hMN), add_sub_cancel_left]
  have hlo : 3 * A - 4 * B = -A + 4 * (A - B) := by ring
  rw [hlo, hB, hA, hP, ← Finset.sum_neg_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  constructor
  · apply Finset.sum_le_sum
    intro m _
    by_cases hm : m.Prime
    · simp only [g, ite_eq_left hm, mul_zero, add_zero]
      rw [← neg_one_mul]
      dsimp only [f]
      apply mul_le_mul_of_nonneg_right _ ArithmeticFunction.vonMangoldt_nonneg
      split <;> norm_num only
    · simp only [g, ite_eq_right hm, f, hm, false_and, ite_false]
      ring_nf
      exact le_rfl
  · rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro m _
    dsimp only [f]
    apply mul_le_mul_of_nonneg_right _ ArithmeticFunction.vonMangoldt_nonneg
    split <;> norm_num only

/-- A tail lower bound can be raised by the unconditional bound from the
trial cutoff. The initial prefix is known exactly. -/
noncomputable def k186LowerEnvelope (X : ℝ) (env : ℕ → ℝ) (m : ℕ) : ℝ :=
  if (m : ℝ) ≤ X then 3 * Chebyshev.psi m
  else max (env m) (3 * Chebyshev.psi m - 4 * (Chebyshev.theta m - Chebyshev.theta X))

/-- A tail upper bound can be capped by three principal Mangoldt sums.
The initial prefix is known exactly. -/
noncomputable def k186UpperEnvelope (X : ℝ) (env : ℕ → ℝ) (m : ℕ) : ℝ :=
  if (m : ℝ) ≤ X then 3 * Chebyshev.psi m else min (env m) (3 * Chebyshev.psi m)

/-- Propagate the lower envelope at checkpoint j to m using the increment
bound for the order of j and m. -/
noncomputable def k186CheckpointLower (X : ℝ) (lo : ℕ → ℝ) (j m : ℕ) : ℝ :=
  let A := k186LowerEnvelope X lo j
  if j ≤ m then
    A + 3 * (Chebyshev.psi m - Chebyshev.psi j) - 4 * (Chebyshev.theta m - Chebyshev.theta j)
  else A - 3 * (Chebyshev.psi j - Chebyshev.psi m)

/-- Propagate the upper envelope at checkpoint j to m using the increment
bound for the order of j and m. -/
noncomputable def k186CheckpointUpper (X : ℝ) (hi : ℕ → ℝ) (j m : ℕ) : ℝ :=
  let B := k186UpperEnvelope X hi j
  if j ≤ m then B + 3 * (Chebyshev.psi m - Chebyshev.psi j)
  else B - 3 * (Chebyshev.psi j - Chebyshev.psi m) + 4 * (Chebyshev.theta j - Chebyshev.theta m)

/-- Within the far sampling window, the prefix is exactly the three
ordinary twisted sums when all primes up to the trial cutoff have trivial pair values. -/
theorem k186_prefix_eq_pair_mangoldt {n p q r N : ℕ} [NeZero p] [NeZero q] [NeZero r]
    (hu : UniformKorseltTriple n) (hprod : n = p * q * r) (hp : Odd p) (hq : Odd q) (hr : Odd r)
    (hL : 184 ≤ Real.log n) {c : ℝ} (hc : 0 ≤ c) (hc₁ : c ≤ 1)
    (hX : Real.exp 10 ≤ c * Real.log n ^ 2)
    (hN : (N : ℝ) ≤ (c * Real.log n ^ 2) ^ 2 * Real.exp 10) :
    let X := c * Real.log n ^ 2
    let a := NumberTheory.complexJacobiNumeratorCharacter (p * q) (hp.mul hq)
    let b := NumberTheory.complexJacobiNumeratorCharacter (p * r) (hp.mul hr)
    let d := NumberTheory.complexJacobiNumeratorCharacter (q * r) (hq.mul hr)
    (∀ l : ℕ, l.Prime → (l : ℝ) ≤ X → a l = 1 ∧ b l = 1 ∧ d l = 1) →
      k186MangoldtPrefix a b d X N = k186PairMangoldt a b d N := by
  intro X a b d hsmall
  rw [k186_prefix_pair_sum hu hprod hp hq hr hL hc hc₁ hN hsmall,
    k186_power_deficit_eq_zero hu hprod hp hq hr hL hc hc₁ hX hN hsmall, mul_zero, add_zero]

/-- The exact principal prefix and the increment bounds extend estimates for
the ordinary twisted sums to lower and upper bounds for the Abel prefix. -/
private theorem k186_clamp_pair_at {u v w : ℕ} (a : DirichletCharacter ℂ u)
    (b : DirichletCharacter ℂ v) (d : DirichletCharacter ℂ w) {X : ℝ} (hX : 0 ≤ X) (lo hi : ℕ → ℝ)
    (m : ℕ) {P Q : Prop} (heq : k186MangoldtPrefix a b d X m = k186PairMangoldt a b d m)
    (hpair :
      X < (m : ℝ) → (P → lo m ≤ k186PairMangoldt a b d m) ∧ (Q → k186PairMangoldt a b d m ≤ hi m)) :
    (P → k186LowerEnvelope X lo m ≤ k186MangoldtPrefix a b d X m) ∧
      (Q → k186MangoldtPrefix a b d X m ≤ k186UpperEnvelope X hi m) := by
  by_cases hsmall : (m : ℝ) ≤ X
  · rw [k186_mangoldt_prefix_small a b d hsmall]
    simp only [k186LowerEnvelope, k186UpperEnvelope, ite_eq_left hsmall, le_refl, implies_true,
      and_self]
  · have hfloor := Nat.floor_le hX
    have hM : ⌊X⌋₊ ≤ m := Nat.cast_le.mp (hfloor.trans (le_of_not_ge hsmall))
    have hstep := k186_prefix_increment_bounds a b d X hM
    rw [k186_mangoldt_prefix_small a b d hfloor] at hstep
    have hψ : Chebyshev.psi (⌊X⌋₊ : ℕ) = Chebyshev.psi X := by
      simp only [Chebyshev.psi, Nat.floor_natCast]
    have hθ : Chebyshev.theta (⌊X⌋₊ : ℕ) = Chebyshev.theta X := by
      simp only [Chebyshev.theta, Nat.floor_natCast]
    rw [hψ, hθ] at hstep
    obtain ⟨hl, hh⟩ := hpair (lt_of_not_ge hsmall)
    simp only [k186LowerEnvelope, k186UpperEnvelope, ite_eq_right hsmall]
    exact
      ⟨fun h ↦ max_le ((hl h).trans_eq heq.symm) (by linarith only [hstep.1]), fun h ↦
        le_min (heq.trans_le (hh h)) (by linarith only [hstep.2])⟩

/-- Extend the needed side of the estimate at a single selected checkpoint
to each nonzero Abel coefficient. The checkpoint may lie on either side. -/
theorem k186_pair_bounds_from_checkpoints {u v w N : ℕ} (a : DirichletCharacter ℂ u)
    (b : DirichletCharacter ℂ v) (d : DirichletCharacter ℂ w) {X : ℝ} (hX : 0 ≤ X) (anchor : ℕ → ℕ)
    (lo hi : ℕ → ℝ) (heq : ∀ m ≤ N, k186MangoldtPrefix a b d X m = k186PairMangoldt a b d m)
    (hanchor :
      ∀ m ≤ N,
        X < (m : ℝ) →
          k186AbelCoeff X N m ≠ 0 →
          anchor m ≤ N ∧
            (X < (anchor m : ℝ) →
              (0 < k186AbelCoeff X N m → lo (anchor m) ≤ k186PairMangoldt a b d (anchor m)) ∧
                (k186AbelCoeff X N m < 0 → k186PairMangoldt a b d (anchor m) ≤ hi (anchor m)))) :
    ∀ m ≤ N,
      X < (m : ℝ) →
        (0 < k186AbelCoeff X N m →
            k186CheckpointLower X lo (anchor m) m ≤ k186PairMangoldt a b d m) ∧
          (k186AbelCoeff X N m < 0 →
            k186PairMangoldt a b d m ≤ k186CheckpointUpper X hi (anchor m) m) := by
  intro m hm htail
  by_cases hz : k186AbelCoeff X N m = 0
  · exact ⟨fun h ↦ False.elim (h.ne' hz), fun h ↦ False.elim (h.ne hz)⟩
  obtain ⟨hj, hb⟩ := hanchor m hm htail hz
  have ha := k186_clamp_pair_at a b d hX lo hi _ (heq _ hj) hb
  rw [← heq m hm]
  by_cases horder : anchor m ≤ m
  · have hstep := k186_prefix_increment_bounds a b d X horder
    simp only [k186CheckpointLower, k186CheckpointUpper, ite_eq_left horder]
    exact ⟨fun h ↦ by linarith only [ha.1 h, hstep.1], fun h ↦ by linarith only [ha.2 h, hstep.2]⟩
  · have hstep := k186_prefix_increment_bounds a b d X (Nat.le_of_lt (lt_of_not_ge horder))
    simp only [k186CheckpointLower, k186CheckpointUpper, ite_eq_right horder]
    exact ⟨fun h ↦ by linarith only [ha.1 h, hstep.2], fun h ↦ by linarith only [ha.2 h, hstep.1]⟩

/-- Ordinary pair-character Mangoldt envelopes suffice for the arithmetic
correction above X. Below or at X the envelopes use the known principal prefix. -/
theorem k186_arithmetic_of_pair_envelopes {n p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]
    (hu : UniformKorseltTriple n) (hprod : n = p * q * r) (hp : Odd p) (hq : Odd q) (hr : Odd r)
    (hL : 184 ≤ Real.log n) {c : ℝ} (hc : 0 ≤ c) (hc₁ : c ≤ 1)
    (hX : Real.exp 10 ≤ c * Real.log n ^ 2) (lo hi : ℕ → ℝ) :
    let X := c * Real.log n ^ 2
    let a := NumberTheory.complexJacobiNumeratorCharacter (p * q) (hp.mul hq)
    let b := NumberTheory.complexJacobiNumeratorCharacter (p * r) (hp.mul hr)
    let d := NumberTheory.complexJacobiNumeratorCharacter (q * r) (hq.mul hr)
    let N := ⌊X ^ 2 * Real.exp 10⌋₊
    let A := k186LowerEnvelope X lo
    let B := k186UpperEnvelope X hi
    (∀ l : ℕ, l.Prime → (l : ℝ) ≤ X → a l = 1 ∧ b l = 1 ∧ d l = 1) →
      (∀ m ≤ N,
        X < (m : ℝ) →
          (0 < k186AbelCoeff X N m → lo m ≤ k186PairMangoldt a b d m) ∧
            (k186AbelCoeff X N m < 0 → k186PairMangoldt a b d m ≤ hi m)) →
      k186AbelLower X N A B ≤
        3 * (squareKernelArithmetic .k186 (1 : DirichletCharacter ℂ 1) X).re -
          4 * k186PrimeDeficit a b d X := by
  intro X a b d N A B hsmall hpair
  have hX₁ : 1 ≤ X := (Real.one_le_exp (by norm_num only)).trans hX
  apply k186_arithmetic_of_prefix_envelopes a b d hX₁ A B
  intro m hm
  have hbound : (m : ℝ) ≤ X ^ 2 * Real.exp 10 :=
    (Nat.cast_le.mpr hm).trans (Nat.floor_le (by positivity))
  exact
    k186_clamp_pair_at a b d ((Real.exp_nonneg 10).trans hX) lo hi m
      (k186_prefix_eq_pair_mangoldt hu hprod hp hq hr hL hc hc₁ hX hbound hsmall) (hpair m hm)

/-- Under GRH a lower bound on the Abel expression of the Mangoldt prefixes
suffices for a rejecting prime at either planned far cutoff. -/
theorem k186_witness_of_mangoldt_prefix :
    ∃ C : ℝ,
      0 ≤ C ∧
        ∀ (_hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) {n p q r : ℕ} [NeZero n]
          [NeZero p] [NeZero q] [NeZero r] [Fact p.Prime] [Fact q.Prime] [Fact r.Prime]
          [Fact (2 < p)] [Fact (2 < q)] [Fact (2 < r)] (_hn : 1 < n) (_ho : Odd n)
          (_hu : UniformKorseltTriple n) (_hprod : n = p * q * r) (hp : Odd p) (hq : Odd q)
          (hr : Odd r) {c η S C₃ : ℝ} (_hlarge : 2 * 10 ^ 12 ≤ Real.log n) (_hC : 0 ≤ 11 / 50 + C₃)
          (_htarget :
            (c = 0.269999 ∧ η = 1 / 23000 ∧ S = 10000) ∨ (c = 0.2499 ∧ η = 1 / 70 ∧ S = 50))
          (_hstart : (S * (11 / 50 + C₃)) ^ 2 ≤ Real.log n),
          let L := Real.log n
          let X := c * L ^ 2
          let a := NumberTheory.complexJacobiNumeratorCharacter (p * q) (hp.mul hq)
          let b := NumberTheory.complexJacobiNumeratorCharacter (p * r) (hp.mul hr)
          let d := NumberTheory.complexJacobiNumeratorCharacter (q * r) (hq.mul hr)
          let N := ⌊X ^ 2 * Real.exp 10⌋₊
          let W := k186SampleWeight X
          let P := k186MangoldtPrefix a b d X
          60 ≤ Real.log X →
            ((∀ l : ℕ, l.Prime → (l : ℝ) ≤ X → PrimeTest.StrongMillerRabinPass n (l : ZMod n)) →
              ((104 / 25) * η - 11 / 50) * L - (104 / 25) * C₃ * Real.log L ^ 2 + 3 * C ≤
                W N * P N - ∑ m ∈ Finset.Ioc 0 (N - 1), (W (m + 1) - W m) * P m) →
            HasRejectingPrime n X := by
  obtain ⟨C, hC, hw⟩ := k186_witness_of_prime_deficit
  refine ⟨C, hC, ?_⟩
  intro hGRH n p q r _ _ _ _ _ _ _ _ _ _ hn ho hu hprod hp hq hr c η S C₃ hlarge hC₃ htarget hstart
    L X a b d N W P hx hab
  apply hw hGRH hn ho hu hprod hp hq hr hlarge hC₃ htarget hstart hx
  intro hpass
  have hc : 0 < c := by rcases htarget with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ <;> norm_num only
  have hX : 0 < X := mul_pos hc (pow_pos (by linarith only [hlarge] : 0 < Real.log n) 2)
  have hX₁ := (Real.log_pos_iff hX.le).mp (by linarith only [hx] : 0 < Real.log X)
  exact (hab hpass).trans_eq (k186_prime_deficit_abel a b d hX₁.le).symm

/-- Under GRH, envelopes for the ordinary pair-character Mangoldt sums
suffice to reject at either planned far cutoff if their Abel bound meets
the phase margin. Only arguments above the trial cutoff need envelopes. -/
theorem k186_witness_of_pair_envelopes :
    ∃ C : ℝ,
      0 ≤ C ∧
        ∀ (_hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) {n p q r : ℕ} [NeZero n]
          [NeZero p] [NeZero q] [NeZero r] [Fact p.Prime] [Fact q.Prime] [Fact r.Prime]
          [Fact (2 < p)] [Fact (2 < q)] [Fact (2 < r)] (_hn : 1 < n) (_ho : Odd n)
          (_hu : UniformKorseltTriple n) (_hprod : n = p * q * r) (hp : Odd p) (hq : Odd q)
          (hr : Odd r) {c η S C₃ : ℝ} (_hlarge : 2 * 10 ^ 12 ≤ Real.log n) (_hC : 0 ≤ 11 / 50 + C₃)
          (_htarget :
            (c = 0.269999 ∧ η = 1 / 23000 ∧ S = 10000) ∨ (c = 0.2499 ∧ η = 1 / 70 ∧ S = 50))
          (_hstart : (S * (11 / 50 + C₃)) ^ 2 ≤ Real.log n),
          let L := Real.log n
          let X := c * L ^ 2
          let a := NumberTheory.complexJacobiNumeratorCharacter (p * q) (hp.mul hq)
          let b := NumberTheory.complexJacobiNumeratorCharacter (p * r) (hp.mul hr)
          let d := NumberTheory.complexJacobiNumeratorCharacter (q * r) (hq.mul hr)
          let N := ⌊X ^ 2 * Real.exp 10⌋₊
          60 ≤ Real.log X →
            ((∀ l : ℕ, l.Prime → (l : ℝ) ≤ X → PrimeTest.StrongMillerRabinPass n (l : ZMod n)) →
                ∃ lo hi : ℕ → ℝ,
                  (∀ m ≤ N,
                      X < (m : ℝ) →
                        (0 < k186AbelCoeff X N m → lo m ≤ k186PairMangoldt a b d m) ∧
                          (k186AbelCoeff X N m < 0 → k186PairMangoldt a b d m ≤ hi m)) ∧
                    let A := k186LowerEnvelope X lo
                    let B := k186UpperEnvelope X hi
                    ((104 / 25) * η - 11 / 50) * L - (104 / 25) * C₃ * Real.log L ^ 2 + 3 * C ≤
                      k186AbelLower X N A B) →
              HasRejectingPrime n X := by
  obtain ⟨C, hC, hw⟩ := k186_witness_of_prime_deficit
  refine ⟨C, hC, ?_⟩
  intro hGRH n p q r _ _ _ _ _ _ _ _ _ _ hn ho hu hprod hp hq hr c η S C₃ hlarge hC₃ htarget hstart
    L X a b d N hx hab
  apply hw hGRH hn ho hu hprod hp hq hr hlarge hC₃ htarget hstart hx
  intro hpass
  have hc : 0 < c := by rcases htarget with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ <;> norm_num only
  have hc₁ : c ≤ 1 := by rcases htarget with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ <;> norm_num only
  have hX : 0 < X := mul_pos hc (pow_pos (by linarith only [hlarge] : 0 < L) 2)
  have hexp : Real.exp 10 ≤ X := by
    rw [← Real.exp_log hX]
    exact Real.exp_le_exp.mpr (by linarith only [hx])
  obtain ⟨lo, hi, hpair, habel⟩ := hab hpass
  obtain ⟨_, _, _, _, _, _, hsmall⟩ := pair_data_of_uniform_pass hn ho hu hprod hp hq hr X hpass
  exact
    habel.trans
      (k186_arithmetic_of_pair_envelopes hu hprod hp hq hr (by linarith only [hlarge]) hc.le hc₁
        hexp lo hi hsmall hpair)

/-- Use one checkpoint on either side of each active Abel term.
The signed increment bounds transfer its estimate to the needed prefix. -/
theorem k186_witness_of_pair_checkpoints :
    ∃ C : ℝ,
      0 ≤ C ∧
        ∀ (_hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) {n p q r : ℕ} [NeZero n]
          [NeZero p] [NeZero q] [NeZero r] [Fact p.Prime] [Fact q.Prime] [Fact r.Prime]
          [Fact (2 < p)] [Fact (2 < q)] [Fact (2 < r)] (_hn : 1 < n) (_ho : Odd n)
          (_hu : UniformKorseltTriple n) (_hprod : n = p * q * r) (hp : Odd p) (hq : Odd q)
          (hr : Odd r) {c η S C₃ : ℝ} (_hlarge : 2 * 10 ^ 12 ≤ Real.log n) (_hC : 0 ≤ 11 / 50 + C₃)
          (_htarget :
            (c = 0.269999 ∧ η = 1 / 23000 ∧ S = 10000) ∨ (c = 0.2499 ∧ η = 1 / 70 ∧ S = 50))
          (_hstart : (S * (11 / 50 + C₃)) ^ 2 ≤ Real.log n),
          let L := Real.log n
          let X := c * L ^ 2
          let a := NumberTheory.complexJacobiNumeratorCharacter (p * q) (hp.mul hq)
          let b := NumberTheory.complexJacobiNumeratorCharacter (p * r) (hp.mul hr)
          let d := NumberTheory.complexJacobiNumeratorCharacter (q * r) (hq.mul hr)
          let N := ⌊X ^ 2 * Real.exp 10⌋₊
          60 ≤ Real.log X →
            ((∀ l : ℕ, l.Prime → (l : ℝ) ≤ X → PrimeTest.StrongMillerRabinPass n (l : ZMod n)) →
                ∃ (anchor : ℕ → ℕ) (lo hi : ℕ → ℝ),
                  (∀ m ≤ N,
                      X < (m : ℝ) →
                        k186AbelCoeff X N m ≠ 0 →
                        anchor m ≤ N ∧
                          (X < (anchor m : ℝ) →
                            (0 < k186AbelCoeff X N m →
                                lo (anchor m) ≤ k186PairMangoldt a b d (anchor m) ∨
                                  ((2 : ℝ) ^ 24 ≤ anchor m ∧
                                    lo (anchor m) ≤
                                      -k186PairBound (p * q) (p * r) (q * r) (anchor m))) ∧
                              (k186AbelCoeff X N m < 0 →
                                k186PairMangoldt a b d (anchor m) ≤ hi (anchor m) ∨
                                  ((2 : ℝ) ^ 24 ≤ anchor m ∧
                                    k186PairBound (p * q) (p * r) (q * r) (anchor m) ≤
                                      hi (anchor m))))) ∧
                    let A := k186LowerEnvelope X (fun m ↦ k186CheckpointLower X lo (anchor m) m)
                    let B := k186UpperEnvelope X (fun m ↦ k186CheckpointUpper X hi (anchor m) m)
                    ((104 / 25) * η - 11 / 50) * L - (104 / 25) * C₃ * Real.log L ^ 2 + 3 * C ≤
                      k186AbelLower X N A B) →
              HasRejectingPrime n X := by
  obtain ⟨C, hC, hw⟩ := k186_witness_of_pair_envelopes
  refine ⟨C, hC, ?_⟩
  intro hGRH n p q r _ _ _ _ _ _ _ _ _ _ hn ho hu hprod hp hq hr c η S C₃ hlarge hC₃ htarget hstart
    L X a b d N hx hab
  apply hw hGRH hn ho hu hprod hp hq hr hlarge hC₃ htarget hstart hx
  intro hpass
  have hc : 0 < c := by rcases htarget with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ <;> norm_num only
  have hc₁ : c ≤ 1 := by rcases htarget with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ <;> norm_num only
  have hX : 0 < X := mul_pos hc (pow_pos (by linarith only [hlarge] : 0 < L) 2)
  have hexp : Real.exp 10 ≤ X := by
    rw [← Real.exp_log hX]
    exact Real.exp_le_exp.mpr (by linarith only [hx])
  obtain ⟨anchor, lo, hi, hanchor, habel⟩ := hab hpass
  obtain ⟨hu₂, hv₂, hw₂, ha, hb, hd, hsmall⟩ :=
    pair_data_of_uniform_pass hn ho hu hprod hp hq hr X hpass
  have heq (m : ℕ) (hm : m ≤ N) : k186MangoldtPrefix a b d X m = k186PairMangoldt a b d m :=
    k186_prefix_eq_pair_mangoldt hu hprod hp hq hr (by linarith only [hlarge]) hc.le hc₁ hexp
      ((Nat.cast_le.mpr hm).trans (Nat.floor_le (by positivity))) hsmall
  refine ⟨_, _, k186_pair_bounds_from_checkpoints a b d hX.le anchor lo hi heq ?_, habel⟩
  intro m hm htail hne
  obtain ⟨hj, hjbounds⟩ := hanchor m hm htail hne
  refine ⟨hj, fun hXj ↦ ?_⟩
  obtain ⟨hlo, hhi⟩ := hjbounds hXj
  have hgrh (ht : (2 : ℝ) ^ 24 ≤ anchor m) :=
    abs_le.mp
      (k186_pair_abs_le_GRH hGRH ⟨hu₂, ha.1, ha.2.1⟩ ⟨hv₂, hb.1, hb.2.1⟩ ⟨hw₂, hd.1, hd.2.1⟩ ht)
  exact
    ⟨fun hs ↦ (hlo hs).elim id (fun h ↦ h.2.trans (hgrh h.1).1), fun hs ↦
      (hhi hs).elim id (fun h ↦ (hgrh h.1).2.trans h.2)⟩

/-- In the squared K186 cutoff window the weighted fourth-root Euler deficit
is supported exactly on multiples of large inert primes. Coprimality with
the input excludes ramified factors throughout the interval. -/
theorem k186_euler_window_deficit {n p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]
    (hu : UniformKorseltTriple n) (hprod : n = p * q * r) (hL : 184 ≤ Real.log n) (hp : Odd p)
    (hq : Odd q) (hr : Odd r) {c : ℝ} (hc : c ∈ Set.Icc 0 1) (N : ℕ) (w : ℕ → ℝ) :
    let X := c * Real.log n ^ 2
    let a := NumberTheory.complexJacobiNumeratorCharacter (p * q) (hp.mul hq)
    let b := NumberTheory.complexJacobiNumeratorCharacter (p * r) (hp.mul hr)
    let d := NumberTheory.complexJacobiNumeratorCharacter (q * r) (hq.mul hr)
    let kind := fun l : ℕ ↦ pairEulerKind (a l) (b l) (d l)
    (N : ℝ) ≤ X ^ 2 →
      (∀ l : ℕ, l.Prime → (l : ℝ) ≤ X → a l = 1 ∧ b l = 1 ∧ d l = 1) →
      (∑ m ∈ Finset.Icc 1 N, (1 - (pairEulerCoeff (fun l ↦ (kind l).coeff) m : ℝ)) * w m) =
        (by
          classical
            exact
            ∑
              m ∈
                (Finset.Icc 1 N).filter
                  (fun m ↦ ∃ l : ℕ, l.Prime ∧ l ∣ m ∧ X < (l : ℝ) ∧ kind l = .inert),
              w m) := by
  intro X a b d kind hN hsmall
  apply pair_euler_window_deficit kind (mul_nonneg hc.1 (sq_nonneg _)) hN w
  · intro l hl hle
    exact pair_euler_kind_split (hsmall l hl hle)
  · intro l hl hle
    have hX : X ^ 2 ≤ X ^ 2 * Real.exp 10 :=
      le_mul_of_one_le_right (sq_nonneg _) (Real.one_le_exp (by norm_num only))
    have hcop :=
      uniform_k186_window_coprime hu hL hc hl.pos ((Nat.cast_le.mpr hle).trans (hN.trans hX))
    rw [hprod, Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_right] at hcop
    have hnz {v : ℕ} [NeZero v] (hv : Odd v) (h : l.Coprime v) :
      NumberTheory.complexJacobiNumeratorCharacter v hv (l : ZMod v) ≠ 0 := by
      rcases k186_jacobi_sign hv h with hs | hs
      · rw [hs]; exact one_ne_zero
      · rw [hs]; exact neg_ne_zero.mpr one_ne_zero
    have ha : a l ≠ 0 := hnz (hp.mul hq) (Nat.coprime_mul_iff_right.mpr hcop.1)
    have hb : b l ≠ 0 := hnz (hp.mul hr) (Nat.coprime_mul_iff_right.mpr ⟨hcop.1.1, hcop.2⟩)
    have hd : d l ≠ 0 := hnz (hq.mul hr) (Nat.coprime_mul_iff_right.mpr ⟨hcop.1.2, hcop.2⟩)
    exact pair_euler_kind_unramified ha hb hd

/-- In the K186 window the difference from zeta is bounded by a sum over
large inert primes with partial zeta weights, plus the integral tail. -/
theorem k186_euler_zeta_window {n p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]
    (hu : UniformKorseltTriple n) (hprod : n = p * q * r) (hL : 184 ≤ Real.log n) (hp : Odd p)
    (hq : Odd q) (hr : Odd r) {c : ℝ} (hc : c ∈ Set.Icc 0 1) {N : ℕ} (hN₀ : 0 < N) {s : ℂ}
    (hs : 1 < s.re) :
    let X := c * Real.log n ^ 2
    let a := NumberTheory.complexJacobiNumeratorCharacter (p * q) (hp.mul hq)
    let b := NumberTheory.complexJacobiNumeratorCharacter (p * r) (hp.mul hr)
    let d := NumberTheory.complexJacobiNumeratorCharacter (q * r) (hq.mul hr)
    let kind := fun l : ℕ ↦ pairEulerKind (a l) (b l) (d l)
    (N : ℝ) ≤ X ^ 2 →
      (∀ l : ℕ, l.Prime → (l : ℝ) ≤ X → a l = 1 ∧ b l = 1 ∧ d l = 1) →
      ‖riemannZeta s - LSeries (fun m ↦ (pairEulerCoeff (fun l ↦ (kind l).coeff) m : ℂ)) s‖ ≤
        (by
          classical
            exact
            (∑ l ∈ (Finset.Icc 1 N).filter (fun l : ℕ ↦ l.Prime ∧ X < (l : ℝ) ∧ kind l = .inert),
                ((l : ℝ) ^ s.re)⁻¹ * ∑ k ∈ Finset.Icc 1 (N / l), ((k : ℝ) ^ s.re)⁻¹) +
              (N : ℝ) ^ (1 - s.re) / (s.re - 1)) := by
  intro X a b d kind hN hsmall
  have h := pair_euler_zeta_prefix kind hs N
  rw [k186_euler_window_deficit hu hprod hL hp hq hr hc N _ hN hsmall] at h
  have hX : 0 ≤ X := mul_nonneg hc.1 (sq_nonneg _)
  rw [pair_euler_inert_rpow_sum kind hX hN s.re] at h
  exact h.trans (add_le_add_right (zeta_tail_rpow_le hN₀ hs) _)

/-- A cumulative envelope for inert primes in the K186 window bounds the
zeta difference by the Abel sum of that envelope and the integral tail. -/
theorem k186_euler_zeta_of_count {n p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]
    (hu : UniformKorseltTriple n) (hprod : n = p * q * r) (hL : 184 ≤ Real.log n) (hp : Odd p)
    (hq : Odd q) (hr : Odd r) {c : ℝ} (hc : c ∈ Set.Icc 0 1) {N : ℕ} (hN₀ : 0 < N) {s : ℂ}
    (hs : 1 < s.re) (C : ℕ → ℝ) :
    let X := c * Real.log n ^ 2
    let a := NumberTheory.complexJacobiNumeratorCharacter (p * q) (hp.mul hq)
    let b := NumberTheory.complexJacobiNumeratorCharacter (p * r) (hp.mul hr)
    let d := NumberTheory.complexJacobiNumeratorCharacter (q * r) (hq.mul hr)
    let kind := fun l : ℕ ↦ pairEulerKind (a l) (b l) (d l)
    let W := pairInertWeight N s.re
    (N : ℝ) ≤ X ^ 2 →
      (∀ l : ℕ, l.Prime → (l : ℝ) ≤ X → a l = 1 ∧ b l = 1 ∧ d l = 1) →
      (∀ j ≤ N, by
        classical
          exact
          ((Finset.Icc 1 j).filter (fun l : ℕ ↦ l.Prime ∧ X < (l : ℝ) ∧ kind l = .inert)).card ≤
            C j) →
      ‖riemannZeta s - LSeries (fun m ↦ (pairEulerCoeff (fun l ↦ (kind l).coeff) m : ℂ)) s‖ ≤
        (W (N - 1) * C N + ∑ i ∈ Finset.range (N - 1), (W i - W (i + 1)) * C (i + 1)) +
          (N : ℝ) ^ (1 - s.re) / (s.re - 1) := by
  intro X a b d kind W hN hsmall hC
  have h := k186_euler_zeta_window hu hprod hL hp hq hr hc hN₀ hs hN hsmall
  exact
    h.trans (add_le_add_left (pair_inert_sum_le_of_count kind X N (zero_le_one.trans hs.le) C hC) _)

/-- The ordinary signed prime prefix controls the cumulative inert count.
Each inert prime above the cutoff contributes at least four times its
cutoff logarithm to the difference from the principal prefix. -/
private theorem k186_inert_count_prefix {u v w : ℕ} (a : DirichletCharacter ℂ u)
    (b : DirichletCharacter ℂ v) (d : DirichletCharacter ℂ w) {X : ℝ} (hX : 1 < X) (j : ℕ) : by
    classical
      exact
      (((Finset.Icc 1 j).filter
              (fun l : ℕ ↦ l.Prime ∧ X < (l : ℝ) ∧ pairEulerKind (a l) (b l) (d l) = .inert)).card :
          ℝ) ≤
        (3 * (∑ m ∈ Finset.range (j + 1), ArithmeticFunction.vonMangoldt m) -
            k186MangoldtPrefix a b d X j) /
          (4 * Real.log X) := by
  classical
  let B := fun l : ℕ ↦ l.Prime ∧ X < (l : ℝ) ∧ ¬(a l = 1 ∧ b l = 1 ∧ d l = 1)
  let I :=
    (Finset.Icc 1 j).filter
      (fun l : ℕ ↦ l.Prime ∧ X < (l : ℝ) ∧ pairEulerKind (a l) (b l) (d l) = .inert)
  have hsub : I ⊆ (Finset.range (j + 1)).filter B := by
    intro l hl
    obtain ⟨hm, hp, hlt, hi⟩ := Finset.mem_filter.mp hl
    refine
      Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hm).2), hp, hlt, ?_⟩
    intro hs
    rw [pair_euler_kind_split hs] at hi
    cases hi
  have hlog : 0 < Real.log X := Real.log_pos hX
  apply (le_div_iff₀ (mul_pos (by norm_num only : (0 : ℝ) < 4) hlog)).mpr
  have hsum :
    (I.card : ℝ) * Real.log X ≤
      ∑ m ∈ (Finset.range (j + 1)).filter B, ArithmeticFunction.vonMangoldt m := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine
      (Finset.sum_le_sum ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun m _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg))
    intro l hl
    obtain ⟨_, hp, hlt, _⟩ := Finset.mem_filter.mp hl
    rw [ArithmeticFunction.vonMangoldt_apply_prime hp]
    exact Real.log_le_log (zero_lt_one.trans hX) hlt.le
  have he :
    3 * (∑ m ∈ Finset.range (j + 1), ArithmeticFunction.vonMangoldt m) -
        k186MangoldtPrefix a b d X j =
      4 * ∑ m ∈ (Finset.range (j + 1)).filter B, ArithmeticFunction.vonMangoldt m := by
    rw [k186MangoldtPrefix, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_filter,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    change 3 * _ - (if B m then -1 else 3) * _ = 4 * (if B m then _ else 0)
    split <;> ring
  change (I.card : ℝ) * (4 * Real.log X) ≤ _
  rw [he, mul_left_comm]
  exact mul_le_mul_of_nonneg_left hsum (by norm_num only)

/-- The sum of the three GRH budgets in the K186 window, expressed in terms of
the input logarithm L and the sample m. The conductor logarithms add to 2L. -/
noncomputable def k186PairWindowBound (L : ℝ) (m : ℕ) : ℝ :=
  let v := Real.log m
  (Real.sqrt m + 1) * (45 / 64 * v ^ 2 + 45 / 8 * v + 21 + (15 / 8 * v + 11) * L)

/-- A prime factor of the input lies above every positive argument in the K186 window. -/
private theorem k186_sample_lt_factor {n m p : ℕ} (hu : UniformKorseltTriple n)
    (hL : 184 ≤ Real.log n) {c : ℝ} (hc : c ∈ Set.Icc 0 1)
    (hm : (m : ℝ) ≤ (c * Real.log n ^ 2) ^ 2 * Real.exp 10) (hp : p.Prime) (hd : p ∣ n) :
    m < p := by
  by_contra! h
  have hcop := uniform_k186_window_coprime hu hL hc hp.pos ((Nat.cast_le.mpr h).trans hm)
  exact (hp.coprime_iff_not_dvd.mp hcop) hd

/-- Every pair conductor exceeds the sample in the K186 window. Removing the three
maxima from the conductor excesses makes the total budget independent of the factors. -/
theorem k186_pair_window_bound_eq {n m p q r : ℕ} [Fact p.Prime] [Fact q.Prime] [Fact r.Prime]
    (hu : UniformKorseltTriple n) (hprod : n = p * q * r) (hL : 184 ≤ Real.log n) {c : ℝ}
    (hc : c ∈ Set.Icc 0 1) (hm₀ : 0 < m) (hm : (m : ℝ) ≤ (c * Real.log n ^ 2) ^ 2 * Real.exp 10) :
    k186PairBound (p * q) (p * r) (q * r) m = k186PairWindowBound (Real.log n) m := by
  have hp : p.Prime := Fact.out
  have hq : q.Prime := Fact.out
  have hr : r.Prime := Fact.out
  have hpD : p ∣ n := hprod ▸ (dvd_mul_right p q).trans (dvd_mul_right (p * q) r)
  have hqD : q ∣ n := hprod ▸ (dvd_mul_left q p).trans (dvd_mul_right (p * q) r)
  have hmp := (k186_sample_lt_factor hu hL hc hm hp hpD).le
  have hmq := (k186_sample_lt_factor hu hL hc hm hq hqD).le
  have hml : 0 < (m : ℝ) := Nat.cast_pos.mpr hm₀
  have hpq := Real.log_le_log hml (Nat.cast_le.mpr (hmp.trans (Nat.le_mul_of_pos_right p hq.pos)))
  have hpr := Real.log_le_log hml (Nat.cast_le.mpr (hmp.trans (Nat.le_mul_of_pos_right p hr.pos)))
  have hqr := Real.log_le_log hml (Nat.cast_le.mpr (hmq.trans (Nat.le_mul_of_pos_right q hr.pos)))
  have hp₀ : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hq₀ : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  have hr₀ : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne_zero
  simp only [k186PairBound, k186PairWindowBound,
    AnalyticNumberTheory.DirichletLFunction.characterMangoldt_budget_of_log_le hpq,
    AnalyticNumberTheory.DirichletLFunction.characterMangoldt_budget_of_log_le hpr,
    AnalyticNumberTheory.DirichletLFunction.characterMangoldt_budget_of_log_le hqr]
  rw [hprod]
  simp only [Nat.cast_mul, Real.log_mul (mul_ne_zero hp₀ hq₀) hr₀, Real.log_mul hp₀ hq₀,
    Real.log_mul hp₀ hr₀, Real.log_mul hq₀ hr₀]
  ring

/-- Bound the inert count by the deficit between the principal Mangoldt mass
and the lower pair-character envelope. The latter retains the exact initial
prefix and the prime-mass bound for the subsequent increment. -/
noncomputable def k186InertCountBound (L X : ℝ) (j : ℕ) : ℝ :=
  if X < (j : ℝ) then
    (3 * Chebyshev.psi j - k186LowerEnvelope X (fun m ↦ -k186PairWindowBound L m) j) /
      (4 * Real.log X)
  else 0

/-- The inert count envelope is also bounded by the total logarithmic
prime mass between the cutoff and the current checkpoint. -/
theorem k186_inert_bound_le_theta (L : ℝ) {X : ℝ} (hX : 1 < X) {j : ℕ} (hj : X < (j : ℝ)) :
    k186InertCountBound L X j ≤ (Chebyshev.theta j - Chebyshev.theta X) / Real.log X := by
  unfold k186InertCountBound
  rw [ite_eq_left hj]
  have hbase :
    3 * Chebyshev.psi j - 4 * (Chebyshev.theta j - Chebyshev.theta X) ≤
      k186LowerEnvelope X (fun m ↦ -k186PairWindowBound L m) j := by
    rw [k186LowerEnvelope, ite_eq_right (not_le.mpr hj)]
    exact le_max_right _ _
  calc
    _ ≤ 4 * (Chebyshev.theta j - Chebyshev.theta X) / (4 * Real.log X) :=
      div_le_div_of_nonneg_right (by linarith only [hbase])
        (mul_nonneg (by norm_num only) (Real.log_pos hX).le)
    _ = _ := by ring

/-- GRH bounds the cumulative inert count in the K186 window by the
principal Mangoldt prefix and the explicit budget for the three pair characters. -/
theorem k186_inert_count_grh {n p q r j : ℕ} [NeZero p] [NeZero q] [NeZero r] [Fact p.Prime]
    [Fact q.Prime] [Fact r.Prime] [Fact (2 < p)] [Fact (2 < q)] [Fact (2 < r)] [NeZero n]
    (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hn : 1 < n) (ho : Odd n)
    (hu : UniformKorseltTriple n) (hprod : n = p * q * r) (hL : 184 ≤ Real.log n) (hp : Odd p)
    (hq : Odd q) (hr : Odd r) {c : ℝ} (hc : c ∈ Set.Icc 0 1) :
    let X := c * Real.log n ^ 2
    let a := NumberTheory.complexJacobiNumeratorCharacter (p * q) (hp.mul hq)
    let b := NumberTheory.complexJacobiNumeratorCharacter (p * r) (hp.mul hr)
    let d := NumberTheory.complexJacobiNumeratorCharacter (q * r) (hq.mul hr)
    Real.exp 10 ≤ X →
      (2 : ℝ) ^ 24 ≤ X →
      (j : ℝ) ≤ X ^ 2 →
      (∀ l : ℕ, l.Prime → (l : ℝ) ≤ X → PrimeTest.StrongMillerRabinPass n (l : ZMod n)) →
      (by
        classical
          exact
          (((Finset.Icc 1 j).filter
                  (fun l : ℕ ↦
                    l.Prime ∧ X < (l : ℝ) ∧ pairEulerKind (a l) (b l) (d l) = .inert)).card :
              ℝ) ≤
            k186InertCountBound (Real.log n) X j) := by
  classical
  intro X a b d hXe hX₂ hj hpass
  have hX : 1 < X := (Real.one_lt_exp_iff.mpr (by norm_num only)).trans_le hXe
  unfold k186InertCountBound
  by_cases hXj : X < (j : ℝ)
  · rw [ite_eq_left hXj]
    obtain ⟨hu₂, hv₂, hw₂, ha, hb, hd, hsmall⟩ :=
      pair_data_of_uniform_pass hn ho hu hprod hp hq hr X hpass
    have hjw : (j : ℝ) ≤ X ^ 2 * Real.exp 10 :=
      hj.trans (le_mul_of_one_le_right (sq_nonneg X) (Real.one_le_exp (by norm_num only)))
    have he := k186_prefix_eq_pair_mangoldt hu hprod hp hq hr hL hc.1 hc.2 hXe hjw hsmall
    have h := k186_inert_count_prefix a b d hX j
    rw [← k186_psi_eq_range j] at h
    have hbnd :=
      k186_pair_abs_le_GRH hg ⟨hu₂, ha.1, ha.2.1⟩ ⟨hv₂, hb.1, hb.2.1⟩ ⟨hw₂, hd.1, hd.2.1⟩
        (hX₂.trans hXj.le)
    rw [k186_pair_window_bound_eq hu hprod hL hc
        (Nat.cast_pos.mp (zero_lt_one.trans (hX.trans hXj))) hjw] at hbnd
    have hlower :=
      (k186_clamp_pair_at a b d (zero_lt_one.trans hX).le
            (fun m ↦ -k186PairWindowBound (Real.log n) m) (k186PairWindowBound (Real.log n)) j (P :=
            True) (Q := True) he
            (fun _ ↦ ⟨fun _ ↦ (abs_le.mp hbnd).1, fun _ ↦ (abs_le.mp hbnd).2⟩)).1
        trivial
    apply h.trans
    exact
      div_le_div_of_nonneg_right (sub_le_sub_left hlower _)
        (mul_nonneg (by norm_num only) (Real.log_pos hX).le)
  · rw [ite_eq_right hXj]
    have he :
      (Finset.Icc 1 j).filter
          (fun l : ℕ ↦ l.Prime ∧ X < (l : ℝ) ∧ pairEulerKind (a l) (b l) (d l) = .inert) =
        ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro l hl
      obtain ⟨hm, _, hlt, _⟩ := Finset.mem_filter.mp hl
      exact hXj (hlt.trans_le (Nat.cast_le.mpr (Finset.mem_Icc.mp hm).2))
    rw [he, Finset.card_empty, Nat.cast_zero]

/-- Under GRH and passage of all prime bases through the K186 cutoff,
the explicit inert count envelope gives a zeta error through finite Abel
summation and an integral tail. -/
theorem k186_euler_zeta_grh {n p q r N : ℕ} [NeZero n] [NeZero p] [NeZero q] [NeZero r]
    [Fact p.Prime] [Fact q.Prime] [Fact r.Prime] [Fact (2 < p)] [Fact (2 < q)] [Fact (2 < r)]
    (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hn : 1 < n) (ho : Odd n)
    (hu : UniformKorseltTriple n) (hprod : n = p * q * r) (hL : 184 ≤ Real.log n) (hp : Odd p)
    (hq : Odd q) (hr : Odd r) {c : ℝ} (hc : c ∈ Set.Icc 0 1) (hN₀ : 0 < N) {s : ℂ} (hs : 1 < s.re) :
    let X := c * Real.log n ^ 2
    let a := NumberTheory.complexJacobiNumeratorCharacter (p * q) (hp.mul hq)
    let b := NumberTheory.complexJacobiNumeratorCharacter (p * r) (hp.mul hr)
    let d := NumberTheory.complexJacobiNumeratorCharacter (q * r) (hq.mul hr)
    let W := pairInertWeight N s.re
    let C := k186InertCountBound (Real.log n) X
    let kind := fun l : ℕ ↦ pairEulerKind (a l) (b l) (d l)
    Real.exp 10 ≤ X →
      (2 : ℝ) ^ 24 ≤ X →
      (N : ℝ) ≤ X ^ 2 →
      (∀ l : ℕ, l.Prime → (l : ℝ) ≤ X → PrimeTest.StrongMillerRabinPass n (l : ZMod n)) →
      ‖riemannZeta s - LSeries (fun m ↦ (pairEulerCoeff (fun l ↦ (kind l).coeff) m : ℂ)) s‖ ≤
        (W (N - 1) * C N + ∑ i ∈ Finset.range (N - 1), (W i - W (i + 1)) * C (i + 1)) +
          (N : ℝ) ^ (1 - s.re) / (s.re - 1) := by
  intro X a b d W C kind hXe hX₂ hN hpass
  obtain ⟨_, _, _, _, _, _, hsmall⟩ := pair_data_of_uniform_pass hn ho hu hprod hp hq hr X hpass
  apply k186_euler_zeta_of_count hu hprod hL hp hq hr hc hN₀ hs C hN hsmall
  intro j hj
  exact
    k186_inert_count_grh hg hn ho hu hprod hL hp hq hr hc hXe hX₂ ((Nat.cast_le.mpr hj).trans hN)
      hpass

/-- Intersect the lower bounds propagated from selected checkpoints in the sampling window
and from the current prefix itself. Use the negative explicit GRH budget at each checkpoint. -/
noncomputable def k186GRHLower (L X : ℝ) (N : ℕ) (K : Finset ℕ) (m : ℕ) : ℝ :=
  (insert m (K.filter (· ≤ N))).sup' (Finset.insert_nonempty _ _)
    (fun j ↦ k186CheckpointLower X (fun i ↦ -k186PairWindowBound L i) j m)

/-- Intersect the upper bounds propagated from selected checkpoints in the sampling window
and from the current prefix itself. Use the positive explicit GRH budget at each checkpoint. -/
noncomputable def k186GRHUpper (L X : ℝ) (N : ℕ) (K : Finset ℕ) (m : ℕ) : ℝ :=
  (insert m (K.filter (· ≤ N))).inf' (Finset.insert_nonempty _ _)
    (fun j ↦ k186CheckpointUpper X (k186PairWindowBound L) j m)

/-- A constant lower prefix bound on a block, obtained from the left checkpoint
by charging four times the prime mass up to the right endpoint. -/
noncomputable def k186CellLower (L X : ℝ) (a b : ℕ) : ℝ :=
  k186LowerEnvelope X (fun j ↦ -k186PairWindowBound L j) a -
    4 * (Chebyshev.theta b - Chebyshev.theta a)

/-- A constant upper prefix bound on a block, obtained from the left checkpoint
by charging three times the Mangoldt mass up to the right endpoint. -/
noncomputable def k186CellUpper (L X : ℝ) (a b : ℕ) : ℝ :=
  k186UpperEnvelope X (k186PairWindowBound L) a + 3 * (Chebyshev.psi b - Chebyshev.psi a)

/-- A single selected left checkpoint yields both constants for its entire block.
The clamping at X preserves these comparisons on either side of the trial cutoff. -/
private theorem k186_cell_envelopes (L X : ℝ) {N a b m : ℕ} {K : Finset ℕ} (hK : a ∈ K)
    (hab : a ≤ m) (hmb : m ≤ b) (hbN : b ≤ N) :
    k186CellLower L X a b ≤ k186LowerEnvelope X (k186GRHLower L X N K) m ∧
      k186UpperEnvelope X (k186GRHUpper L X N K) m ≤ k186CellUpper L X a b := by
  have hψ₁ := Chebyshev.psi_mono (Nat.cast_le.mpr hab)
  have hψ₂ := Chebyshev.psi_mono (Nat.cast_le.mpr hmb)
  have hθ₁ := Chebyshev.theta_mono (Nat.cast_le.mpr hab)
  have hθ₂ := Chebyshev.theta_mono (Nat.cast_le.mpr hmb)
  by_cases hx : (m : ℝ) ≤ X
  · have haX := (Nat.cast_le.mpr hab).trans hx
    simp only [k186CellLower, k186CellUpper, k186LowerEnvelope, k186UpperEnvelope, ite_eq_left haX,
      ite_eq_left hx]
    exact ⟨by linarith only [hψ₁, hθ₁, hθ₂], by linarith only [hψ₂]⟩
  · have hj : a ∈ insert m (K.filter (· ≤ N)) :=
      Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hK, hab.trans (hmb.trans hbN)⟩)
    have h₁ :
      k186CheckpointLower X (fun j ↦ -k186PairWindowBound L j) a m ≤ k186GRHLower L X N K m :=
      Finset.le_sup' (fun j ↦ k186CheckpointLower X (fun i ↦ -k186PairWindowBound L i) j m) hj
    have h₂ : k186GRHUpper L X N K m ≤ k186CheckpointUpper X (k186PairWindowBound L) a m :=
      Finset.inf'_le _ hj
    dsimp only [k186CheckpointLower, k186CheckpointUpper] at h₁ h₂
    rw [ite_eq_left hab] at h₁ h₂
    simp only [k186LowerEnvelope, k186UpperEnvelope, ite_eq_right hx]
    exact
      ⟨(show k186CellLower L X a b ≤ k186GRHLower L X N K m by
              dsimp only [k186CellLower]; linarith only [h₁, hψ₁, hθ₂]).trans
          (le_max_left _ _),
        (min_le_left _ _).trans
          (show k186GRHUpper L X N K m ≤ k186CellUpper L X a b by
            dsimp only [k186CellUpper]; linarith only [h₂, hψ₂])⟩

/-- On cells with a sign certificate for the slope polynomial, the GRH Abel lower bound
uses endpoint weights and principal mass increments. Each left endpoint is a checkpoint. -/
theorem k186_grh_abel_of_cells {ι : Type*} (L X : ℝ) (hX : 0 < X) (N : ℕ) (J : Finset ι)
    (a b : ι → ℕ) (up : ι → Bool)
    (hdis : (↑J : Set ι).PairwiseDisjoint (fun j ↦ Finset.Ico (a j) (b j)))
    (hcover : J.biUnion (fun j ↦ Finset.Ico (a j) (b j)) = Finset.Ioc 0 (N - 1))
    (hends : ∀ j ∈ J, a j ≤ b j ∧ b j ≤ N)
    (hsign :
      ∀ j ∈ J,
        ∀ z ∈ Set.Icc (k186SampleLog X (b j)) (k186SampleLog X (a j)),
          if up j then k186SampleSlope.eval z ≤ 0 else 0 ≤ k186SampleSlope.eval z) :
    let K := J.image a
    let A := k186LowerEnvelope X (k186GRHLower L X N K)
    let B := k186UpperEnvelope X (k186GRHUpper L X N K)
    let C := fun j ↦ if up j then k186CellUpper L X (a j) (b j) else k186CellLower L X (a j) (b j)
    k186SampleWeight X N * (if 0 ≤ k186SampleWeight X N then A N else B N) -
        ∑ j ∈ J, (k186SampleWeight X (b j) - k186SampleWeight X (a j)) * C j ≤
      k186AbelLower X N A B := by
  intro K A B C
  apply k186_abel_lower_of_cells X N A B J a b C hdis hcover
  intro j hj
  have hbound (m : ℕ) (hm : m ∈ Finset.Ico (a j) (b j)) :=
    k186_cell_envelopes L X (Finset.mem_image.mpr ⟨j, hj, rfl⟩ : a j ∈ K) (Finset.mem_Ico.mp hm).1
      (Finset.mem_Ico.mp hm).2.le (hends j hj).2
  have hpos (m : ℕ) (hm : m ∈ Finset.Ico (a j) (b j)) : 0 < m :=
    (Finset.mem_Ioc.mp (hcover ▸ Finset.mem_biUnion.mpr ⟨j, hj, hm⟩)).1
  have hdir (m : ℕ) (hm : m ∈ Finset.Ico (a j) (b j)) :
    if up j then k186SampleWeight X m ≤ k186SampleWeight X (m + 1)
    else k186SampleWeight X (m + 1) ≤ k186SampleWeight X m := by
    obtain ⟨ham, hmb⟩ := Finset.mem_Ico.mp hm
    have ha := hpos (a j) (Finset.mem_Ico.mpr ⟨le_rfl, ham.trans_lt hmb⟩)
    have hsub :
      Set.Icc (k186SampleLog X (m + 1)) (k186SampleLog X m) ⊆
        Set.Icc (k186SampleLog X (b j)) (k186SampleLog X (a j)) :=
      Set.Icc_subset_Icc (k186_sample_log_antitone hX (Nat.succ_pos m) hmb)
        (k186_sample_log_antitone hX ha ham)
    have h := k186_sample_order_of_slope hX (hpos m hm)
    by_cases hUp : up j = true
    · rw [ite_eq_left hUp]
      exact h.1 fun z hz ↦ by simpa only [ite_eq_left hUp] using hsign j hj z (hsub hz)
    · rw [ite_eq_right hUp]
      exact h.2 fun z hz ↦ by simpa only [ite_eq_right hUp] using hsign j hj z (hsub hz)
  refine ⟨(hends j hj).1, ?_⟩
  by_cases h : up j = true
  · exact
      Or.inl fun m hm ↦
        ⟨by simpa only [h, ite_true] using hdir m hm, by
          simpa only [C, h, ite_true] using (hbound m hm).2⟩
  · exact
      Or.inr fun m hm ↦
        ⟨by simpa only [ite_eq_right h] using hdir m hm, by
          simpa only [C, ite_eq_right h] using (hbound m hm).1⟩

/-- Bound the damped slope on a cell using the absolute coefficients after translation
to its left endpoint. This cap requires no isolation of polynomial roots. -/
noncomputable def k186SampleDerivCap (l u : ℝ) : ℝ :=
  let Q := k186SampleSlope.comp (Polynomial.X + Polynomial.C l)
  Real.exp (-(9 / 4 : ℝ) * l) * ∑ i ∈ Finset.range (Q.natDegree + 1), |Q.coeff i| * (u - l) ^ i

/-- The translated coefficient cap bounds the absolute derivative on the entire cell. -/
theorem k186_sample_deriv_cap {l u z : ℝ} (hz : z ∈ Set.Icc l u) :
    Real.exp (-(9 / 4 : ℝ) * z) * |k186SampleSlope.eval z| ≤ k186SampleDerivCap l u := by
  let Q := k186SampleSlope.comp (Polynomial.X + Polynomial.C l)
  have hQ : Q.eval (z - l) = k186SampleSlope.eval z := by
    simp only [Q, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
      sub_add_cancel]
  have he : Real.exp (-(9 / 4 : ℝ) * z) ≤ Real.exp (-(9 / 4 : ℝ) * l) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hz.1 (by norm_num only))
  have hp : |Q.eval (z - l)| ≤ ∑ i ∈ Finset.range (Q.natDegree + 1), |Q.coeff i| * (u - l) ^ i := by
    rw [Polynomial.eval_eq_sum_range]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i _ ↦ ?_))
    have hz₀ : 0 ≤ z - l := sub_nonneg.mpr hz.1
    rw [abs_mul, abs_of_nonneg (pow_nonneg hz₀ _)]
    exact
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz₀ (sub_le_sub_right hz.2 _) _) (abs_nonneg _)
  exact mul_le_mul he (hQ ▸ hp) (abs_nonneg _) (Real.exp_nonneg _)

/-- An explicit Abel lower bound using derivative magnitude caps on arbitrary cells.
The translated coefficient cap applies even when a cell contains a root of the slope. -/
theorem k186_grh_abel_of_variation {ι : Type*} (L X : ℝ) (hX : 0 < X) (N : ℕ) (J : Finset ι)
    (a b : ι → ℕ) (hdis : (↑J : Set ι).PairwiseDisjoint (fun j ↦ Finset.Ico (a j) (b j)))
    (hcover : J.biUnion (fun j ↦ Finset.Ico (a j) (b j)) = Finset.Ioc 0 (N - 1))
    (hends : ∀ j ∈ J, 0 < a j ∧ a j ≤ b j ∧ b j ≤ N) :
    let K := J.image a
    let A := k186LowerEnvelope X (k186GRHLower L X N K)
    let B := k186UpperEnvelope X (k186GRHUpper L X N K)
    let C (j : ι) :=
      let l := k186CellLower L X (a j) (b j)
      let u := k186CellUpper L X (a j) (b j)
      let za := k186SampleLog X (a j)
      let zb := k186SampleLog X (b j)
      let V := Real.exp (-5) / X * k186SampleDerivCap zb za * (za - zb)
      (k186SampleWeight X (b j) - k186SampleWeight X (a j)) * ((l + u) / 2) + V * (|u - l| / 2)
    k186SampleWeight X N * (if 0 ≤ k186SampleWeight X N then A N else B N) - ∑ j ∈ J, C j ≤
      k186AbelLower X N A B := by
  intro K A B C
  dsimp only [k186AbelLower]
  rw [← hcover, Finset.sum_biUnion hdis]
  apply sub_le_sub_left (Finset.sum_le_sum ?_)
  intro j hj
  obtain ⟨ha, hab, hb⟩ := hends j hj
  exact
    k186_abel_cell_variation X hab A B _ _ _
      (k186_cell_variation hX ha hab (fun _ hz ↦ k186_sample_deriv_cap hz))
      (fun m hm ↦
        k186_cell_envelopes L X (Finset.mem_image.mpr ⟨j, hj, rfl⟩ : a j ∈ K)
          (Finset.mem_Ico.mp hm).1 (Finset.mem_Ico.mp hm).2.le hb)

/-- The intersection of the explicit checkpoint bounds controls both sides needed by Abel
summation. The initial principal prefix supplies every checkpoint at or below X. -/
private theorem k186_grh_checkpoint_bounds {u v w N : ℕ} {a : DirichletCharacter ℂ u}
    {b : DirichletCharacter ℂ v} {d : DirichletCharacter ℂ w} {L X : ℝ} (hX : 0 ≤ X) (K : Finset ℕ)
    (hgrh : ∀ j ≤ N, X < (j : ℝ) → |k186PairMangoldt a b d j| ≤ k186PairWindowBound L j)
    (heq : ∀ m ≤ N, k186MangoldtPrefix a b d X m = k186PairMangoldt a b d m) {m : ℕ} (hm : m ≤ N)
    (ht : X < (m : ℝ)) :
    (0 < k186AbelCoeff X N m → k186GRHLower L X N K m ≤ k186PairMangoldt a b d m) ∧
      (k186AbelCoeff X N m < 0 → k186PairMangoldt a b d m ≤ k186GRHUpper L X N K m) := by
  have hj (j : ℕ) (hjk : j ∈ insert m (K.filter (· ≤ N))) : j ≤ N :=
    (Finset.mem_insert.mp hjk).elim (fun hjm ↦ hjm ▸ hm) (fun h ↦ (Finset.mem_filter.mp h).2)
  have hbnd (j : ℕ) (hjk : j ∈ insert m (K.filter (· ≤ N))) :=
    k186_pair_bounds_from_checkpoints a b d hX (fun _ ↦ j) (fun i ↦ -k186PairWindowBound L i)
      (k186PairWindowBound L) heq
      (fun _ _ _ _ ↦
        ⟨hj j hjk, fun h ↦
          let hjbound := abs_le.mp (hgrh j (hj j hjk) h)
          ⟨fun _ ↦ hjbound.1, fun _ ↦ hjbound.2⟩⟩)
      m hm ht
  exact
    ⟨fun h ↦ Finset.sup'_le _ _ (fun j hjk ↦ (hbnd j hjk).1 h), fun h ↦
      Finset.le_inf' _ _ (fun j hjk ↦ (hbnd j hjk).2 h)⟩

/-- Under GRH, a single explicit scalar Abel inequality suffices for the far K186 witness.
The inequality only uses the input logarithm, and the factors are supplied internally. -/
theorem k186_witness_of_grh_abel :
    ∃ C : ℝ,
      0 ≤ C ∧
        ∀ (_hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) {n : ℕ} (_hn : 1 < n)
          (_ho : Odd n) (_hu : UniformKorseltTriple n) {c η S C₃ : ℝ}
          (_hlarge : 2 * 10 ^ 12 ≤ Real.log n) (_hC : 0 ≤ 11 / 50 + C₃)
          (_htarget :
            (c = 0.269999 ∧ η = 1 / 23000 ∧ S = 10000) ∨ (c = 0.2499 ∧ η = 1 / 70 ∧ S = 50))
          (_hstart : (S * (11 / 50 + C₃)) ^ 2 ≤ Real.log n),
          let L := Real.log n
          let X := c * L ^ 2
          let N := ⌊X ^ 2 * Real.exp 10⌋₊
          ∀ (K : Finset ℕ),
            60 ≤ Real.log X →
              let A := k186LowerEnvelope X (k186GRHLower L X N K)
              let B := k186UpperEnvelope X (k186GRHUpper L X N K)
              ((104 / 25) * η - 11 / 50) * L - (104 / 25) * C₃ * Real.log L ^ 2 + 3 * C ≤
                  k186AbelLower X N A B →
                HasRejectingPrime n X := by
  obtain ⟨C, hC, hw⟩ := k186_witness_of_pair_envelopes
  refine ⟨C, hC, ?_⟩
  intro hg n hn ho hu c η S C₃ hlarge hC₃ htarget hstart L X N K hx A B hab
  apply uniform_gaussian_witness_from_factors hn ho hu
  intro p q r _ _ _ _ _ _ _ _ _ _ hprod hp hq hr
  apply hw hg hn ho hu hprod hp hq hr hlarge hC₃ htarget hstart hx
  intro hpass
  have hc : 0 < c := by rcases htarget with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ <;> norm_num only
  have hc₁ : c ≤ 1 := by rcases htarget with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ <;> norm_num only
  have hX : 0 < X := mul_pos hc (pow_pos (by linarith only [hlarge] : 0 < L) 2)
  have hle (t : ℝ) (ht : t ≤ 60) : Real.exp t ≤ X :=
    (Real.exp_le_exp.mpr (ht.trans hx)).trans_eq (Real.exp_log hX)
  have h₂ : (2 : ℝ) ≤ Real.exp 1 := by
    simpa only [add_comm, one_add_one_eq_two] using Real.add_one_le_exp (1 : ℝ)
  have hpow : (2 : ℝ) ^ 24 ≤ Real.exp (24 : ℝ) := by
    calc
      _ ≤ Real.exp 1 ^ 24 := pow_le_pow_left₀ (by norm_num only) h₂ 24
      _ = _ := by
        rw [← Real.exp_natCast_mul]; norm_num only [Nat.cast_ofNat, mul_one]
  obtain ⟨hu₂, hv₂, hw₂, ha, hb, hd, hsmall⟩ :=
    pair_data_of_uniform_pass hn ho hu hprod hp hq hr X hpass
  have heq (m : ℕ) (hm : m ≤ N) :=
    k186_prefix_eq_pair_mangoldt hu hprod hp hq hr (by linarith only [hlarge]) hc.le hc₁
      (hle 10 (by norm_num only)) ((Nat.cast_le.mpr hm).trans (Nat.floor_le (by positivity))) hsmall
  have hbound (j : ℕ) (hj : j ≤ N) (hXj : X < (j : ℝ)) :
    |k186PairMangoldt (NumberTheory.complexJacobiNumeratorCharacter (p * q) (hp.mul hq))
          (NumberTheory.complexJacobiNumeratorCharacter (p * r) (hp.mul hr))
          (NumberTheory.complexJacobiNumeratorCharacter (q * r) (hq.mul hr)) j| ≤
      k186PairWindowBound L j := by
    have hj₀ : 0 < j := Nat.cast_pos.mp (hX.trans hXj)
    rw [←
      k186_pair_window_bound_eq hu hprod (by linarith only [hlarge]) ⟨hc.le, hc₁⟩ hj₀
        ((Nat.cast_le.mpr hj).trans (Nat.floor_le (by positivity)))]
    exact
      k186_pair_abs_le_GRH hg ⟨hu₂, ha.1, ha.2.1⟩ ⟨hv₂, hb.1, hb.2.1⟩ ⟨hw₂, hd.1, hd.2.1⟩
        ((hpow.trans (hle 24 (by norm_num only))).trans hXj.le)
  exact ⟨_, _, fun _ hm ht ↦ k186_grh_checkpoint_bounds hX.le K hbound heq hm ht, hab⟩

end PseudoPrime.PrimeTestBounds.MillerRabin
