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
    (hlarge : 2 * 10 ^ 12 ≤ Real.log n) (hc : 0.2499 ≤ c ∧ c ≤ 1)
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
  have hc : 0.2499 ≤ c ∧ c ≤ 1 := by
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
  have hc' : 0.2499 ≤ c ∧ c ≤ 1 := by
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

end PseudoPrime.PrimeTestBounds.MillerRabin
