/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.DirichletLFunction.UnconditionalLogErrorBound
import PseudoPrime.AnalyticNumberTheory.DirichletLFunction.ShiftedPoissonEulerBounds
import PseudoPrime.AnalyticNumberTheory.DirichletLFunction.LogOriginValues
import PseudoPrime.AnalyticNumberTheory.DirichletLFunction.LogarithmicPhaseZeroMass

/-! # Origin-regularized unconditional logarithmic explicit formulas -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.DirichletLFunction

/-- For a character, real scale, and complex zero parameter, subtract the genus
correction at two from the half-scale zero term. Its linear numerator at zero
cancels, while the correction series remains summable. This retains the exact
arithmetic formula and removes the origin derivative from the later remainder. -/
noncomputable def regularizedLogHalfZeroTerm {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (x : ℝ)
    (ρ : ℂ) : ℂ :=
  completedLogHalfZeroTerm χ x ρ -
    (Real.log 2 : ℂ) *
      ((MeromorphicOn.divisor χ.completedLFunction Set.univ ρ : ℂ) * (1 / ((2 : ℂ) - ρ) + 1 / ρ))

/-- For primitive nonprincipal characters with nonprincipal inverse, modulus at
least two, and scale at least two, the regularized half-scale terms are summable.
Subtract the summable genus expansion at two from the original zero series. -/
theorem summable_regularizedHalfTerm {q : ℕ} [NeZero q] (hq : 2 ≤ q) {χ : DirichletCharacter ℂ q}
    (hp : χ.IsPrimitive) (hne : χ ≠ 1) (hinv : χ⁻¹ ≠ 1) {x : ℝ} (hx : 2 ≤ x) :
    Summable (regularizedLogHalfZeroTerm χ x) := by
  exact
    (summable_completedLogHalfTerm hq hp hne hinv hx).sub
      ((summable_completed_genus_terms_right hq hp hne hinv (s := 2)
            (by norm_num only [Complex.re_ofNat])).mul_left
        (Real.log 2 : ℂ))

/-- Under the primitive nonprincipal hypotheses and scale at least two, the
regularized zero sum equals the original half-scale sum minus the genus correction.
The unconditional centered Hadamard identity identifies its sum with the difference
of completed logarithmic derivatives at two and zero. -/
theorem regularizedHalfTerm_tsum_eq {q : ℕ} [NeZero q] (hq : 2 ≤ q) {χ : DirichletCharacter ℂ q}
    (hp : χ.IsPrimitive) (hne : χ ≠ 1) (hinv : χ⁻¹ ≠ 1) {x : ℝ} (hx : 2 ≤ x) :
    (∑' ρ : ℂ, regularizedLogHalfZeroTerm χ x ρ) =
      (∑' ρ : ℂ, completedLogHalfZeroTerm χ x ρ) -
        (Real.log 2 : ℂ) * (logDeriv χ.completedLFunction 2 - logDeriv χ.completedLFunction 0) := by
  unfold regularizedLogHalfZeroTerm
  rw [(summable_completedLogHalfTerm hq hp hne hinv hx).tsum_sub
      ((summable_completed_genus_terms_right hq hp hne hinv (s := 2)
            (by norm_num only [Complex.re_ofNat])).mul_left
        (Real.log 2 : ℂ)),
    tsum_mul_left, ←
    completedLogDeriv_genus_eq_right hq hp hne hinv (s := 2) (by norm_num only [Complex.re_ofNat])]

/-- The fixed genus correction is bounded by `2 * log 2` times the total
inverse-square zero mass. On the critical strip, `‖2 - ρ‖ ≥ ‖ρ‖`, so the
combined genus kernel is bounded directly by the same mass as the zero sum. -/
theorem halfGenusCorrection_le_mass {q : ℕ} [NeZero q] (hq : 2 ≤ q) {χ : DirichletCharacter ℂ q}
    (hp : χ.IsPrimitive) (hne : χ ≠ 1) (hinv : χ⁻¹ ≠ 1) {M : ℝ}
    (hM :
      (∑' ρ : ℂ, (MeromorphicOn.divisor χ.completedLFunction Set.univ ρ : ℝ) / Complex.normSq ρ) ≤
        M) :
    ‖(Real.log 2 : ℂ) * (logDeriv χ.completedLFunction 2 - logDeriv χ.completedLFunction 0)‖ ≤
      2 * Real.log 2 * M := by
  let d (ρ : ℂ) := MeromorphicOn.divisor χ.completedLFunction Set.univ ρ
  let f (ρ : ℂ) := (d ρ : ℂ) * (1 / ((2 : ℂ) - ρ) + 1 / ρ)
  let w (ρ : ℂ) := (d ρ : ℝ) / Complex.normSq ρ
  have hpoint (ρ : ℂ) : ‖f ρ‖ ≤ 2 * w ρ := by
    by_cases hd : d ρ = 0
    · simp only [f, w, hd, Int.cast_zero, zero_mul, zero_div, norm_zero, mul_zero, le_refl]
    have hz := completed_zero_of_divisor_ne_zero hne hd
    have hr := completedLFunction_zero_re_lt_one hne hz
    have hρ : ρ ≠ 0 := by
      intro he
      exact completed_zero_ne_zero_of_primitive hp hne (he ▸ hz)
    have h₂ : (2 : ℂ) - ρ ≠ 0 := by
      intro h
      have he := congrArg Complex.re (sub_eq_zero.mp h)
      rw [Complex.re_ofNat] at he
      linarith only [hr, he]
    have hnorm : ‖ρ‖ ≤ ‖(2 : ℂ) - ρ‖ := by
      have hsq : Complex.normSq ρ ≤ Complex.normSq ((2 : ℂ) - ρ) := by
        simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.re_ofNat,
          Complex.im_ofNat, zero_sub, neg_mul_neg]
        nlinarith only [hr]
      rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at hsq
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    have hk : 1 / ((2 : ℂ) - ρ) + 1 / ρ = 2 / (((2 : ℂ) - ρ) * ρ) := by
      field_simp [hρ, h₂]
      ring
    have hAn : AnalyticOnNhd ℂ χ.completedLFunction Set.univ := fun z _ =>
      (χ.differentiable_completedLFunction hne).analyticAt z
    have hd₀ : (0 : ℝ) ≤ d ρ := by
      dsimp only [d]
      exact_mod_cast MeromorphicOn.AnalyticOnNhd.divisor_nonneg hAn ρ
    dsimp only [f, w]
    rw [hk, norm_mul, Complex.norm_intCast, abs_of_nonneg hd₀, norm_div, norm_mul,
      Complex.norm_ofNat, Complex.normSq_eq_norm_sq, ← mul_div_assoc, ← mul_div_assoc,
      mul_comm (d ρ : ℝ)]
    exact
      div_le_div_of_nonneg_left (mul_nonneg (by norm_num only) hd₀)
        (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hρ))
        (by
          rw [pow_two]; exact mul_le_mul_of_nonneg_right hnorm (norm_nonneg _))
  have hf : Summable f :=
    summable_completed_genus_terms_right hq hp hne hinv (s := 2)
      (by norm_num only [Complex.re_ofNat])
  have hw : Summable w := summable_invNormSq_unconditional hq hp hne hinv
  have hb := (norm_tsum_le_tsum_norm hf.norm).trans (hf.norm.tsum_le_tsum hpoint (hw.mul_left 2))
  rw [tsum_mul_left] at hb
  have hl := Real.log_nonneg (by norm_num only : (1 : ℝ) ≤ 2)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hl,
    completedLogDeriv_genus_eq_right hq hp hne hinv (s := 2) (by norm_num only [Complex.re_ofNat])]
  exact
    (mul_le_mul_of_nonneg_left (hb.trans (mul_le_mul_of_nonneg_left hM (by norm_num only)))
          hl).trans_eq
      (by ring)

/-- For a primitive nonprincipal character, its nonprincipal inverse, and `x > 2`,
the half-scale arithmetic sum equals the negative regularized zero sum plus the
corrected remainder. This exact unconditional identity preserves all multiplicities
and permits cancellation of the origin derivative before taking absolute values. -/
theorem logWeighted_half_regularized_formula {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    {χ : DirichletCharacter ℂ q} (hp : χ.IsPrimitive) (hne : χ ≠ 1) (hinv : χ⁻¹ ≠ 1) {x : ℝ}
    (hx : 2 < x) :
    Arithmetic.characterLogWeightedSum x χ - Arithmetic.characterLogWeightedSum (x / 2) χ =
      -(∑' ρ : ℂ, regularizedLogHalfZeroTerm χ x ρ) +
        (logarithmicHalfRemainder hne x -
          (Real.log 2 : ℂ) *
            (logDeriv χ.completedLFunction 2 - logDeriv χ.completedLFunction 0)) := by
  rw [logWeighted_half_zeroFormula hq hp hne hinv hx,
    regularizedHalfTerm_tsum_eq hq hp hne hinv hx.le]
  ring

/-- At a nonzero parameter, the regularized half-scale term has a numerator with
its linear term explicitly subtracted, and a regular reciprocal correction at two.
This algebraic identity exposes the quadratic cancellation needed near zero. -/
theorem regularHalfTerm_eq_cancelled_kernel {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (x : ℝ)
    {ρ : ℂ} (hρ : ρ ≠ 0) :
    regularizedLogHalfZeroTerm χ x ρ =
      (MeromorphicOn.divisor χ.completedLFunction Set.univ ρ : ℂ) *
        ((((1 - (2 : ℂ) ^ (-ρ)) * (x : ℂ) ^ ρ - (Real.log 2 : ℂ) * ρ) / ρ ^ 2) -
          (Real.log 2 : ℂ) / ((2 : ℂ) - ρ)) := by
  have he : ((Real.log 2 : ℂ) * ρ) / ρ ^ 2 = (Real.log 2 : ℂ) / ρ := by
    rw [pow_two, mul_div_mul_right _ _ hρ]
  dsimp only [regularizedLogHalfZeroTerm, completedLogHalfZeroTerm]
  rw [sub_div, he]
  ring

/-- For positive real `x`, the complex logarithm at `x/2` differs from that at `x`
by the real logarithm of two. Use the real logarithm identities on the positive axis.
This supplies the exact logarithmic differences in the origin residues. -/
theorem complex_log_half_eq_sub_log_two {x : ℝ} (hx : 0 < x) :
    Complex.log ((x / 2 : ℝ) : ℂ) = Complex.log (x : ℂ) - (Real.log 2 : ℂ) := by
  have hhalf : 0 < x / 2 := div_pos hx (by norm_num only)
  rw [← Complex.ofReal_log hhalf.le, ← Complex.ofReal_log hx.le,
    Real.log_div hx.ne' (by norm_num only), Complex.ofReal_sub]

/-- For primitive nonprincipal odd characters and positive scale, the regularized
remainder contains only the completed derivative at two, the gamma derivative at
zero, and trivial-zero corrections. The ordinary origin residue difference and
the completed-to-ordinary bridge cancel the completed derivative at zero. -/
theorem regularizedHalfRemainder_odd {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hp : χ.IsPrimitive) (hne : χ ≠ 1) (ho : χ.Odd) {x : ℝ} (hx : 0 < x) :
    logarithmicHalfRemainder hne x -
        (Real.log 2 : ℂ) * (logDeriv χ.completedLFunction 2 - logDeriv χ.completedLFunction 0) =
      (Real.log 2 : ℂ) * logDeriv (DirichletCharacter.gammaFactor χ) 0 -
            (Real.log 2 : ℂ) * logDeriv χ.completedLFunction 2 +
          logarithmicTrivialCorrection χ x -
        logarithmicTrivialCorrection χ (x / 2) := by
  have hhalf : 0 < x / 2 := div_pos hx (by norm_num only)
  have hbridge := (eventuallyEq_logDeriv_L_zero_of_odd hp hne ho).eq_of_nhds
  dsimp only [logarithmicHalfRemainder]
  rw [dirichletLogResidueAt_zero_of_odd hne x ho, dirichletLogResidueAt_zero_of_odd hne (x / 2) ho,
    deriv_logMellinReg_zero_odd_eq hp hne ho hx, deriv_logMellinReg_zero_odd_eq hp hne ho hhalf,
    complex_log_half_eq_sub_log_two hx, hbridge]
  ring

/-- For primitive nonprincipal even characters and positive scale, the regularized
remainder contains the completed derivative at two, explicit logarithmic constants,
and trivial-zero corrections. Subtract the two cubic-pole residue formulas and
use the canonical even local factor to cancel the completed derivative at zero. -/
theorem regularizedHalfRemainder_even {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hp : χ.IsPrimitive) (hne : χ ≠ 1) (he : χ.Even) {x : ℝ} (hx : 0 < x) :
    logarithmicHalfRemainder hne x -
        (Real.log 2 : ℂ) * (logDeriv χ.completedLFunction 2 - logDeriv χ.completedLFunction 0) =
      -(Real.log 2 : ℂ) * logDeriv χ.completedLFunction 2 -
            (Real.log 2 : ℂ) * (Complex.log (Real.pi : ℂ) + (Real.eulerMascheroniConstant : ℂ)) /
              2 -
            Complex.log (x : ℂ) * (Real.log 2 : ℂ) +
          (Real.log 2 : ℂ) ^ 2 / 2 +
          logarithmicTrivialCorrection χ x -
        logarithmicTrivialCorrection χ (x / 2) := by
  have hhalf : 0 < x / 2 := div_pos hx (by norm_num only)
  dsimp only [logarithmicHalfRemainder]
  rw [dirichletLogResidueAt_zero_of_even hne x he,
    dirichletLogResidueAt_zero_of_even hne (x / 2) he, iteratedDeriv_2_logEvenReg_zero hp hne hx,
    iteratedDeriv_2_logEvenReg_zero hp hne hhalf, complex_log_half_eq_sub_log_two hx,
    logDeriv_evenZeroLocalFactor_zero hp hne]
  ring

/-- For a primitive nonprincipal odd character and its nonprincipal inverse, the
unconditional half-scale formula has an origin-free remainder. Only the completed
derivative at two, the fixed odd gamma derivative, and trivial-zero corrections
remain. Substitute the explicit odd remainder into the summable regularized formula. -/
theorem logWeighted_half_regularized_odd {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    {χ : DirichletCharacter ℂ q} (hp : χ.IsPrimitive) (hne : χ ≠ 1) (hinv : χ⁻¹ ≠ 1) (ho : χ.Odd)
    {x : ℝ} (hx : 2 < x) :
    Arithmetic.characterLogWeightedSum x χ - Arithmetic.characterLogWeightedSum (x / 2) χ =
      -(∑' ρ : ℂ, regularizedLogHalfZeroTerm χ x ρ) +
        ((Real.log 2 : ℂ) * logDeriv (DirichletCharacter.gammaFactor χ) 0 -
              (Real.log 2 : ℂ) * logDeriv χ.completedLFunction 2 +
            logarithmicTrivialCorrection χ x -
          logarithmicTrivialCorrection χ (x / 2)) := by
  rw [logWeighted_half_regularized_formula hq hp hne hinv hx,
    regularizedHalfRemainder_odd hp hne ho (by linarith only [hx] : 0 < x)]

/-- For a primitive nonprincipal even character and its nonprincipal inverse, the
unconditional half-scale formula has an explicit remainder without any derivative
at zero. It contains the completed derivative at two, elementary logarithms, and
trivial-zero corrections. Substitute the even origin cancellation into the formula. -/
theorem logWeighted_half_regularized_even {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    {χ : DirichletCharacter ℂ q} (hp : χ.IsPrimitive) (hne : χ ≠ 1) (hinv : χ⁻¹ ≠ 1) (he : χ.Even)
    {x : ℝ} (hx : 2 < x) :
    Arithmetic.characterLogWeightedSum x χ - Arithmetic.characterLogWeightedSum (x / 2) χ =
      -(∑' ρ : ℂ, regularizedLogHalfZeroTerm χ x ρ) +
        (-(Real.log 2 : ℂ) * logDeriv χ.completedLFunction 2 -
              (Real.log 2 : ℂ) * (Complex.log (Real.pi : ℂ) + (Real.eulerMascheroniConstant : ℂ)) /
                2 -
              Complex.log (x : ℂ) * (Real.log 2 : ℂ) +
            (Real.log 2 : ℂ) ^ 2 / 2 +
            logarithmicTrivialCorrection χ x -
          logarithmicTrivialCorrection χ (x / 2)) := by
  rw [logWeighted_half_regularized_formula hq hp hne hinv hx,
    regularizedHalfRemainder_even hp hne he (by linarith only [hx] : 0 < x)]

/-- The origin logarithmic derivative in either parity is bounded by the
explicit point-two estimate, twice the inverse-square zero mass and the
fixed archimedean correction. -/
theorem origin_logDeriv_le_of_mass {q : ℕ} [NeZero q] (hq : 2 ≤ q) {χ : DirichletCharacter ℂ q}
    (hp : χ.IsPrimitive) (hne : χ ≠ 1) {M : ℝ}
    (hM :
      (∑' ρ : ℂ, (MeromorphicOn.divisor χ.completedLFunction Set.univ ρ : ℝ) / Complex.normSq ρ) ≤
        M) :
    (χ.Odd → ‖logDeriv χ.LFunction 0‖ ≤ 270 + 2 * M) ∧
      (χ.Even → ‖logDeriv (dirichletEvenZeroLocalFactor χ) 0‖ ≤ 270 + 2 * M) := by
  have h₂ := completedLogDeriv_smallShift_at (r := 1) (by norm_num only) le_rfl χ hne 0
  norm_num only [Complex.ofReal_zero, mul_zero, add_zero, div_one, abs_zero,
    Complex.ofReal_ofNat] at h₂
  have hl₂ : 0 < Real.log 2 := Real.log_pos (by norm_num only)
  have hl₄ : Real.log 4 ≤ 7 / 5 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num only, Real.log_pow, Nat.cast_ofNat]
    linarith only [Real.log_two_lt_d9]
  have hmass := halfGenusCorrection_le_mass hq hp hne (inv_ne_one.mpr hne) hM
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hl₂] at hmass
  have hgap : ‖logDeriv χ.completedLFunction 2 - logDeriv χ.completedLFunction 0‖ ≤ 2 * M := by
    exact (mul_le_mul_iff_right₀ hl₂).mp (hmass.trans_eq (by ring))
  have hzero : ‖logDeriv χ.completedLFunction 0‖ ≤ 266 + 2 * M := by
    have hh :=
      norm_sub_le (logDeriv χ.completedLFunction 2)
        (logDeriv χ.completedLFunction 2 - logDeriv χ.completedLFunction 0)
    rw [sub_sub_cancel] at hh
    linarith only [hh, h₂, hgap, hl₄]
  have hπ : ‖Complex.log (Real.pi : ℂ)‖ ≤ 7 / 5 := by
    rw [← Complex.ofReal_log Real.pi_pos.le, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.log_nonneg (by linarith only [Real.pi_gt_three]))]
    exact (Real.log_le_log Real.pi_pos Real.pi_lt_four.le).trans hl₄
  have hγ : ‖(Real.eulerMascheroniConstant : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith only [Real.one_half_lt_eulerMascheroniConstant])]
    linarith only [Real.eulerMascheroniConstant_lt_two_thirds]
  constructor
  · intro ho
    have he := (eventuallyEq_logDeriv_L_zero_of_odd hp hne ho).eq_of_nhds
    rw [he, logDeriv_gammaFactor_zero_odd_eq ho]
    have hlog : ‖Complex.log (2 : ℂ)‖ ≤ 1 := by
      rw [← Complex.ofReal_ofNat, ← Complex.ofReal_log (by norm_num only), Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hl₂]
      linarith only [Real.log_two_lt_d9]
    have hh :=
      norm_sub_le (-Complex.log (Real.pi : ℂ) / 2 - Complex.log 2)
        ((Real.eulerMascheroniConstant : ℂ) / 2)
    have hh' := norm_sub_le (-Complex.log (Real.pi : ℂ) / 2) (Complex.log 2)
    rw [norm_div, Complex.norm_ofNat] at hh
    rw [norm_div, norm_neg, Complex.norm_ofNat] at hh'
    linarith only [norm_sub_le (logDeriv χ.completedLFunction 0)
        (-Complex.log (Real.pi : ℂ) / 2 - Complex.log 2 - (Real.eulerMascheroniConstant : ℂ) / 2),
      hh, hh', hzero, hπ, hγ, hlog]
  · intro _
    rw [logDeriv_evenZeroLocalFactor_zero hp hne]
    have hh := norm_div (Complex.log (Real.pi : ℂ) + (Real.eulerMascheroniConstant : ℂ)) 2
    rw [Complex.norm_ofNat] at hh
    linarith only [norm_add_le (logDeriv χ.completedLFunction 0)
        ((Complex.log (Real.pi : ℂ) + (Real.eulerMascheroniConstant : ℂ)) / 2),
      norm_add_le (Complex.log (Real.pi : ℂ)) (Real.eulerMascheroniConstant : ℂ), hh, hzero, hπ, hγ]

/-- On a positive interval with left endpoint at least two, one upper
bound on the total inverse-square mass controls both origin and trivial-zero
corrections, uniformly in the parity of the character. -/
theorem norm_log_interval_correction_le_mass {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    {χ : DirichletCharacter ℂ q} (hp : χ.IsPrimitive) (hne : χ ≠ 1) {a b M : ℝ} (ha : 2 ≤ a)
    (hab : a ≤ b)
    (hM :
      (∑' ρ : ℂ, (MeromorphicOn.divisor χ.completedLFunction Set.univ ρ : ℝ) / Complex.normSq ρ) ≤
        M) :
    ‖(dirichletLogResidueAt hne b 0 - dirichletLogResidueAt hne a 0) +
          (logarithmicTrivialCorrection χ b - logarithmicTrivialCorrection χ a)‖ ≤
      (270 + 2 * M + Real.log b) * Real.log (b / a) + 2 := by
  obtain ⟨ho, he⟩ := origin_logDeriv_le_of_mass hq hp hne hM
  exact norm_log_interval_correction_le hp hne ha hab ho he

/-- On GRH the total inverse-square mass is at most four times the unit
resolvent mass. The comparison uses `|ρ|² = 1/4 + (Im ρ)²`. -/
theorem inverseSquareMass_le_of_GRH {q : ℕ} [NeZero q] (hq : 2 ≤ q) {χ : DirichletCharacter ℂ q}
    (hg : GRH.GeneralizedRiemannHypothesis) (hp : χ.IsPrimitive) (hne : χ ≠ 1) :
    (∑' ρ : ℂ, (MeromorphicOn.divisor χ.completedLFunction Set.univ ρ : ℝ) / Complex.normSq ρ) ≤
      2 * Real.log q + 152 / 5 := by
  let d (ρ : ℂ) : ℝ := MeromorphicOn.divisor χ.completedLFunction Set.univ ρ
  let g (ρ : ℂ) := d ρ * (1 / (1 + ρ.im ^ 2))
  have hi := inv_ne_one.mpr hne
  have hgs : Summable g := by
    have h :=
      summable_completed_resolvent_terms hq (hg q χ hp) hp hne hi (a := 1) (by norm_num only)
    simpa only [one_pow] using h
  have hb (ρ : ℂ) : d ρ / Complex.normSq ρ ≤ 4 * g ρ := by
    by_cases hd : MeromorphicOn.divisor χ.completedLFunction Set.univ ρ = 0
    · simp only [d, g, hd, Int.cast_zero, zero_div, zero_mul, mul_zero, le_rfl]
    have hr :=
      completedLFunction_zero_re_eq_half hg hp hne hi (completed_zero_of_divisor_ne_zero hne hd)
    have he : Complex.normSq ρ = 1 / 4 + ρ.im ^ 2 := by
      rw [Complex.normSq_apply, hr]
      ring
    have hratio : 1 / Complex.normSq ρ ≤ 4 / (1 + ρ.im ^ 2) := by
      rw [he,
        div_le_div_iff₀ (by linarith only [sq_nonneg ρ.im]) (by linarith only [sq_nonneg ρ.im])]
      nlinarith only [sq_nonneg ρ.im]
    have hAn : AnalyticOnNhd ℂ χ.completedLFunction Set.univ := fun z _ ↦
      (χ.differentiable_completedLFunction hne).analyticAt z
    have hd₀ : 0 ≤ d ρ := by
      dsimp only [d]
      exact_mod_cast MeromorphicOn.AnalyticOnNhd.divisor_nonneg hAn ρ
    calc
      _ = d ρ * (1 / Complex.normSq ρ) := by rw [mul_one_div]
      _ ≤ d ρ * (4 / (1 + ρ.im ^ 2)) := mul_le_mul_of_nonneg_left hratio hd₀
      _ = _ := by
        dsimp only [g]; ring
  have h := (summable_divisor_div_normSq hq hg hp hne hi).tsum_le_tsum hb (hgs.mul_left 4)
  rw [tsum_mul_left] at h
  have hmass := unit_resolvent_zeroMass_le hq (hg q χ hp) hp hne hi
  exact h.trans ((mul_le_mul_of_nonneg_left hmass (by norm_num only)).trans_eq (by ring))

/-- The short-interval correction under GRH uses an explicit logarithmic
conductor bound, independently of the cutoff separating low and high zeros. -/
theorem norm_log_interval_correction_GRH {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    {χ : DirichletCharacter ℂ q} (hg : GRH.GeneralizedRiemannHypothesis) (hp : χ.IsPrimitive)
    (hne : χ ≠ 1) {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    ‖(dirichletLogResidueAt hne b 0 - dirichletLogResidueAt hne a 0) +
          (logarithmicTrivialCorrection χ b - logarithmicTrivialCorrection χ a)‖ ≤
      (270 + 2 * (2 * Real.log q + 152 / 5) + Real.log b) * Real.log (b / a) + 2 :=
  norm_log_interval_correction_le_mass hq hp hne ha hab (inverseSquareMass_le_of_GRH hq hg hp hne)

/-- At `x ≥ 2^24` and conductor at most `x`, the complete logarithmic
correction on the square-root interval is bounded by three under GRH. -/
theorem norm_log_sqrt_correction_le_three {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    {χ : DirichletCharacter ℂ q} (hg : GRH.GeneralizedRiemannHypothesis) (hp : χ.IsPrimitive)
    (hne : χ ≠ 1) {x : ℝ} (hx : 2 ^ 24 ≤ x) (hqx : (q : ℝ) ≤ x) :
    let b := x + Real.sqrt x
    ‖(dirichletLogResidueAt hne b 0 - dirichletLogResidueAt hne x 0) +
          (logarithmicTrivialCorrection χ b - logarithmicTrivialCorrection χ x)‖ ≤
      3 := by
  let s := Real.sqrt x
  let b := x + s
  have hx₂ := (by norm_num only : (2 : ℝ) ≤ 2 ^ 24).trans hx
  have hx₀ := zero_lt_two.trans_le hx₂
  have hs := Real.sqrt_pos.mpr hx₀
  have hxb : x ≤ b := le_add_of_nonneg_right hs.le
  have hsL := Real.sqrt_le_sqrt hx
  rw [show (2 : ℝ) ^ 24 = 4096 ^ 2 by norm_num only, Real.sqrt_sq (by norm_num only)] at hsL
  change 4096 ≤ s at hsL
  have hlog := Real.log_le_sub_one_of_pos (div_pos hs (by norm_num only : (0 : ℝ) < 4096))
  rw [Real.log_div hs.ne' (by norm_num only : (4096 : ℝ) ≠ 0),
    show Real.log s = Real.log x / 2 from Real.log_sqrt hx₀.le,
    show (4096 : ℝ) = 2 ^ (12 : ℕ) by norm_num only, Real.log_pow, Nat.cast_ofNat] at hlog
  have hls : Real.log x ≤ s / 16 := by linarith only [hlog, hsL, Real.log_two_lt_d9]
  have hsq : s ^ 2 = x := Real.sq_sqrt hx₀.le
  have hsle : s ≤ x := Real.sqrt_le_self_iff.mpr (Or.inr (by linarith only [hx₂]))
  have hbl : Real.log b ≤ 2 * Real.log x := by
    have hb : b ≤ x ^ 2 := by
      dsimp only [b]
      nlinarith only [hsle, mul_nonneg hx₀.le (sub_nonneg.mpr hx₂)]
    have h := Real.log_le_log (hx₀.trans_le hxb) hb
    rwa [Real.log_pow, Nat.cast_ofNat] at h
  have hqlog := Real.log_le_log (Nat.cast_pos.mpr (NeZero.pos q)) hqx
  have hA : 270 + 2 * (2 * Real.log q + 152 / 5) + Real.log b ≤ s := by
    linarith only [hbl, hqlog, hls, hsL]
  have hratio := Real.log_le_sub_one_of_pos (div_pos (hx₀.trans_le hxb) hx₀)
  have hratio' : Real.log (b / x) ≤ 1 / s := by
    refine hratio.trans_eq ?_
    dsimp only [b]
    rw [add_div, div_self hx₀.ne', add_sub_cancel_left, ← hsq, pow_two]
    simpa only [mul_one] using mul_div_mul_left (1 : ℝ) s (show s ≠ 0 from hs.ne')
  have hl := Real.log_nonneg ((one_le_div hx₀).mpr hxb)
  have h := norm_log_interval_correction_GRH hq hg hp hne hx₂ hxb
  have hm := mul_le_mul hA hratio' hl hs.le
  rw [mul_one_div, div_self hs.ne'] at hm
  exact h.trans (by linarith only [hm])

end PseudoPrime.AnalyticNumberTheory.DirichletLFunction
