/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.DirichletLFunction.CompletedLogHalfZeros
public import PseudoPrime.AnalyticNumberTheory.DirichletLFunction.LogResidueLedger
public import PseudoPrime.AnalyticNumberTheory.DirichletLFunction.TrivialZeroSeriesLimit
public import PseudoPrime.AnalyticNumberTheory.DirichletLFunction.GenericLogResidues
public import PseudoPrime.AnalyticNumberTheory.Arithmetic.CharacterLogIntegral
import PseudoPrime.AnalyticNumberTheory.DirichletLFunction.PrimitiveLogResidueClosedForms

/-! # Exact logarithmic explicit formula and signed half-scale phase -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.DirichletLFunction

/-- For a rectangle containing 0 and 1, split the logarithmic residue sum
into origin, trivial zeros and completed zeros. The gamma filter identifies multiplicities. -/
theorem logResidue_sum_origin_trivial_zeros {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hne : χ ≠ 1) (x : ℝ) {z w : ℂ} (h0 : (0 : ℂ) ∈ LFunctionSingularitiesInRectangle χ hne z w)
    (h1 : (1 : ℂ) ∈ LFunctionSingularitiesInRectangle χ hne z w) :
    (∑ ρ ∈ LFunctionSingularitiesInRectangle χ hne z w, dirichletLogResidueAt hne x ρ) =
      dirichletLogResidueAt hne x 0 +
          (∑
            ρ ∈
              (dirichletLFunctionZerosInRectangle χ hne z w).filter
                (fun ρ ↦ DirichletCharacter.gammaFactor χ ρ = 0 ∧ ρ ≠ 0),
            LFunctionLogZeroContribution x χ ρ) -
        ∑ ρ ∈ completedLogRectangleLedger χ hne z w, completedLogZeroTerm χ x ρ := by
  classical
  let E := ((LFunctionSingularitiesInRectangle χ hne z w).erase 1).erase 0
  have he :
    (∑ ρ ∈ E, dirichletLogResidueAt hne x ρ) = ∑ ρ ∈ E, LFunctionLogZeroContribution x χ ρ := by
    refine Finset.sum_congr rfl ?_
    intro ρ hρ
    exact
      dirichletLogResidueAt_zero_ne_one hne x (Finset.mem_erase.mp hρ).1
        (Finset.mem_erase.mp (Finset.mem_erase.mp hρ).2).1
  have hs :=
    Finset.sum_filter_add_sum_filter_not E (fun ρ : ℂ ↦ DirichletCharacter.gammaFactor χ ρ = 0)
      (LFunctionLogZeroContribution x χ)
  have ht := erasedGammaZeros_eq_trivialFilter hne z w
  have hc :
    (∑ ρ ∈ E.filter (fun ρ ↦ DirichletCharacter.gammaFactor χ ρ ≠ 0),
        LFunctionLogZeroContribution x χ ρ) =
      -(∑ ρ ∈ completedLogRectangleLedger χ hne z w, completedLogZeroTerm χ x ρ) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl ?_
    intro ρ hρ
    have hm :
      (dirichletLFunctionZeroMultiplicity χ ρ : ℂ) =
        (MeromorphicOn.divisor χ.completedLFunction Set.univ ρ : ℂ) := by
      exact_mod_cast zeroMultiplicity_divisor_gamma_ne hne (Finset.mem_filter.mp hρ).2
    dsimp only [LFunctionLogZeroContribution, completedLogZeroTerm]
    rw [hm]
    ring
  rw [dirichletSplitLogSingularitySum x hne h1 h0, dirichletLogResidueAt_one hne x, zero_add, he, ←
    hs, ht, hc]
  ring

/-- Under primitive GRH and a fixed left edge, passing to cofinal heights
identifies the weighted sum minus its left-edge integral with the residue decomposition. -/
theorem logWeighted_sub_left_zeroFormula_GRH {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    {χ : DirichletCharacter ℂ N} (hGRH : GRH.GeneralizedRiemannHypothesis) (hp : χ.IsPrimitive)
    (hne : χ ≠ 1) (hinv : χ⁻¹ ≠ 1) {x : ℝ} (hx : 1 < x) (m : ℕ) (hm : 1 ≤ m) (T : ℂ)
    (hT :
      ∀ k : ℕ,
        (∑
            ρ ∈
              (dirichletLFunctionZerosInRectangle χ hne
                    (primitiveHeightSeqLowerCorner hN hGRH hp hne hinv (2 * m) k)
                    (primitiveHeightSeqUpperCorner hN hGRH hp hne hinv k)).filter
                (fun ρ ↦ DirichletCharacter.gammaFactor χ ρ = 0 ∧ ρ ≠ 0),
            LFunctionLogZeroContribution x χ ρ) =
          T) :
    Arithmetic.characterLogWeightedSum x χ -
        (((2 * Real.pi : ℝ) : ℂ)⁻¹ *
          ∫ t : ℝ,
            dirichletLogContourKernel x χ
              ((primitiveReciprocalLeftRe (2 * m) : ℂ) + (t : ℂ) * Complex.I)) =
      dirichletLogResidueAt hne x 0 + T - ∑' ρ : ℂ, completedLogZeroTerm χ x ρ := by
  have hA : 2 ≤ 2 * m := Nat.mul_le_mul_left 2 hm
  have hb := tendsto_logBoundary_heightSeq_GRH hN hGRH hp hne hinv hx.le (2 * m) hA
  have hz :=
    tendsto_completedLogZero_height_sum hN hGRH hp hne hinv (zero_lt_one.trans hx) (2 * m) hA
  have hr := (tendsto_const_nhds (x := dirichletLogResidueAt hne x 0 + T)).sub hz
  have he :
    (fun k : ℕ ↦
        -Complex.I / (2 * Real.pi) *
          RectangleGeometry.rectangleBoundaryIntegral (dirichletLogContourKernel x χ)
            (primitiveHeightSeqLowerCorner hN hGRH hp hne hinv (2 * m) k)
            (primitiveHeightSeqUpperCorner hN hGRH hp hne hinv k)) =
      (fun k : ℕ ↦
        dirichletLogResidueAt hne x 0 + T -
          ∑
            ρ ∈
              completedLogRectangleLedger χ hne
                (primitiveHeightSeqLowerCorner hN hGRH hp hne hinv (2 * m) k)
                (primitiveHeightSeqUpperCorner hN hGRH hp hne hinv k),
            completedLogZeroTerm χ x ρ) := by
    funext k
    rw [logContour_heightSeq_normalized_GRH hN hGRH hp hne hinv (zero_lt_one.trans hx) (2 * m) k hA]
    obtain ⟨h0, h1⟩ := heightSeq_zero_one_singular_GRH hN hGRH hp hne hinv (2 * m) k hA
    rw [logResidue_sum_origin_trivial_zeros hne x h0 h1, hT k]
  rw [he] at hb
  exact tendsto_nhds_unique hb hr

/-- Under primitive GRH, a limiting trivial-zero correction yields the exact
weighted sum formula. Send the left edge to minus infinity after the height limit. -/
theorem logWeighted_zeroFormula_of_limit_GRH {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    {χ : DirichletCharacter ℂ N} (hGRH : GRH.GeneralizedRiemannHypothesis) (hp : χ.IsPrimitive)
    (hne : χ ≠ 1) (hinv : χ⁻¹ ≠ 1) {x : ℝ} (hx : 1 < x) (T : ℕ → ℂ) (L : ℂ)
    (hT :
      ∀ m : ℕ,
        1 ≤ m →
          ∀ k : ℕ,
            (∑
                ρ ∈
                  (dirichletLFunctionZerosInRectangle χ hne
                        (primitiveHeightSeqLowerCorner hN hGRH hp hne hinv (2 * m) k)
                        (primitiveHeightSeqUpperCorner hN hGRH hp hne hinv k)).filter
                    (fun ρ ↦ DirichletCharacter.gammaFactor χ ρ = 0 ∧ ρ ≠ 0),
                LFunctionLogZeroContribution x χ ρ) =
              T m)
    (hL : Filter.Tendsto T Filter.atTop (nhds L)) :
    Arithmetic.characterLogWeightedSum x χ =
      dirichletLogResidueAt hne x 0 + L - ∑' ρ : ℂ, completedLogZeroTerm χ x ρ := by
  have hA : Filter.Tendsto (fun m : ℕ ↦ 2 * m) Filter.atTop Filter.atTop := by
    apply Filter.tendsto_atTop_mono _ Filter.tendsto_id
    intro m
    exact Nat.le_mul_of_pos_left m (by decide : 0 < 2)
  have hl := (tendsto_logKernel_left_integral hp hne hinv hx).comp hA
  have hs :=
    (tendsto_const_nhds (x := Arithmetic.characterLogWeightedSum x χ)).sub
      (hl.const_mul (((2 * Real.pi : ℝ) : ℂ)⁻¹))
  simp only [mul_zero, sub_zero] at hs
  have hr :=
    ((tendsto_const_nhds (x := dirichletLogResidueAt hne x 0)).add hL).sub_const
      (∑' ρ : ℂ, completedLogZeroTerm χ x ρ)
  have he :
    (fun m : ℕ ↦
        Arithmetic.characterLogWeightedSum x χ -
          (((2 * Real.pi : ℝ) : ℂ)⁻¹ *
            ∫ t : ℝ,
              dirichletLogContourKernel x χ
                ((primitiveReciprocalLeftRe (2 * m) : ℂ) + (t : ℂ) * Complex.I))) =ᶠ[Filter.atTop]
      (fun m : ℕ ↦ dirichletLogResidueAt hne x 0 + T m - ∑' ρ : ℂ, completedLogZeroTerm χ x ρ) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    exact logWeighted_sub_left_zeroFormula_GRH hN hGRH hp hne hinv hx m hm (T m) (hT m hm)
  exact tendsto_nhds_unique (hs.congr' he) hr

/-- The exact negative trivial-zero series, separated by character parity.
This correction is retained in the logarithmic explicit formula. -/
noncomputable def logarithmicTrivialCorrection {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (x : ℝ) : ℂ := by
  classical
    exact
    if χ.Even then -((∑' j : ℕ, x⁻¹ ^ (2 * (j + 1)) / ((2 * (j + 1) : ℕ) : ℝ) ^ 2 : ℝ) : ℂ)
    else -((∑' j : ℕ, x⁻¹ ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℝ) ^ 2 : ℝ) : ℂ)

/-- Under primitive GRH and x>1, the weighted character sum equals the origin
residue plus the parity-specific trivial correction minus the completed zero series.
Pass to both contour limits; no unspecified intermediate zero contribution remains. -/
theorem logWeighted_zeroFormula_GRH {N : ℕ} [NeZero N] (hN : 2 ≤ N) {χ : DirichletCharacter ℂ N}
    (hGRH : GRH.GeneralizedRiemannHypothesis) (hp : χ.IsPrimitive) (hne : χ ≠ 1) (hinv : χ⁻¹ ≠ 1)
    {x : ℝ} (hx : 1 < x) :
    Arithmetic.characterLogWeightedSum x χ =
      dirichletLogResidueAt hne x 0 + logarithmicTrivialCorrection χ x -
        ∑' ρ : ℂ, completedLogZeroTerm χ x ρ := by
  classical
  let T := fun m : ℕ ↦
    ∑
      ρ ∈
        (dirichletLFunctionZerosInRectangle χ hne
              (primitiveHeightSeqLowerCorner hN hGRH hp hne hinv (2 * m) 0)
              (primitiveHeightSeqUpperCorner hN hGRH hp hne hinv 0)).filter
          (fun ρ ↦ DirichletCharacter.gammaFactor χ ρ = 0 ∧ ρ ≠ 0),
      LFunctionLogZeroContribution x χ ρ
  have hT :
    ∀ m : ℕ,
      1 ≤ m →
        ∀ k : ℕ,
          (∑
              ρ ∈
                (dirichletLFunctionZerosInRectangle χ hne
                      (primitiveHeightSeqLowerCorner hN hGRH hp hne hinv (2 * m) k)
                      (primitiveHeightSeqUpperCorner hN hGRH hp hne hinv k)).filter
                  (fun ρ ↦ DirichletCharacter.gammaFactor χ ρ = 0 ∧ ρ ≠ 0),
              LFunctionLogZeroContribution x χ ρ) =
            T m := by
    intro m hm k
    rcases χ.even_or_odd with he | ho
    · exact
        (sum_evenLogTrivial_rectangle_GRH hN hGRH hp hne hinv he x m k hm).trans
          (sum_evenLogTrivial_rectangle_GRH hN hGRH hp hne hinv he x m 0 hm).symm
    · exact
        (sum_oddLogTrivial_rectangle_GRH hN hGRH hp hne hinv ho x m k hm).trans
          (sum_oddLogTrivial_rectangle_GRH hN hGRH hp hne hinv ho x m 0 hm).symm
  have hlim : Filter.Tendsto T Filter.atTop (nhds (logarithmicTrivialCorrection χ x)) := by
    dsimp only [logarithmicTrivialCorrection]
    by_cases he : χ.Even
    · rw [ite_eq_left he]
      exact tendsto_evenLogTrivial_rectangle_GRH hN hGRH hp hne hinv he hx (fun _ ↦ 0)
    · rw [ite_eq_right he]
      exact
        tendsto_oddLogTrivial_rectangle_GRH hN hGRH hp hne hinv (χ.even_or_odd.resolve_left he) hx
          (fun _ ↦ 0)
  exact logWeighted_zeroFormula_of_limit_GRH hN hGRH hp hne hinv hx T _ hT hlim

/-- The origin-residue difference plus the two trivial-zero corrections.
For primitive characters under GRH this is the remainder in the half-scale phase formula. -/
noncomputable def logarithmicHalfRemainder {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hne : χ ≠ 1) (x : ℝ) : ℂ :=
  dirichletLogResidueAt hne x 0 - dirichletLogResidueAt hne (x / 2) 0 +
      logarithmicTrivialCorrection χ x -
    logarithmicTrivialCorrection χ (x / 2)

/-- Under primitive GRH and x>2, the half-scale difference equals minus the
combined zero series plus the explicit remainder. Subtract the two exact formulas. -/
theorem logWeighted_half_zeroFormula_GRH {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    {χ : DirichletCharacter ℂ N} (hGRH : GRH.GeneralizedRiemannHypothesis) (hp : χ.IsPrimitive)
    (hne : χ ≠ 1) (hinv : χ⁻¹ ≠ 1) {x : ℝ} (hx : 2 < x) :
    Arithmetic.characterLogWeightedSum x χ - Arithmetic.characterLogWeightedSum (x / 2) χ =
      -(∑' ρ : ℂ, completedLogHalfZeroTerm χ x ρ) + logarithmicHalfRemainder hne x := by
  have hx0 : 0 < x := by linarith only [hx]
  rw [logWeighted_zeroFormula_GRH hN hGRH hp hne hinv (show 1 < x by linarith only [hx]),
    logWeighted_zeroFormula_GRH hN hGRH hp hne hinv (show 1 < x / 2 by linarith only [hx]),
    tsum_completedLogHalfZeroTerm_eq_sub hN hGRH hp hne hinv hx0]
  dsimp only [logarithmicHalfRemainder]
  ring

/-- Under primitive GRH and x>2, the real half-scale difference is sqrt(x)
times the signed zero phase plus the real remainder. Factor the absolutely convergent sum. -/
theorem logWeighted_half_phaseFormula_GRH {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    {χ : DirichletCharacter ℂ N} (hGRH : GRH.GeneralizedRiemannHypothesis) (hp : χ.IsPrimitive)
    (hne : χ ≠ 1) (hinv : χ⁻¹ ≠ 1) {x : ℝ} (hx : 2 < x) :
    (Arithmetic.characterLogWeightedSum x χ - Arithmetic.characterLogWeightedSum (x / 2) χ).re =
      Real.sqrt x * logarithmicHalfPhase χ (Real.log x) + (logarithmicHalfRemainder hne x).re := by
  rw [logWeighted_half_zeroFormula_GRH hN hGRH hp hne hinv hx]
  have he :
    (∑' ρ : ℂ, completedLogHalfZeroTerm χ x ρ) =
      (Real.sqrt x : ℂ) * ∑' ρ : ℂ, completedLogHalfPhaseTerm χ (Real.log x) ρ := by
    rw [← tsum_mul_left]
    exact
      tsum_congr
        (halfZeroTerm_eq_sqrt_mul_phase hGRH hp hne hinv (show 0 < x by linarith only [hx]))
  rw [he]
  simp only [Complex.add_re, Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, logarithmicHalfPhase]
  ring

/-- For x≥2 and f(j)≥j+1, the inverse-power square series is at most one.
Compare termwise with a geometric series; this bounds both trivial-zero parities. -/
theorem inverse_power_square_series_le_one {x : ℝ} (hx : 2 ≤ x) (f : ℕ → ℕ)
    (hf : ∀ j : ℕ, j + 1 ≤ f j) : (∑' j : ℕ, x⁻¹ ^ (f j) / (f j : ℝ) ^ 2) ≤ 1 := by
  have hx0 : 0 < x := by linarith only [hx]
  have hi0 : 0 ≤ x⁻¹ := inv_nonneg.mpr hx0.le
  have hi : x⁻¹ ≤ (1 / 2 : ℝ) := by
    have h := one_div_le_one_div_of_le (by norm_num only : (0 : ℝ) < 2) hx
    simpa only [one_div] using h
  have hi1 : x⁻¹ < 1 := by linarith only [hi]
  have ht (j : ℕ) : x⁻¹ ^ (f j) / (f j : ℝ) ^ 2 ≤ x⁻¹ ^ (j + 1) := by
    have hkN : 1 ≤ f j := (Nat.succ_le_succ (Nat.zero_le j)).trans (hf j)
    have hk : (1 : ℝ) ≤ f j := Nat.one_le_cast.mpr hkN
    exact
      (div_le_self (pow_nonneg hi0 _) (by nlinarith only [hk])).trans
        (pow_le_pow_of_le_one hi0 hi1.le (hf j))
  have hn (j : ℕ) : 0 ≤ x⁻¹ ^ (f j) / (f j : ℝ) ^ 2 := div_nonneg (pow_nonneg hi0 _) (sq_nonneg _)
  have he : (fun j : ℕ ↦ x⁻¹ ^ (j + 1)) = (fun j : ℕ ↦ x⁻¹ ^ j * x⁻¹) := by
    funext j
    exact pow_succ _ _
  have hs : Summable (fun j : ℕ ↦ x⁻¹ ^ (j + 1)) := by
    rw [he]
    exact (summable_geometric_of_lt_one hi0 hi1).mul_right x⁻¹
  have hb := Summable.tsum_le_tsum ht (Summable.of_nonneg_of_le hn ht hs) hs
  rw [he, tsum_mul_right, tsum_geometric_of_lt_one hi0 hi1] at hb
  apply hb.trans
  rw [← div_eq_inv_mul]
  apply (div_le_iff₀ (sub_pos.mpr hi1)).mpr
  linarith only [hi]

/-- For x≥2 the norm of the exact trivial correction is at most one.
Apply the inverse-power series bound separately for even and odd characters. -/
theorem norm_logTrivialCorrection_le_one {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {x : ℝ}
    (hx : 2 ≤ x) : ‖logarithmicTrivialCorrection χ x‖ ≤ 1 := by
  classical
  have hn (f : ℕ → ℕ) : 0 ≤ ∑' j : ℕ, x⁻¹ ^ (f j) / (f j : ℝ) ^ 2 :=
    tsum_nonneg
      (fun _ ↦
        div_nonneg (pow_nonneg (inv_nonneg.mpr (show 0 ≤ x by linarith only [hx])) _) (sq_nonneg _))
  dsimp only [logarithmicTrivialCorrection]
  by_cases he : χ.Even
  · rw [ite_eq_left he, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hn _)]
    exact
      inverse_power_square_series_le_one hx (fun j ↦ 2 * (j + 1))
        (fun j ↦ Nat.le_mul_of_pos_left _ (by decide : 0 < 2))
  · rw [ite_eq_right he, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hn _)]
    exact
      inverse_power_square_series_le_one hx (fun j ↦ 2 * j + 1)
        (fun j ↦ Nat.add_le_add_right (Nat.le_mul_of_pos_left j (by decide : 0 < 2)) 1)

/-- Under GRH, the logarithmic difference at two cutoffs above one has a
single absolutely convergent series of zero differences, together with the
differences of the origin and trivial-zero corrections. -/
theorem logWeighted_interval_zeroFormula {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    {χ : DirichletCharacter ℂ q} (hg : GRH.GeneralizedRiemannHypothesis) (hp : χ.IsPrimitive)
    (hne : χ ≠ 1) {a b : ℝ} (ha : 1 < a) (hb : 1 < b) :
    Arithmetic.characterLogWeightedSum b χ - Arithmetic.characterLogWeightedSum a χ =
      (dirichletLogResidueAt hne b 0 - dirichletLogResidueAt hne a 0) +
          (logarithmicTrivialCorrection χ b - logarithmicTrivialCorrection χ a) -
        ∑' ρ : ℂ, (completedLogZeroTerm χ b ρ - completedLogZeroTerm χ a ρ) := by
  have hi := inv_ne_one.mpr hne
  have hsa := (summable_norm_completedLogZeroTerm hq hg hp hne hi (zero_lt_one.trans ha)).of_norm
  have hsb := (summable_norm_completedLogZeroTerm hq hg hp hne hi (zero_lt_one.trans hb)).of_norm
  rw [hsb.tsum_sub hsa, logWeighted_zeroFormula_GRH hq hg hp hne hi ha,
    logWeighted_zeroFormula_GRH hq hg hp hne hi hb]
  ring

/-- For a critical-line exponent the variation on a positive real interval
is bounded by the interval length times the maximum derivative norm. -/
theorem norm_cpow_sub_le_critical {ρ : ℂ} (hr : ρ.re = 1 / 2) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ‖(b : ℂ) ^ ρ - (a : ℂ) ^ ρ‖ ≤ (‖ρ‖ / Real.sqrt a) * (b - a) := by
  have hρ : ρ ≠ 0 := by
    intro h
    rw [h, Complex.zero_re] at hr
    norm_num only at hr
  have hd (x : ℝ) (hx : x ∈ Set.Icc a b) := hasDerivAt_ofReal_cpow_const (ha.trans_le hx.1).ne' hρ
  have h :=
    Convex.norm_image_sub_le_of_norm_deriv_le (C := ‖ρ‖ / Real.sqrt a)
      (fun x hx ↦ (hd x hx).differentiableAt) (fun x hx ↦ ?_) (convex_Icc a b)
      (show a ∈ Set.Icc a b from ⟨le_rfl, hab⟩) (show b ∈ Set.Icc a b from ⟨hab, le_rfl⟩)
  · simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] using h
  · have hx₀ := ha.trans_le hx.1
    rw [(hd x hx).deriv, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx₀, Complex.sub_re,
      Complex.one_re, hr, show (1 / 2 : ℝ) - 1 = -(1 / 2) by norm_num only, Real.rpow_neg hx₀.le, ←
      Real.sqrt_eq_rpow, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (norm_nonneg _) (Real.sqrt_pos.mpr ha) (Real.sqrt_le_sqrt hx.1)

/-- A zero difference is bounded by the smaller of its derivative and
endpoint bounds. This preserves the reciprocal first power for low zeros
and the summable reciprocal square for high zeros. -/
theorem norm_logZero_interval_le {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hg : GRH.GeneralizedRiemannHypothesis) (hp : χ.IsPrimitive) (hne : χ ≠ 1) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (ρ : ℂ) :
    ‖completedLogZeroTerm χ b ρ - completedLogZeroTerm χ a ρ‖ ≤
      ((MeromorphicOn.divisor χ.completedLFunction Set.univ ρ : ℝ) / Complex.normSq ρ) *
        min ((‖ρ‖ / Real.sqrt a) * (b - a)) (Real.sqrt b + Real.sqrt a) := by
  let D := MeromorphicOn.divisor χ.completedLFunction Set.univ ρ
  by_cases hd : D = 0
  · change ‖(D : ℂ) * (b : ℂ) ^ ρ / ρ ^ 2 - (D : ℂ) * (a : ℂ) ^ ρ / ρ ^ 2‖ ≤ _
    have he : MeromorphicOn.divisor χ.completedLFunction Set.univ ρ = 0 := hd
    simp only [he, hd, Int.cast_zero, zero_mul, zero_div, sub_zero, norm_zero, le_rfl]
  have hz := completed_zero_of_divisor_ne_zero hne hd
  have hr := completedLFunction_zero_re_eq_half hg hp hne (inv_ne_one.mpr hne) hz
  have hD : 0 ≤ (D : ℝ) := by
    have hAn : AnalyticOnNhd ℂ χ.completedLFunction Set.univ := fun z _ ↦
      (χ.differentiable_completedLFunction hne).analyticAt z
    exact_mod_cast MeromorphicOn.AnalyticOnNhd.divisor_nonneg hAn ρ
  have hcp :
    ‖(b : ℂ) ^ ρ - (a : ℂ) ^ ρ‖ ≤
      min ((‖ρ‖ / Real.sqrt a) * (b - a)) (Real.sqrt b + Real.sqrt a) := by
    apply le_min (norm_cpow_sub_le_critical hr ha hab)
    have h := norm_sub_le ((b : ℂ) ^ ρ) ((a : ℂ) ^ ρ)
    rwa [Complex.norm_cpow_eq_rpow_re_of_pos (ha.trans_le hab),
      Complex.norm_cpow_eq_rpow_re_of_pos ha, hr, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at h
  change
    ‖(D : ℂ) * (b : ℂ) ^ ρ / ρ ^ 2 - (D : ℂ) * (a : ℂ) ^ ρ / ρ ^ 2‖ ≤
      ((D : ℝ) / Complex.normSq ρ) * _
  rw [← sub_div, ← mul_sub, norm_div, norm_mul, Complex.norm_intCast, abs_of_nonneg hD, norm_pow, ←
    Complex.normSq_eq_norm_sq]
  have h := mul_le_mul_of_nonneg_left hcp (div_nonneg hD (Complex.normSq_nonneg ρ))
  rwa [div_mul_eq_mul_div] at h

/-- Sum the interval bounds over the completed zeros. Absolute convergence
follows from the reciprocal-square endpoint majorant. -/
theorem norm_logZero_interval_sum_le {q : ℕ} [NeZero q] (hq : 2 ≤ q) {χ : DirichletCharacter ℂ q}
    (hg : GRH.GeneralizedRiemannHypothesis) (hp : χ.IsPrimitive) (hne : χ ≠ 1) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) :
    ‖∑' ρ : ℂ, (completedLogZeroTerm χ b ρ - completedLogZeroTerm χ a ρ)‖ ≤
      ∑' ρ : ℂ,
        ((MeromorphicOn.divisor χ.completedLFunction Set.univ ρ : ℝ) / Complex.normSq ρ) *
          min ((‖ρ‖ / Real.sqrt a) * (b - a)) (Real.sqrt b + Real.sqrt a) := by
  let w (ρ : ℂ) := (MeromorphicOn.divisor χ.completedLFunction Set.univ ρ : ℝ) / Complex.normSq ρ
  let f (ρ : ℂ) := completedLogZeroTerm χ b ρ - completedLogZeroTerm χ a ρ
  let g (ρ : ℂ) := w ρ * min ((‖ρ‖ / Real.sqrt a) * (b - a)) (Real.sqrt b + Real.sqrt a)
  have h := norm_logZero_interval_le hg hp hne ha hab
  have hw := summable_divisor_div_normSq hq hg hp hne (inv_ne_one.mpr hne)
  have hgw (ρ : ℂ) : g ρ ≤ w ρ * (Real.sqrt b + Real.sqrt a) := by
    have hAn : AnalyticOnNhd ℂ χ.completedLFunction Set.univ := fun z _ ↦
      (χ.differentiable_completedLFunction hne).analyticAt z
    have hn : 0 ≤ (MeromorphicOn.divisor χ.completedLFunction Set.univ ρ : ℝ) := by
      exact_mod_cast MeromorphicOn.AnalyticOnNhd.divisor_nonneg hAn ρ
    exact mul_le_mul_of_nonneg_left (min_le_right _ _) (div_nonneg hn (Complex.normSq_nonneg _))
  have hgs : Summable g :=
    Summable.of_nonneg_of_le (fun ρ ↦ (norm_nonneg (f ρ)).trans (h ρ)) hgw (hw.mul_right _)
  have hfs : Summable (fun ρ ↦ ‖f ρ‖) := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) h hgs
  exact (norm_tsum_le_tsum_norm hfs).trans (hfs.tsum_le_tsum h hgs)

/-- Split the short-interval zero bound at an absolute ordinate cutoff.
Below the cutoff use the derivative bound with inverse-first-power mass.
Above it use the endpoint bound with inverse-square mass. -/
theorem norm_logZero_interval_le_split {q : ℕ} [NeZero q] (hq : 2 ≤ q) {χ : DirichletCharacter ℂ q}
    (hg : GRH.GeneralizedRiemannHypothesis) (hp : χ.IsPrimitive) (hne : χ ≠ 1) {a b T : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hT : 0 ≤ T) :
    let w := fun ρ : ℂ ↦
      (MeromorphicOn.divisor χ.completedLFunction Set.univ ρ : ℝ) / Complex.normSq ρ
    ‖∑' ρ : ℂ, (completedLogZeroTerm χ b ρ - completedLogZeroTerm χ a ρ)‖ ≤
      (b - a) / Real.sqrt a * (∑' ρ : ℂ, if |ρ.im| ≤ T then w ρ * ‖ρ‖ else 0) +
        (Real.sqrt b + Real.sqrt a) * (∑' ρ : ℂ, if T < |ρ.im| then w ρ else 0) := by
  let w := fun ρ : ℂ ↦
    (MeromorphicOn.divisor χ.completedLFunction Set.univ ρ : ℝ) / Complex.normSq ρ
  let f := fun ρ : ℂ ↦ completedLogZeroTerm χ b ρ - completedLogZeroTerm χ a ρ
  let l := fun ρ : ℂ ↦ if |ρ.im| ≤ T then w ρ * ‖ρ‖ else 0
  let r := fun ρ : ℂ ↦ if T < |ρ.im| then w ρ else 0
  let α := (b - a) / Real.sqrt a
  let β := Real.sqrt b + Real.sqrt a
  have hAn : AnalyticOnNhd ℂ χ.completedLFunction Set.univ := fun z _ ↦
    (χ.differentiable_completedLFunction hne).analyticAt z
  have hw₀ (ρ : ℂ) : 0 ≤ w ρ :=
    div_nonneg (by exact_mod_cast MeromorphicOn.AnalyticOnNhd.divisor_nonneg hAn ρ)
      (Complex.normSq_nonneg ρ)
  have hw : Summable w := summable_divisor_div_normSq hq hg hp hne (inv_ne_one.mpr hne)
  have hl : Summable l := by
    refine Summable.of_nonneg_of_le ?_ ?_ (hw.mul_right (1 / 2 + T))
    · intro ρ
      exact ite_nonneg (mul_nonneg (hw₀ _) (norm_nonneg _)) le_rfl
    · intro ρ
      dsimp only [l]
      split
      · rename_i ht
        by_cases hd : MeromorphicOn.divisor χ.completedLFunction Set.univ ρ = 0
        · simp only [w, hd, Int.cast_zero, zero_div, zero_mul, le_rfl]
        · have hz := completed_zero_of_divisor_ne_zero hne hd
          have hr := completedLFunction_zero_re_eq_half hg hp hne (inv_ne_one.mpr hne) hz
          refine mul_le_mul_of_nonneg_left ((Complex.norm_le_abs_re_add_abs_im ρ).trans ?_) (hw₀ _)
          rw [hr, abs_of_nonneg (by norm_num only : (0 : ℝ) ≤ 1 / 2)]
          exact add_le_add_right ht _
      · exact mul_nonneg (hw₀ _) (add_nonneg (by norm_num only) hT)
  have hr : Summable r := hw.indicator {ρ : ℂ | T < |ρ.im|}
  have hm (ρ : ℂ) : ‖f ρ‖ ≤ α * l ρ + β * r ρ := by
    have h := norm_logZero_interval_le hg hp hne ha hab ρ
    by_cases ht : |ρ.im| ≤ T
    · dsimp only [l, r]
      rw [ite_eq_left ht, ite_eq_right (not_lt_of_ge ht), mul_zero, add_zero]
      exact
        (h.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (hw₀ ρ))).trans_eq
          (by
            dsimp only [α]
            ring)
    · dsimp only [l, r]
      rw [ite_eq_right ht, ite_eq_left (lt_of_not_ge ht), mul_zero, zero_add]
      exact (h.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (hw₀ ρ))).trans_eq (mul_comm _ _)
  have hg' := (hl.mul_left α).add (hr.mul_left β)
  have hf := Summable.of_nonneg_of_le (fun ρ ↦ norm_nonneg (f ρ)) hm hg'
  refine (norm_tsum_le_tsum_norm hf).trans ((hf.tsum_le_tsum hm hg').trans_eq ?_)
  rw [Summable.tsum_add (hl.mul_left α) (hr.mul_left β), tsum_mul_left, tsum_mul_left]

/-- Under GRH, the unsmoothed character sum at `x > 1` is controlled by the
low and high zero masses and the two correction differences on the forward
square-root interval. The short-interval normalization leaves unit weight
on the inverse-first-power mass. -/
theorem norm_characterMangoldt_le_zero_split {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    {χ : DirichletCharacter ℂ q} (hg : GRH.GeneralizedRiemannHypothesis) (hp : χ.IsPrimitive)
    (hne : χ ≠ 1) {x T : ℝ} (hx : 1 < x) (hT : 0 ≤ T) :
    let b := x + Real.sqrt x
    let w := fun ρ : ℂ ↦
      (MeromorphicOn.divisor χ.completedLFunction Set.univ ρ : ℝ) / Complex.normSq ρ
    ‖Arithmetic.characterMangoldtSum x χ‖ ≤
      (Real.sqrt x + 1) *
        ((∑' ρ : ℂ, if |ρ.im| ≤ T then w ρ * ‖ρ‖ else 0) +
          (Real.sqrt b + Real.sqrt x) * (∑' ρ : ℂ, if T < |ρ.im| then w ρ else 0) +
          ‖(dirichletLogResidueAt hne b 0 - dirichletLogResidueAt hne x 0) +
              (logarithmicTrivialCorrection χ b - logarithmicTrivialCorrection χ x)‖ +
          Real.log b) := by
  let b := x + Real.sqrt x
  have hxs := Real.sqrt_pos.mpr (zero_lt_one.trans hx)
  have hb : x ≤ b := le_add_of_nonneg_right hxs.le
  have h := Arithmetic.norm_characterMangoldt_le_sqrt_window χ hx.le
  have hz := norm_logZero_interval_le_split hq hg hp hne (zero_lt_one.trans hx) hb hT
  dsimp only at h hz ⊢
  rw [show b - x = Real.sqrt x by
      dsimp only [b]; ring,
    div_self hxs.ne', one_mul] at hz
  refine h.trans (mul_le_mul_of_nonneg_left (add_le_add_left ?_ _) (add_nonneg hxs.le zero_le_one))
  rw [logWeighted_interval_zeroFormula hq hg hp hne hx (hx.trans_le hb)]
  exact (norm_sub_le _ _).trans ((add_le_add_right hz _).trans_eq (add_comm _ _))

/-- On a positive logarithmic interval the origin residue changes by its
linear logarithmic term for odd characters. The derivative constant cancels. -/
theorem log_origin_diff_odd {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hp : χ.IsPrimitive)
    (hne : χ ≠ 1) (ho : χ.Odd) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    dirichletLogResidueAt hne b 0 - dirichletLogResidueAt hne a 0 =
      -logDeriv χ.LFunction 0 * (Real.log (b / a) : ℂ) := by
  rw [dirichletLogResidueAt_zero_of_odd hne b ho, dirichletLogResidueAt_zero_of_odd hne a ho,
    deriv_logMellinReg_zero_odd_eq hp hne ho hb, deriv_logMellinReg_zero_odd_eq hp hne ho ha, ←
    Complex.ofReal_log ha.le, ← Complex.ofReal_log hb.le, Real.log_div hb.ne' ha.ne',
    Complex.ofReal_sub]
  ring

/-- For even characters the difference of the quadratic logarithms factors
by `log(b/a)`, leaving the logarithmic derivative of the local factor and
the average of the endpoint logarithms. -/
theorem log_origin_diff_even {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hp : χ.IsPrimitive)
    (hne : χ ≠ 1) (he : χ.Even) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    dirichletLogResidueAt hne b 0 - dirichletLogResidueAt hne a 0 =
      -(logDeriv (dirichletEvenZeroLocalFactor χ) 0 + ((Real.log b + Real.log a) / 2 : ℝ)) *
        (Real.log (b / a) : ℂ) := by
  rw [dirichletLogResidueAt_zero_of_even hne b he, dirichletLogResidueAt_zero_of_even hne a he,
    iteratedDeriv_2_logEvenReg_zero hp hne hb, iteratedDeriv_2_logEvenReg_zero hp hne ha, ←
    Complex.ofReal_log ha.le, ← Complex.ofReal_log hb.le, Real.log_div hb.ne' ha.ne']
  simp only [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_ofNat]
  ring

/-- If the origin logarithmic derivative in the character's parity case is
bounded by `A`, the short-interval correction costs at most
`(A + log b) * log(b/a) + 2`. The two trivial-zero terms cost at most one
each, and the even quadratic term is absorbed by the endpoint logarithm. -/
theorem norm_log_interval_correction_le {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hp : χ.IsPrimitive) (hne : χ ≠ 1) {a b A : ℝ} (ha : 2 ≤ a) (hab : a ≤ b)
    (hodd : χ.Odd → ‖logDeriv χ.LFunction 0‖ ≤ A)
    (heven : χ.Even → ‖logDeriv (dirichletEvenZeroLocalFactor χ) 0‖ ≤ A) :
    ‖(dirichletLogResidueAt hne b 0 - dirichletLogResidueAt hne a 0) +
          (logarithmicTrivialCorrection χ b - logarithmicTrivialCorrection χ a)‖ ≤
      (A + Real.log b) * Real.log (b / a) + 2 := by
  have ha₀ := (by norm_num only : (0 : ℝ) < 2).trans_le ha
  have hb₀ := ha₀.trans_le hab
  have hal : (1 : ℝ) ≤ a := (by norm_num only : (1 : ℝ) ≤ 2).trans ha
  have hlb := Real.log_nonneg (hal.trans hab)
  have hl := Real.log_nonneg ((one_le_div ha₀).mpr hab)
  have htriv : ‖logarithmicTrivialCorrection χ b - logarithmicTrivialCorrection χ a‖ ≤ 2 := by
    have hb := norm_logTrivialCorrection_le_one χ (ha.trans hab)
    have hc := norm_logTrivialCorrection_le_one χ ha
    exact (norm_sub_le _ _).trans (by linarith only [hb, hc])
  have horigin :
    ‖dirichletLogResidueAt hne b 0 - dirichletLogResidueAt hne a 0‖ ≤
      (A + Real.log b) * Real.log (b / a) := by
    rcases χ.even_or_odd with he | ho
    · rw [log_origin_diff_even hp hne he ha₀ hb₀, norm_mul, norm_neg, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg hl]
      apply mul_le_mul_of_nonneg_right _ hl
      refine (norm_add_le _ _).trans ?_
      rw [Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg (add_nonneg hlb (Real.log_nonneg hal)) (by norm_num only))]
      linarith only [heven he, Real.log_le_log ha₀ hab]
    · rw [log_origin_diff_odd hp hne ho ha₀ hb₀, norm_mul, norm_neg, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg hl]
      exact mul_le_mul_of_nonneg_right ((hodd ho).trans (le_add_of_nonneg_right hlb)) hl
  exact (norm_add_le _ _).trans (add_le_add horigin htriv)

end PseudoPrime.AnalyticNumberTheory.DirichletLFunction
