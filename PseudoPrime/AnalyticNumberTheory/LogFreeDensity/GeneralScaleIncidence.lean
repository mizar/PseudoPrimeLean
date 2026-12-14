/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.LogFreeDensity.GeneralScaleHighPrime
public import PseudoPrime.AnalyticNumberTheory.LogFreeDensity.HighPrimeIncidence

/-! # General-scale high-prime incidence with zero multiplicities -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.LogFreeDensity

/-- A primitive-family ledger occurrence supplies a nonprincipal primitive character,
a completed zero in the near-one strip, and the recorded height bound. Extract its
rectangle membership and retain its multiplicity index. This supplies the hypotheses
of the general-scale detector without a bound on the scaled conductor-height logarithm. -/
theorem scaleOccurrence_data {Q : ℕ} {σ η : ℝ} (hσ : σ ≤ 1) (hσeta : 1 - σ ≤ η) (T : ℕ)
    {x :
      Σ q : Fin Q,
        Σ χ : DirichletCharacter ℂ (q.val + 1),
          Σ ρ : ℂ, Fin (analyticOrderNatAt (DirichletCharacter.completedLFunction χ) ρ)}
    (hx : x ∈ occurrenceLedger Q σ T) :
    2 ≤ x.1.val + 1 ∧
      x.2.1 ≠ 1 ∧
      x.2.1.IsPrimitive ∧
      |x.2.2.1.re - 1| ≤ η ∧
      |x.2.2.1.im| ≤ (T : ℝ) ∧ DirichletCharacter.completedLFunction x.2.1 x.2.2.1 = 0 := by
  obtain ⟨q, χ, ρ, i, hχ, hxEq, hprim, hρ⟩ := ledger_mem_extract hx
  subst x
  have hbox := (DirichletL.mem_completedZerosInRectangle_iff.mp hρ).1
  rw [DirichletL.completedRectangleBox, Rectangle.rectangleClosedBox, Complex.mem_reProdIm] at hbox
  have hreBox : ρ.re ∈ Set.uIcc σ 1 := by
    simpa only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, zero_mul, sub_zero, mul_zero, Complex.add_re, Complex.one_re,
      add_zero] using hbox.1
  have hre : σ ≤ ρ.re ∧ ρ.re ≤ 1 := by simpa only [Set.uIcc_of_le hσ, Set.mem_Icc] using hreBox
  have hρre : |ρ.re - 1| ≤ η := by
    rw [abs_le]
    exact ⟨by linarith only [hre.1, hσeta], by linarith only [hre.2, hσeta, hσ]⟩
  have hxocc :
    (⟨ρ, i⟩ : Σ z : ℂ, Fin (analyticOrderNatAt (DirichletCharacter.completedLFunction χ) z)) ∈
      DirichletL.completedZeroMultiplicityOccurrences χ hχ ((σ : ℂ) - (T : ℝ) * Complex.I)
        ((1 : ℂ) + (T : ℝ) * Complex.I) := by
    simp only [DirichletL.completedZeroMultiplicityOccurrences, Finset.mem_sigma]
    exact ⟨hρ, Finset.mem_univ i⟩
  exact
    ⟨modulus_succ_ge_two q.val χ hχ, hχ, hprim, hρre,
      abs_le.mpr (occurrence_height_mem χ hχ σ T hxocc),
      (DirichletL.mem_completedZerosInRectangle_iff.mp hρ).2⟩

/-- Absolute cap and shift constants give, for every sufficiently large conductor
scale and every bounded height, one common support and mesh for the actual family
zero count. The cap is linear in the conductor-height scale; the physical incidence
gain and logarithmic support bound are explicit. Apply the actual zero-window
detector to every ledger occurrence and then the general-scale mean-square estimate.
This removes all detector and cap hypotheses before the hybrid bound is inserted. -/
theorem scaleGridBound_at :
    0 < (scaleDetectCoeff 54) ∧
      0 < (scaleWidth (scaleDetectCoeff 54)) ∧
      3 ≤ (scaleHeight (scaleDetectCoeff 54)) ∧
      ∀ (R T : ℕ) (σ η : ℝ) (Mmin : ℕ),
        (scaleHeight (scaleDetectCoeff 54)) ≤ R →
          T ≤ R →
          σ ≤ 1 →
          1 - σ ≤ η →
          0 < η →
          η ≤ (scaleWidth (scaleDetectCoeff 54)) →
          ∃ N cutoff M W : ℕ,
            4 ≤ N ∧
              (N : ℝ) ≤ scaleDetectCoeff 54 * (1 + η * Real.log ((R : ℝ) * ((R : ℝ) + 3))) ∧
              R ^ 6 ≤ cutoff ∧
              1 ≤ cutoff ∧
              Mmin ≤ M ∧
              0 < M ∧
              (W + 1 : ℝ) / M ≤ η / 8 ∧
              η * Real.exp (-(Real.log 414720 * N)) / (16 * primeLogVariation (4 * N)) ≤
                (2 * W + 1 : ℝ) / M ∧
              η * Real.log ((cutoff : ℝ) + 1) ≤
                2 * ((4 * N : ℕ) + Real.log 414720 * N + Real.log (24 * (Real.log 4 + 4))) +
                  η * Real.log ((R ^ 6 : ℕ) : ℝ) +
                  η * Real.log 3 ∧
              occurrenceNatCount R σ T * (2 * W + 1 : ℝ) *
                  (Real.exp (-(Real.log 414720 * N)) / 16) ^ 2 ≤
                (Nat.ceil (localLogConstant * (1 + 16 * η * Real.log ((R : ℝ) * ((T : ℝ) + 3)))) :
                    ℝ) *
                  highPrimeGridEnergy R T (4 * N) M W R cutoff η := by
  obtain ⟨hB, hη₀, hηsmall, hR₀, hzeros⟩ := scaleWindow_at
  refine ⟨hB, hη₀, hR₀, ?_⟩
  intro R T σ η Mmin hR hT hσ hση hη hηbound
  obtain ⟨N, cutoff, hN, hNupper, hcutoff, hpos, hlog, hsignal⟩ := hzeros R hR η hη hηbound
  let δ := η * Real.exp (-(Real.log 414720 * N)) / (16 * primeLogVariation (4 * N))
  have hD : 0 ≤ Real.log 414720 := Real.log_nonneg (by norm_num only)
  have hδ : 0 < δ :=
    div_pos (mul_pos hη (Real.exp_pos _)) (mul_pos (by norm_num only) (primeLogVariation_pos _))
  have hδsmall : δ ≤ η / 8 := by
    have h := mul_le_mul_of_nonneg_left (primeWindowFactor_le (Real.log 414720) N (4 * N) hD) hη.le
    simpa only [δ, ← mul_div_assoc, mul_one] using h
  obtain ⟨M, W, hMmin, hM, hwidth, hgain⟩ := exists_meshWindow δ Mmin hδ
  have hwidthsmall := hwidth.trans hδsmall
  refine ⟨N, cutoff, M, W, hN, hNupper, hcutoff, hpos, hMmin, hM, hwidthsmall, hgain, hlog, ?_⟩
  apply
    scaleFamily_energy_le R hσ hση hη (hηbound.trans hηsmall) T (4 * N) M W R cutoff hM hwidthsmall
      le_rfl (Real.exp (-(Real.log 414720 * N)) / 16)
      (div_nonneg (Real.exp_pos _).le (by norm_num only))
  intro x hx
  have hq : NeZero (x.1.val + 1) := ⟨Nat.succ_ne_zero _⟩
  obtain ⟨hmod, hχ, hp, hρre, hheight, hzero⟩ := scaleOccurrence_data hσ hση T hx
  obtain ⟨n, hnlow, hnupper, hwindow⟩ :=
    @hsignal (x.1.val + 1) hq x.2.1 hmod (Nat.succ_le_of_lt x.1.isLt) hχ hp x.2.2.1
      (hheight.trans (Nat.cast_le.mpr hT)) hρre hzero
  refine ⟨n, (Nat.le_succ n).trans hnupper, ?_⟩
  intro j hj
  apply hwindow ((j : ℝ) / M)
  rw [abs_sub_comm]
  exact hj.trans hwidth

/-- Absolute cap and shift constants give, for every sufficiently large conductor
scale and every bounded height, one common support and mesh for the actual family
zero count. The cap is linear in the conductor-height scale; the physical incidence
gain and logarithmic support bound are explicit. Apply the actual zero-window
detector to every ledger occurrence and then the general-scale mean-square estimate.
This removes all detector and cap hypotheses before the hybrid bound is inserted. -/
theorem exists_scaleGridBound :
    ∃ B η₀ : ℝ,
      0 < B ∧
        0 < η₀ ∧
        ∃ R₀ : ℕ,
          3 ≤ R₀ ∧
            ∀ (R T : ℕ) (σ η : ℝ) (Mmin : ℕ),
              R₀ ≤ R →
                T ≤ R →
                σ ≤ 1 →
                1 - σ ≤ η →
                0 < η →
                η ≤ η₀ →
                ∃ N cutoff M W : ℕ,
                  4 ≤ N ∧
                    (N : ℝ) ≤ B * (1 + η * Real.log ((R : ℝ) * ((R : ℝ) + 3))) ∧
                    R ^ 6 ≤ cutoff ∧
                    1 ≤ cutoff ∧
                    Mmin ≤ M ∧
                    0 < M ∧
                    (W + 1 : ℝ) / M ≤ η / 8 ∧
                    η * Real.exp (-(Real.log 414720 * N)) / (16 * primeLogVariation (4 * N)) ≤
                      (2 * W + 1 : ℝ) / M ∧
                    η * Real.log ((cutoff : ℝ) + 1) ≤
                      2 * ((4 * N : ℕ) + Real.log 414720 * N + Real.log (24 * (Real.log 4 + 4))) +
                        η * Real.log ((R ^ 6 : ℕ) : ℝ) +
                        η * Real.log 3 ∧
                    occurrenceNatCount R σ T * (2 * W + 1 : ℝ) *
                        (Real.exp (-(Real.log 414720 * N)) / 16) ^ 2 ≤
                      (Nat.ceil
                            (localLogConstant * (1 + 16 * η * Real.log ((R : ℝ) * ((T : ℝ) + 3)))) :
                          ℝ) *
                        highPrimeGridEnergy R T (4 * N) M W R cutoff η := by
  obtain ⟨hB, hη, hR, hgrid⟩ := scaleGridBound_at
  exact ⟨_, _, hB, hη, _, hR, hgrid⟩

end PseudoPrime.AnalyticNumberTheory.LogFreeDensity
