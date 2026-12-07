/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianThroughMiddle
import PseudoPrime.AnalyticNumberTheory.Arithmetic.ReciprocalMangoldtIntervalRH
import PseudoPrime.Analysis.LogTaylorBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-! # Scalar comparison for the staircase coefficient 0.27 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The sum of the four weighted log lengths in the overlap budget. -/
public noncomputable def finite027Rho (s : ℝ) : ℝ :=
  2.8 * (24 - s + 0.002) + 2.25 * 1.002 + 1.06 * 1.002 + 0.04 * 2.252

/-- The undamped signed error allowance of the earlier staircase comparison
when `23 ≤ log(0.27 * L^2) ≤ 24`. The argument `η` bounds the Chebyshev
error divided by the square root of the prime cutoff. -/
public noncomputable def finite027ErrorBudget (L η : ℝ) : ℝ :=
  2 * 59.02 / (3 * Real.sqrt 0.2699) + 6 * 2.1 ^ 2 / Real.pi - 144.44 +
    (8 / 3) * finite027Rho (Real.log (0.27 * L ^ 2)) +
    0.374 +
    1.370249 * η +
    6155 / (Real.sqrt 0.27 * L)

/-- One weighted correlation term above the witness cutoff, where the
sign factor can differ from one. -/
public noncomputable def finite027Overlap (T P : ℕ → ℝ) (m : ℕ) : ℝ :=
  (1 - T m) * P m * (ArithmeticFunction.vonMangoldt m / (m : ℝ))

private theorem finite027_overlap_band (hRH : RiemannHypothesis) {a b cap : ℝ} {T P : ℕ → ℝ}
    (ha : 23 ≤ a) (hab : a ≤ b) (hb : b ≤ 28.25) (hcap : 0 ≤ cap)
    (hT : ∀ m, T m ∈ Set.Icc (-1 / 3 : ℝ) 1)
    (hP : ∀ m ∈ Finset.Ioc ⌊Real.exp a⌋₊ ⌊Real.exp b⌋₊, P m ≤ cap) :
    (∑ m ∈ Finset.Ioc ⌊Real.exp a⌋₊ ⌊Real.exp b⌋₊, finite027Overlap T P m) ≤
      (4 / 3) * cap * (b - a + 0.002) := by
  have h :=
    AnalyticNumberTheory.Arithmetic.reciprocal_mangoldt_interval_error hRH (Real.exp_pos a)
      (Real.exp_le_exp.mpr hab)
      (by
        rw [Real.log_exp]; exact ha)
      (by
        rw [Real.log_exp]; exact hb)
  simp only [Real.log_exp] at h
  have hsum := (abs_lt.mp h).2
  calc
    _ ≤
        ∑ m ∈ Finset.Ioc ⌊Real.exp a⌋₊ ⌊Real.exp b⌋₊,
          ((4 / 3) * cap) * (ArithmeticFunction.vonMangoldt m / (m : ℝ)) :=
      by
      apply Finset.sum_le_sum
      intro m hm
      have ht := hT m
      have ht' : 1 - T m ≤ 4 / 3 := by linarith only [ht.1]
      have hprod :=
        (mul_le_mul_of_nonneg_left (hP m hm) (sub_nonneg.mpr ht.2)).trans
          (mul_le_mul_of_nonneg_right ht' hcap)
      exact
        mul_le_mul_of_nonneg_right hprod
          (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _))
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (by linarith only [hsum]) (mul_nonneg (by norm_num only) hcap)

private theorem finite027_log_final :
    (23.913741 : ℝ) ≤ Real.log (0.27 * 300000 ^ 2) ∧ Real.log (0.27 * 300000 ^ 2) ≤ 23.914 := by
  have h :=
    Analysis.rationalLogIntervalCheck_sound
      (show
        Analysis.rationalLogIntervalCheck 24300000000 35 24 (23913741 / 1000000) (23914 / 1000) =
          true
        by decide +kernel)
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at h ⊢
  exact h

private theorem finite027_log_first : (23.51 : ℝ) ≤ Real.log (0.27 * 245354 ^ 2) := by
  have h :=
    (Analysis.rationalLogIntervalCheck_sound
        (show
          Analysis.rationalLogIntervalCheck (406340450883 / 25) 34 18 (2351 / 100) (2352 / 100) =
            true
          by decide +kernel)).1
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at h ⊢
  exact h

/-- The new cutoff lies within the first overlap band of the staircase
comparison throughout the additional logarithmic interval. -/
public theorem finite027_log_band {L : ℝ} (hL : L ∈ Set.Icc (245354 : ℝ) 300000) :
    Real.log (0.27 * L ^ 2) ∈ Set.Icc (23.51 : ℝ) 23.914 := by
  have hmin : (0 : ℝ) < 0.27 * 245354 ^ 2 := by norm_num only
  have hL₀ : (0 : ℝ) < L := (by norm_num only : (0 : ℝ) < 245354).trans_le hL.1
  have hX := mul_pos (by norm_num only : (0 : ℝ) < 0.27) (pow_pos hL₀ 2)
  have hm : (0.27 : ℝ) * 245354 ^ 2 ≤ 0.27 * L ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num only) hL.1 2) (by norm_num only)
  have hM : 0.27 * L ^ 2 ≤ (0.27 : ℝ) * 300000 ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL₀.le hL.2 2) (by norm_num only)
  exact
    ⟨finite027_log_first.trans (Real.log_le_log hmin hm),
      (Real.log_le_log hX hM).trans finite027_log_final.2⟩

/-- Four certified reciprocal Mangoldt intervals control the overlap of
the staircase above the witness cutoff. The hypotheses are the four pointwise
envelopes for its weighted correlation and the range of the sign factor. -/
public theorem finite027_overlap_error (hRH : RiemannHypothesis) {L : ℝ} {T P : ℕ → ℝ}
    (hL : L ∈ Set.Icc (245354 : ℝ) 300000) (hT : ∀ m, T m ∈ Set.Icc (-1 / 3 : ℝ) 1)
    (h₁ : ∀ m ∈ Finset.Ioc ⌊0.27 * L ^ 2⌋₊ ⌊Real.exp 24⌋₊, P m ≤ 2.8)
    (h₂ : ∀ m ∈ Finset.Ioc ⌊Real.exp 24⌋₊ ⌊Real.exp 25⌋₊, P m ≤ 2.25)
    (h₃ : ∀ m ∈ Finset.Ioc ⌊Real.exp 25⌋₊ ⌊Real.exp 26⌋₊, P m ≤ 1.06)
    (h₄ : ∀ m ∈ Finset.Ioc ⌊Real.exp 26⌋₊ ⌊Real.exp 28.25⌋₊, P m ≤ 0.04) :
    2 * (∑ m ∈ Finset.Ioc ⌊0.27 * L ^ 2⌋₊ ⌊Real.exp 28.25⌋₊, finite027Overlap T P m) ≤
      (8 / 3) * finite027Rho (Real.log (0.27 * L ^ 2)) := by
  let s := Real.log ((0.27 : ℝ) * L ^ 2)
  have hs := finite027_log_band hL
  have hs₁ : 23 ≤ s := (by norm_num only : (23 : ℝ) ≤ 23.51).trans hs.1
  have hs₂ : s ≤ 24 := hs.2.trans (by norm_num only)
  have hX : Real.exp s = (0.27 : ℝ) * L ^ 2 :=
    Real.exp_log
      (mul_pos (by norm_num only) (pow_pos ((by norm_num only : (0 : ℝ) < 245354).trans_le hL.1) _))
  have hb₁ :=
    finite027_overlap_band hRH hs₁ hs₂ (by norm_num only) (by norm_num only) hT (hX.symm ▸ h₁)
  have hb₂ :=
    finite027_overlap_band hRH (by norm_num only : (23 : ℝ) ≤ 24) (by norm_num only : (24 : ℝ) ≤ 25)
      (by norm_num only) (by norm_num only) hT h₂
  have hb₃ :=
    finite027_overlap_band hRH (by norm_num only : (23 : ℝ) ≤ 25) (by norm_num only : (25 : ℝ) ≤ 26)
      (by norm_num only) (by norm_num only) hT h₃
  have hb₄ :=
    finite027_overlap_band hRH (by norm_num only : (23 : ℝ) ≤ 26)
      (by norm_num only : (26 : ℝ) ≤ 28.25) (by norm_num only) (by norm_num only) hT h₄
  have hf₁ := Nat.floor_mono (Real.exp_le_exp.mpr hs₂)
  have hf₂ := Nat.floor_mono (Real.exp_le_exp.mpr (by norm_num only : (24 : ℝ) ≤ 25))
  have hf₃ := Nat.floor_mono (Real.exp_le_exp.mpr (by norm_num only : (25 : ℝ) ≤ 26))
  have hf₄ := Nat.floor_mono (Real.exp_le_exp.mpr (by norm_num only : (26 : ℝ) ≤ 28.25))
  change _ ≤ (8 / 3) * finite027Rho s
  rw [← hX, ← Finset.sum_Ioc_consecutive _ (hf₁.trans (hf₂.trans hf₃)) hf₄, ←
    Finset.sum_Ioc_consecutive _ (hf₁.trans hf₂) hf₃, ← Finset.sum_Ioc_consecutive _ hf₁ hf₂]
  unfold finite027Rho
  linarith only [hb₁, hb₂, hb₃, hb₄]

private theorem finite027_log_tangent {L : ℝ} (hL : L ∈ Set.Icc (245354 : ℝ) 300000) :
    23.913741 - 2 * (300000 - L) / 245354 ≤ Real.log (0.27 * L ^ 2) := by
  have hL₀ := (by norm_num only : (0 : ℝ) < 245354).trans_le hL.1
  have hU₀ : (0 : ℝ) < 300000 := by norm_num only
  have hc : (0.27 : ℝ) ≠ 0 := by norm_num only
  have hlog := Real.log_le_sub_one_of_pos (div_pos hU₀ hL₀)
  have heq : (300000 : ℝ) / L - 1 = (300000 - L) / L := by rw [sub_div, div_self hL₀.ne']
  rw [Real.log_div hU₀.ne' hL₀.ne', heq] at hlog
  have hratio :=
    div_le_div_of_nonneg_left (sub_nonneg.mpr hL.2) (by norm_num only : (0 : ℝ) < 245354) hL.1
  have h := hlog.trans hratio
  have hU := finite027_log_final.1
  rw [Real.log_mul hc (pow_ne_zero _ hU₀.ne'), Real.log_pow, Nat.cast_ofNat] at hU
  rw [Real.log_mul hc (pow_ne_zero _ hL₀.ne'), Real.log_pow, Nat.cast_ofNat]
  linarith only [h, hU]

private theorem finite027_sqrt_low : (0.519615242270 : ℝ) ≤ Real.sqrt 0.27 :=
  Real.le_sqrt_of_sq_le (by norm_num only)

private theorem finite027_conductor_upper :
    (2 * 59.02 : ℝ) / (3 * Real.sqrt 0.2699) ≤ 2 * 59.02 / (3 * 0.519519) := by
  have hs : (0.519519 : ℝ) ≤ Real.sqrt 0.2699 := Real.le_sqrt_of_sq_le (by norm_num only)
  exact
    div_le_div_of_nonneg_left (by norm_num only) (by norm_num only)
      (mul_le_mul_of_nonneg_left hs (by norm_num only))

private theorem finite027_mirror_upper {L : ℝ} (hL : (245354 : ℝ) ≤ L) :
    (6155 : ℝ) / (Real.sqrt 0.27 * L) ≤ 6155 / (0.519615242270 * 245354) := by
  exact
    div_le_div_of_nonneg_left (by norm_num only) (by norm_num only)
      (mul_le_mul finite027_sqrt_low hL (by norm_num only) (Real.sqrt_nonneg _))

/-- On the entire interval from `245354` to `300000`, a normalized
Chebyshev error bound of `1.17` suffices for the earlier signed comparison.
A tangent bound for the logarithm leaves a rational affine comparison. -/
public theorem finite027_scalar_gap {L N η : ℝ} (hL : L ∈ Set.Icc (245354 : ℝ) 300000) (hN₀ : 0 ≤ N)
    (hN : N ≤ 2.13625) (hη : η ≤ 1.17) :
    finite027ErrorBudget L η < N * (1.2828549921807222 * Real.sqrt 0.27 - 2 / 3) * L := by
  let d : ℝ := 1.2828549921807222 * 0.519615242270 - 2 / 3
  have hd : d ≤ 0 := by norm_num only [d]
  have hL₀ : 0 ≤ L := (by norm_num only : (0 : ℝ) ≤ 245354).trans hL.1
  have hs : d ≤ 1.2828549921807222 * Real.sqrt 0.27 - 2 / 3 :=
    sub_le_sub_right (mul_le_mul_of_nonneg_left finite027_sqrt_low (by norm_num only)) _
  have hmargin :=
    mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonpos_right hN hd).trans (mul_le_mul_of_nonneg_left hs hN₀)) hL₀
  have hgamma : (6 * 2.1 ^ 2 : ℝ) / Real.pi ≤ 6 * 2.1 ^ 2 / 3.14 :=
    div_le_div_of_nonneg_left (by norm_num only) (by norm_num only) Real.pi_gt_d2.le
  have h := finite027_log_tangent hL
  have hU := hL.2
  apply lt_of_lt_of_le _ hmargin
  unfold finite027ErrorBudget finite027Rho
  dsimp only [d]
  linarith only [finite027_conductor_upper, finite027_mirror_upper hL.1, hgamma, h, hU, hη]

/-- The signed staircase budget follows from the one-sided Chebyshev bound
at the prime cutoff and the upper bound for the overlap term. The
nonnegative jump multiplies only the lower Chebyshev error. -/
public theorem finite027_budget_of_components {L j W : ℝ} (hL : (245354 : ℝ) ≤ L) (hj₀ : 0 ≤ j)
    (hj : j ≤ 1.370249) (hW : W ≤ (8 / 3) * finite027Rho (Real.log (0.27 * L ^ 2)))
    (hψ :
      let X := 0.27 * L ^ 2;
      X - 1.17 * Real.sqrt X ≤ Chebyshev.psi X) :
    let X := 0.27 * L ^ 2
    2 * 59.02 / (3 * Real.sqrt 0.2699) + 6 * 2.1 ^ 2 / Real.pi - 144.44 + 6000 / Real.sqrt X + W -
        (j * ((Chebyshev.psi X - X) / Real.sqrt X) - 0.374 - 155 / Real.sqrt X) ≤
      finite027ErrorBudget L 1.17 := by
  have hpos : 0 < L := (by norm_num only : (0 : ℝ) < 245354).trans_le hL
  have hX : 0 < (0.27 : ℝ) * L ^ 2 := mul_pos (by norm_num only) (pow_pos hpos _)
  have hs : 0 < Real.sqrt (0.27 * L ^ 2) := Real.sqrt_pos_of_pos hX
  have hψ' : -1.17 ≤ (Chebyshev.psi (0.27 * L ^ 2) - 0.27 * L ^ 2) / Real.sqrt (0.27 * L ^ 2) :=
    (le_div_iff₀ hs).mpr (by linarith only [hψ])
  have hc :=
    (mul_le_mul_of_nonpos_right hj (by norm_num only : (-1.17 : ℝ) ≤ 0)).trans
      (mul_le_mul_of_nonneg_left hψ' hj₀)
  have hr : Real.sqrt (0.27 * L ^ 2) = Real.sqrt 0.27 * L := by
    rw [Real.sqrt_mul (by norm_num only : (0 : ℝ) ≤ 0.27), Real.sqrt_sq hpos.le]
  have hsum :
    (6000 : ℝ) / Real.sqrt (0.27 * L ^ 2) + 155 / Real.sqrt (0.27 * L ^ 2) =
      6155 / (Real.sqrt 0.27 * L) := by
    rw [← add_div, hr]
    norm_num only
  dsimp only
  unfold finite027ErrorBudget
  linarith only [hc, hsum, hW]

/-- The finite bound through logarithm 300000 follows from the signed
staircase comparison and a one-sided Chebyshev bound at the prime cutoff.
The comparison is needed only for uniform triples above the existing cutoff
when all prime bases up to the new cutoff pass. -/
public theorem witness_027_to300000_of_balance {n : ℕ} (hn : 1 < n) (ho : Odd n) (hc : ¬n.Prime)
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hU : Real.log n ≤ 300000)
    (hψ :
      let L := Real.log n
      let X := 0.27 * L ^ 2
      UniformKorseltTriple n → 245354 ≤ L → X - 1.17 * Real.sqrt X ≤ Chebyshev.psi X)
    (hBalance :
      let L := Real.log n
      let X := 0.27 * L ^ 2
      UniformKorseltTriple n →
        245354 ≤ L →
        (∀ p : ℕ, p.Prime → (p : ℝ) ≤ X → PrimeTest.StrongMillerRabinPass n (p : ZMod n)) →
        ∃ N P j W : ℝ,
          0 ≤ N ∧
            N ≤ 2.13625 ∧
            0 ≤ j ∧
            j ≤ 1.370249 ∧
            W ≤ (8 / 3) * finite027Rho (Real.log X) ∧
            P ≤
              2 * N * L / 3 +
                (2 * 59.02 / (3 * Real.sqrt 0.2699) + 6 * 2.1 ^ 2 / Real.pi - 144.44 +
                  6000 / Real.sqrt X +
                  W) ∧
            N * 1.2828549921807222 * Real.sqrt X +
                (j * ((Chebyshev.psi X - X) / Real.sqrt X) - 0.374 - 155 / Real.sqrt X) ≤
              P) :
    HasRejectingPrime n (max 2 (0.27 * Real.log n ^ 2)) := by
  by_cases hlow : Real.log n ≤ 245354
  · exact
      (witness_2699999999_to245354 hn ho hc hGRH hlow).mono
        (max_le_max_left _ (mul_le_mul_of_nonneg_right (by norm_num only) (sq_nonneg _)))
  by_cases hu : UniformKorseltTriple n
  · have hL := le_of_not_ge hlow
    have hw : HasRejectingPrime n (0.27 * Real.log n ^ 2) := by
      by_contra hno
      have hpass (p : ℕ) (hp : p.Prime) (hb : (p : ℝ) ≤ 0.27 * Real.log n ^ 2) :
        PrimeTest.StrongMillerRabinPass n (p : ZMod n) :=
        Classical.byContradiction (fun hf ↦ hno ⟨p, hp, hb, hf⟩)
      obtain ⟨N, P, j, W, hN₀, hN, hj₀, hj, hW, hUpper, hLower⟩ := hBalance hu hL hpass
      have hBudget := finite027_budget_of_components hL hj₀ hj hW (hψ hu hL)
      have hroot : Real.sqrt (0.27 * Real.log n ^ 2) = Real.sqrt 0.27 * Real.log n := by
        rw [Real.sqrt_mul (by norm_num only : (0 : ℝ) ≤ 0.27),
          Real.sqrt_sq ((by norm_num only : (0 : ℝ) ≤ 245354).trans hL)]
      have hLead :
        N * 1.2828549921807222 * Real.sqrt (0.27 * Real.log n ^ 2) =
          N * 1.2828549921807222 * (Real.sqrt 0.27 * Real.log n) :=
        congrArg (N * 1.2828549921807222 * ·) hroot
      have hgap := finite027_scalar_gap ⟨hL, hU⟩ hN₀ hN (le_refl 1.17)
      linarith only [hgap, hUpper, hLower, hBudget, hLead]
    exact hw.mono (le_max_right _ _)
  · exact
      (quarter_witness_to663 hn ho hc hGRH (Or.inr hu)).mono
        (max_le_max_left _ (mul_le_mul_of_nonneg_right (by norm_num only) (sq_nonneg _)))

end PseudoPrime.PrimeTestBounds.MillerRabin
