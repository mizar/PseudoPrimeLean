/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianThroughMiddle
public import PseudoPrime.PrimeTestBounds.MillerRabin.Finite027Correlation
public import PseudoPrime.PrimeTestBounds.MillerRabin.Finite027CoarseCorrelation
public import PseudoPrime.PrimeTestBounds.MillerRabin.Finite027CoarseMass
import PseudoPrime.PrimeTestBounds.MillerRabin.Finite027CoarseErrors
import PseudoPrime.PrimeTestBounds.MillerRabin.Finite027SignedPrefix
import PseudoPrime.PrimeTestBounds.MillerRabin.Finite027TailFloor
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterNonuniformLog8
import PseudoPrime.AnalyticNumberTheory.Arithmetic.ReciprocalMangoldtIntervalRH
import PseudoPrime.Analysis.GammaExpRationalBounds
import PseudoPrime.Analysis.LogTaylorBounds
import PseudoPrime.Analysis.UniformGridCover
import Mathlib.Analysis.Complex.ExponentialBounds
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

/-- The prime cutoff range for the extension beyond the Gaussian endpoint. -/
public theorem finite027_cutoff_band {L : ℝ} (hL : L ∈ Set.Icc (245354 : ℝ) 300000) :
    0.27 * L ^ 2 ∈ Set.Icc (406340450883 / 25 : ℝ) 24300000000 := by
  have hL₀ : (0 : ℝ) < L := (by norm_num only : (0 : ℝ) < 245354).trans_le hL.1
  have hm : (0.27 : ℝ) * 245354 ^ 2 ≤ 0.27 * L ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num only) hL.1 2) (by norm_num only)
  have hM : 0.27 * L ^ 2 ≤ (0.27 : ℝ) * 300000 ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL₀.le hL.2 2) (by norm_num only)
  constructor
  · norm_num only at hm ⊢
    exact hm
  · norm_num only at hM ⊢
    exact hM

/-- The new cutoff lies within the first overlap band of the staircase
comparison throughout the additional logarithmic interval. -/
public theorem finite027_log_band {L : ℝ} (hL : L ∈ Set.Icc (245354 : ℝ) 300000) :
    Real.log (0.27 * L ^ 2) ∈ Set.Icc (23.51 : ℝ) 23.914 := by
  obtain ⟨hm, hM⟩ := finite027_cutoff_band hL
  have hlo : (406340450883 / 25 : ℝ) = 0.27 * 245354 ^ 2 := by norm_num only
  have hhi : (24300000000 : ℝ) = 0.27 * 300000 ^ 2 := by norm_num only
  rw [hlo] at hm
  rw [hhi] at hM
  have hmin : (0 : ℝ) < 0.27 * 245354 ^ 2 := by norm_num only
  have hX := hmin.trans_le hm
  exact
    ⟨finite027_log_first.trans (Real.log_le_log hmin hm),
      (Real.log_le_log hX hM).trans finite027_log_final.2⟩

private theorem finite027_fixedpoint_cross {q w b c d : ℕ} (hq : 0 < q) (hc : 0 < c) (hd : 0 < d)
    (hcheck : d ^ 2 * (b * q - w) ^ 2 ≤ c ^ 2 * b * q ^ 2) :
    (b : ℝ) - ((c : ℝ) / d) * Real.sqrt b ≤ (w : ℝ) / q := by
  have hqr : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hcr : (0 : ℝ) < c := Nat.cast_pos.mpr hc
  have hdr : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  by_cases hw : b * q ≤ w
  · have hw' : (b : ℝ) * q ≤ w := by exact_mod_cast hw
    have h := (le_div_iff₀ hqr).mpr hw'
    exact (sub_le_self _ (mul_nonneg (div_nonneg hcr.le hdr.le) (Real.sqrt_nonneg _))).trans h
  have hw' : w ≤ b * q := (lt_of_not_ge hw).le
  have hs : (d : ℝ) ^ 2 * ((b : ℝ) * q - w) ^ 2 ≤ (c : ℝ) ^ 2 * (b : ℝ) * (q : ℝ) ^ 2 := by
    have hcast := (Nat.cast_le (α := ℝ)).mpr hcheck
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hw'] using hcast
  have hr : (d : ℝ) * ((b : ℝ) * q - w) / ((c : ℝ) * q) ≤ Real.sqrt b := by
    apply Real.le_sqrt_of_sq_le
    rw [div_pow]
    exact (div_le_iff₀ (pow_pos (mul_pos hcr hqr) 2)).mpr (by nlinarith only [hs])
  have h := (div_le_iff₀ (mul_pos hcr hqr)).mp hr
  have hscaled : (b : ℝ) * q - w ≤ (c * Real.sqrt b * q) / d :=
    (le_div_iff₀ hdr).mpr (by nlinarith only [h])
  apply (le_div_iff₀ hqr).mpr
  rw [sub_mul, div_mul_eq_mul_div, div_mul_eq_mul_div]
  linarith only [hscaled]

/-- A grid of certified fixed-point lower bounds for psi supplies the one-sided
estimate needed at the witness cutoff. Each cell uses psi at its left endpoint
and the integer crossing check at its right endpoint, truncated at 24300000000. -/
public theorem finite027_psi_of_grid {L : ℝ} {q : ℕ} {w : ℕ → ℕ}
    (hL : L ∈ Set.Icc (245354 : ℝ) 300000) (hq : 0 < q)
    (hgrid :
      ∀ a : ℕ,
        16253616128 ≤ a →
          a ≤ 24300000000 →
            a % 4096 = 0 →
              let b := min (a + 4096) 24300000000
              (w a : ℝ) / q ≤ Chebyshev.psi a ∧ 25 * (b * q - w a) ^ 2 ≤ 16 * b * q ^ 2) :
    let X := 0.27 * L ^ 2
    X - 1.17 * Real.sqrt X ≤ Chebyshev.psi X := by
  let X : ℝ := 0.27 * L ^ 2
  let a := ⌊X⌋₊ / 4096 * 4096
  let b := min (a + 4096) 24300000000
  obtain ⟨hmin, hmax⟩ := finite027_cutoff_band hL
  change (406340450883 / 25 : ℝ) ≤ X at hmin
  change X ≤ (24300000000 : ℝ) at hmax
  have hX : 0 ≤ X := (by norm_num only : (0 : ℝ) ≤ 406340450883 / 25).trans hmin
  have ha : (a : ℝ) ≤ X := (Nat.cast_le.mpr (Nat.div_mul_le_self _ _)).trans (Nat.floor_le hX)
  have hleft : 16253616128 ≤ a := by
    have hf : 16253616128 ≤ ⌊X⌋₊ :=
      (Nat.le_floor_iff hX).mpr
        ((by norm_num only : (16253616128 : ℝ) ≤ 406340450883 / 25).trans hmin)
    have hd := Nat.div_le_div_right (c := 4096) hf
    simpa only [a, Nat.reduceDiv, Nat.reduceMul] using Nat.mul_le_mul_right 4096 hd
  have har : a ≤ 24300000000 := by exact_mod_cast ha.trans hmax
  have hab : X ≤ (b : ℝ) := by
    rw [Nat.cast_min]
    apply le_min _ hmax
    have hmod := Nat.mod_lt ⌊X⌋₊ (by decide : 0 < 4096)
    have he : a + ⌊X⌋₊ % 4096 = ⌊X⌋₊ := by
      simpa only [a, Nat.mul_comm] using Nat.div_add_mod ⌊X⌋₊ 4096
    have hd : ⌊X⌋₊ + 1 ≤ a + 4096 := by
      calc
        ⌊X⌋₊ + 1 = a + (⌊X⌋₊ % 4096 + 1) := by rw [← Nat.add_assoc, he]
        _ ≤ a + 4096 := Nat.add_le_add_left (Nat.succ_le_of_lt hmod) _
    exact (Nat.lt_floor_add_one X).le.trans (by exact_mod_cast hd)
  obtain ⟨hw, hc⟩ := hgrid a hleft har (Nat.mul_mod_left _ _)
  have hcross : (b : ℝ) - (4 / 5) * Real.sqrt b ≤ (w a : ℝ) / q :=
    finite027_fixedpoint_cross (c := 4) (d := 5) hq (by decide) (by decide) hc
  have hb : (b : ℝ) ≤ 2 * X := by
    have hb' : (b : ℝ) ≤ (a : ℝ) + 4096 := by exact_mod_cast min_le_left (a + 4096) 24300000000
    linarith only [ha, hmin, hb']
  have hs : (4 / 5 : ℝ) * Real.sqrt b ≤ 1.17 * Real.sqrt X := by
    have hsb := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) b)
    have hsX := Real.sq_sqrt hX
    apply le_of_sq_le_sq _ (mul_nonneg (by norm_num only) (Real.sqrt_nonneg _))
    nlinarith only [hsb, hsX, hb, hX]
  have hψ := hcross.trans (hw.trans (Chebyshev.psi_mono ha))
  exact (sub_le_sub hab hs).trans hψ

private theorem finite027_psi_on_wide_cell {x : ℝ} {a b q w : ℕ} (hx : (406340450883 / 25 : ℝ) ≤ x)
    (ha : (a : ℝ) ≤ x) (hxb : x ≤ b) (hb : (b : ℝ) ≤ x + 65536) (hq : 0 < q)
    (hψ : (w : ℝ) / q ≤ Chebyshev.psi a) (hc : 36 * (b * q - w) ^ 2 ≤ 49 * b * q ^ 2) :
    x - 1.17 * Real.sqrt x ≤ Chebyshev.psi x := by
  have hcross : (b : ℝ) - (7 / 6) * Real.sqrt b ≤ (w : ℝ) / q :=
    finite027_fixedpoint_cross (c := 7) (d := 6) hq (by decide) (by decide) hc
  have hx₀ : 0 ≤ x := (by norm_num only : (0 : ℝ) ≤ 406340450883 / 25).trans hx
  have hb' : (b : ℝ) ≤ 1.001 * x := by linarith only [hb, hx]
  have hs : (7 / 6 : ℝ) * Real.sqrt b ≤ 1.17 * Real.sqrt x := by
    have hsb := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) b)
    have hsx := Real.sq_sqrt hx₀
    apply le_of_sq_le_sq _ (mul_nonneg (by norm_num only) (Real.sqrt_nonneg _))
    nlinarith only [hsb, hsx, hb', hx₀]
  exact (sub_le_sub hxb hs).trans (hcross.trans (hψ.trans (Chebyshev.psi_mono ha)))

/-- A fixed-point lower certificate with dyadic cells of width 65536 gives
the required one-sided Chebyshev bound. A cell may be split in half when
its right endpoint fails the crossing test. The last cell stops at 24300000000. -/
public theorem finite027_psi_of_adaptive_grid {L : ℝ} {q : ℕ} {w : ℕ → ℕ}
    (hL : L ∈ Set.Icc (245354 : ℝ) 300000) (hq : 0 < q)
    (hgrid :
      ∀ i : Fin 122779,
        let a := 16253616128 + i.val * 65536
        let m := min (a + 32768) 24300000000
        let b := min (a + 65536) 24300000000
        (w a : ℝ) / q ≤ Chebyshev.psi a ∧
          (36 * (b * q - w a) ^ 2 ≤ 49 * b * q ^ 2 ∨
            36 * (m * q - w a) ^ 2 ≤ 49 * m * q ^ 2 ∧
              (w m : ℝ) / q ≤ Chebyshev.psi m ∧ 36 * (b * q - w m) ^ 2 ≤ 49 * b * q ^ 2)) :
    let X := 0.27 * L ^ 2
    X - 1.17 * Real.sqrt X ≤ Chebyshev.psi X := by
  let X : ℝ := 0.27 * L ^ 2
  obtain ⟨hmin, hmax⟩ := finite027_cutoff_band hL
  change (406340450883 / 25 : ℝ) ≤ X at hmin
  change X ≤ (24300000000 : ℝ) at hmax
  obtain ⟨i, ha, hb⟩ :=
    Analysis.uniform_grid_cover 16253616128 65536 122779 (by decide) X
      ((by norm_num only : (16253616128 : ℝ) ≤ 406340450883 / 25).trans hmin)
      (hmax.trans (by norm_num only))
  let a := 16253616128 + i.val * 65536
  let m := min (a + 32768) 24300000000
  let b := min (a + 65536) 24300000000
  have ha' : (a : ℝ) ≤ X := by simpa only [a, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using ha
  have hb' : X ≤ (b : ℝ) := by
    have hr : X ≤ (a : ℝ) + 65536 := by
      simp only [a, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      linarith only [hb]
    simpa only [b, Nat.cast_min, Nat.cast_add, Nat.cast_ofNat] using le_min hr hmax
  have hstop : (b : ℝ) ≤ (a : ℝ) + 65536 := by exact_mod_cast min_le_left (a + 65536) 24300000000
  have hwidth := hstop.trans (add_le_add_left ha' (65536 : ℝ))
  obtain ⟨hψ, htest⟩ := hgrid i
  rcases htest with ht | ⟨hm, hψm, ht⟩
  · exact finite027_psi_on_wide_cell hmin ha' hb' hwidth hq hψ ht
  by_cases hxm : X ≤ (m : ℝ)
  · have hm' : m ≤ b := min_le_min (Nat.add_le_add_left (by decide) _) le_rfl
    exact finite027_psi_on_wide_cell hmin ha' hxm ((Nat.cast_le.mpr hm').trans hwidth) hq hψ hm
  exact finite027_psi_on_wide_cell hmin (le_of_not_ge hxm) hb' hwidth hq hψm ht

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

private theorem finite027_log_nat_band {a b : ℝ} {m : ℕ}
    (hm : m ∈ Finset.Ioc ⌊Real.exp a⌋₊ ⌊Real.exp b⌋₊) : Real.log m ∈ Set.Icc a b := by
  obtain ⟨hl, hu⟩ := Finset.mem_Ioc.mp hm
  have hl' := (Nat.floor_lt (Real.exp_pos a).le).mp hl
  have hu' := (Nat.cast_le.mpr hu).trans (Nat.floor_le (Real.exp_pos b).le)
  exact ⟨by simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos a) hl'.le,
    by simpa only [Real.log_exp] using Real.log_le_log ((Real.exp_pos a).trans hl') hu'⟩

private theorem staircase_decay_sum_identity (d : ℝ) (m : ℕ) :
    (1 - Real.exp (-(1 : ℝ) / d)) *
        (∑ i ∈ Finset.range m, Real.exp (-(i : ℝ) / d)) =
      1 - Real.exp (-(m : ℝ) / d) := by
  induction m with
  | zero =>
    simp only [Finset.sum_range_zero, mul_zero, Nat.cast_zero, neg_zero, zero_div,
      Real.exp_zero, sub_self]
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih, Nat.cast_succ, neg_add_rev, add_div, Real.exp_add]
    ring

private theorem staircase_decay_sum_upper (m : ℕ) :
    (∑ i ∈ Finset.range m, Real.exp (-(i : ℝ) / 2560)) ≤ 2561 := by
  have h := Real.add_one_le_exp (1 / 2560 : ℝ)
  have hq := (inv_le_inv₀ (Real.exp_pos _) (by norm_num only)).mpr h
  rw [← Real.exp_neg] at hq
  have hq' : 1 / (2561 : ℝ) ≤ 1 - Real.exp (-(1 : ℝ) / 2560) := by
    rw [show ((1 / 2560 : ℝ) + 1)⁻¹ = 2560 / 2561 by norm_num only] at hq
    rw [← neg_div] at hq
    linarith only [hq]
  have hs := mul_le_mul_of_nonneg_right hq' (Finset.sum_nonneg
    (s := Finset.range m) (f := fun i : ℕ ↦ Real.exp (-(i : ℝ) / 2560))
    (fun i _ ↦ (Real.exp_pos _).le))
  rw [staircase_decay_sum_identity] at hs
  linarith only [hs, Real.exp_pos (-(m : ℝ) / 2560)]

private theorem staircase_decay_sum_lower (m : ℕ) :
    1280 * (1 - Real.exp (-(m : ℝ) / 1280)) ≤
      ∑ i ∈ Finset.range m, Real.exp (-(i : ℝ) / 1280) := by
  have hq : 1 - Real.exp (-(1 : ℝ) / 1280) ≤ 1 / 1280 := by
    linarith only [Real.add_one_le_exp (-(1 : ℝ) / 1280)]
  have hs := mul_le_mul_of_nonneg_right hq (Finset.sum_nonneg
    (s := Finset.range m) (f := fun i : ℕ ↦ Real.exp (-(i : ℝ) / 1280))
    (fun i _ ↦ (Real.exp_pos _).le))
  rw [staircase_decay_sum_identity] at hs
  linarith only [hs]

private theorem staircase_abs_tail_upper (m : ℕ) :
    (∑ i ∈ Finset.range m, |(finite027StairSample (8320 + i) : ℝ)|) ≤
      (304665448000000 : ℝ) * 2561 + 1281 * m := by
  calc
    _ ≤ ∑ i ∈ Finset.range m, ((304665448000000 : ℝ) * Real.exp (-(i : ℝ) / 2560) +
        1281) := by
      apply Finset.sum_le_sum
      intro i _
      have h := finite027_stair_tail_bound (Nat.le_add_right 8320 i)
      have hpos : 0 ≤ (finite027StairSample (8320 + i) : ℝ) := by
        exact_mod_cast h.1
      rw [abs_of_nonneg hpos]
      simpa only [Nat.add_sub_cancel_left] using h.2
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul]
      linarith only [staircase_decay_sum_upper m]

private theorem staircase_absolute_mass :
    (∑ i ∈ Finset.range 36160, |(finite027StairSample i : ℝ)|) ≤ (3.4 : ℝ) * (1280 * 10 ^ 15) := by
  have hc : (∑ i ∈ Finset.range 8320, |(finite027StairSample i : ℝ)|) =
      3549861310831522511 := by
    simp only [← Int.cast_abs, ← Nat.cast_natAbs, ← Nat.cast_sum, finite027_cubic_abs_mass,
      Nat.cast_ofNat]
  have ht := staircase_abs_tail_upper 27840
  rw [show (36160 : ℕ) = 8320 + 27840 by decide, Finset.sum_range_add, hc]
  calc
    _ ≤ (3549861310831522511 : ℝ) + (304665448000000 * 2561 + 1281 * (27840 : ℕ)) :=
      add_le_add_right ht _
    _ ≤ _ := by norm_num only [Nat.cast_ofNat]

private theorem staircase_signed_tail_term (i : ℕ) :
    (304665448000000 * Real.exp (-(8320 : ℝ) / 2560)) * Real.exp (-(i : ℝ) / 1280) - 4000000 ≤
      (finite027StairSample (8320 + i) : ℝ) * Real.exp (-((8320 + i : ℕ) : ℝ) / 2560) := by
  have hl := (abs_le.mp (finite027_stair_tail_error (Nat.le_add_right 8320 i))).1
  rw [Nat.add_sub_cancel_left] at hl
  have hp : Real.exp (-((8320 + i : ℕ) : ℝ) / 2560) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (Nat.cast_nonneg _)) (by norm_num only))
  have hmul := mul_le_mul_of_nonneg_right hl
    (Real.exp_pos (-((8320 + i : ℕ) : ℝ) / 2560)).le
  have he : Real.exp (-(i : ℝ) / 2560) * Real.exp (-((8320 + i : ℕ) : ℝ) / 2560) =
      Real.exp (-(8320 : ℝ) / 2560) * Real.exp (-(i : ℝ) / 1280) := by
    rw [← Real.exp_add, ← Real.exp_add]
    apply congrArg Real.exp
    simp only [Nat.cast_add, Nat.cast_ofNat]
    ring
  nlinarith only [hmul, he, hp]

private theorem staircase_signed_tail_lower (m : ℕ) :
    (304665448000000 * Real.exp (-(8320 : ℝ) / 2560)) *
        (1280 * (1 - Real.exp (-(m : ℝ) / 1280))) - 4000000 * m ≤
      ∑ i ∈ Finset.range m,
        (finite027StairSample (8320 + i) : ℝ) * Real.exp (-((8320 + i : ℕ) : ℝ) / 2560) := by
  have h := Finset.sum_le_sum (s := Finset.range m) (fun i _ ↦ staircase_signed_tail_term i)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul] at h
  have h' := mul_le_mul_of_nonneg_left (staircase_decay_sum_lower m)
    (mul_nonneg (by norm_num only) (Real.exp_pos _).le :
      0 ≤ 304665448000000 * Real.exp (-(8320 : ℝ) / 2560))
  linarith only [h, h']

private theorem staircase_signed_tail_coeff :
    (11800000000000 : ℝ) ≤ 304665448000000 * Real.exp (-(8320 : ℝ) / 2560) := by
  have he := Analysis.gamma_exp_taylor_lower_valid (t := (13 / 4 : ℚ)) (n := 28)
    (by norm_num only) (by norm_num only)
  have hq : (11800000000000 : ℚ) ≤ 304665448000000 * Analysis.gammaExpTaylorLower (13 / 4) 28 := by
    decide +kernel
  have h := (Rat.cast_le (K := ℝ)).mpr hq
  simp only [Rat.cast_ofNat, Rat.cast_mul] at h
  have he' : (Analysis.gammaExpTaylorLower (13 / 4) 28 : ℝ) ≤
      Real.exp (-(8320 : ℝ) / 2560) := by
    norm_num only [Rat.cast_div, Rat.cast_ofNat, neg_div] at he ⊢
    exact he
  exact h.trans (mul_le_mul_of_nonneg_left he' (by norm_num only))

private theorem staircase_signed_tail_from_cap {m : ℕ} {q : ℝ} (hq : Real.exp (-(m : ℝ) / 1280) ≤ q)
    (h₁ : q ≤ 1) :
    11800000000000 * (1280 * (1 - q)) - 4000000 * (m : ℝ) ≤
      ∑ i ∈ Finset.range m,
        (finite027StairSample (8320 + i) : ℝ) * Real.exp (-((8320 + i : ℕ) : ℝ) / 2560) := by
  have hp := mul_le_mul staircase_signed_tail_coeff
    (mul_le_mul_of_nonneg_left (sub_le_sub_left hq 1) (by norm_num only : (0 : ℝ) ≤ 1280))
    (mul_nonneg (by norm_num only) (sub_nonneg.mpr h₁))
    ((by norm_num only : (0 : ℝ) ≤ 11800000000000).trans staircase_signed_tail_coeff)
  exact (sub_le_sub_right hp _).trans (staircase_signed_tail_lower m)

private theorem staircase_tail_exp_caps :
    Real.exp (-(960 : ℝ) / 1280) ≤ 0.473 ∧ Real.exp (-(4800 : ℝ) / 1280) ≤ 0.024 := by
  have h₁ := Analysis.gamma_exp_taylor_upper_valid (t := (3 / 4 : ℚ)) (by norm_num only)
  have h₂ := Analysis.gamma_exp_taylor_upper_valid (t := (15 / 4 : ℚ)) (by norm_num only)
  have b₁ : Analysis.gammaExpTaylorUpper (3 / 4) ≤ (473 / 1000 : ℚ) := by decide +kernel
  have b₂ : Analysis.gammaExpTaylorUpper (15 / 4) ≤ (24 / 1000 : ℚ) := by decide +kernel
  have e₁ := h₁.trans ((Rat.cast_le (K := ℝ)).mpr b₁)
  have e₂ := h₂.trans ((Rat.cast_le (K := ℝ)).mpr b₂)
  norm_num only [Rat.cast_div, Rat.cast_ofNat, neg_div] at e₁ e₂ ⊢
  exact ⟨e₁, e₂⟩

/-- The longer signed prefixes include the exponential tail. Their
bounds follow from a finite geometric sum and the uniform rounding error. -/
public theorem finite027_stair_signed_masses :
    (0.39066 : ℝ) * (1280 * 10 ^ 15) ≤
      (∑ i ∈ Finset.range 13120, (finite027StairSample i : ℝ) * Real.exp (-(i : ℝ) / 2560)) ∧
    (0.38536 : ℝ) * (1280 * 10 ^ 15) ≤
      ∑ i ∈ Finset.range 9280, (finite027StairSample i : ℝ) * Real.exp (-(i : ℝ) / 2560) := by
  have hc := finite027_cubic_signed_masses.2.2
  have h₁ := staircase_signed_tail_from_cap (m := 4800) staircase_tail_exp_caps.2 (by norm_num only)
  have h₂ := staircase_signed_tail_from_cap (m := 960) staircase_tail_exp_caps.1 (by norm_num only)
  constructor
  · rw [show (13120 : ℕ) = 8320 + 4800 by decide, Finset.sum_range_add]
    linarith only [hc, h₁]
  · rw [show (9280 : ℕ) = 8320 + 960 by decide, Finset.sum_range_add]
    linarith only [hc, h₂]

private theorem staircase_signed_prefix_mono {m n : ℕ} (hm : 6720 ≤ m) (hn : m ≤ n) :
    (∑ i ∈ Finset.range m, (finite027StairSample i : ℝ) * Real.exp (-(i : ℝ) / 2560)) ≤
      ∑ i ∈ Finset.range n, (finite027StairSample i : ℝ) * Real.exp (-(i : ℝ) / 2560) := by
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn)
  intro i _ hi
  have hi' : m ≤ i := le_of_not_gt (fun h ↦ hi (Finset.mem_range.mpr h))
  exact mul_nonneg (by exact_mod_cast finite027_stair_nonneg_after (hm.trans hi'))
    (Real.exp_pos _).le

private theorem staircase_exp_nat_bound (n : ℕ) : Real.exp (n : ℝ) ≤ (11 / 4 : ℝ) ^ n := by
  have h := Real.exp_nsmul (1 : ℝ) n
  simp only [nsmul_eq_mul, mul_one] at h
  rw [h]
  exact pow_le_pow_left₀ (Real.exp_pos _).le
    (Real.exp_one_lt_d9.le.trans (by norm_num only)) _

private theorem staircase_grid_lower {b m n k : ℕ} {w B : ℝ}
    (hbk : k ≤ 1280 * b) (hk : 8320 ≤ k) (hb : b ≤ 23)
    (hm : 6720 ≤ m) (hm' : m ≤ 36160 - 1280 * b)
    (he : (b : ℝ) / 2 ≤ n) (hw : 0 ≤ w)
    (hW : w * (1280 * 10 ^ 15) ≤
      ∑ i ∈ Finset.range m, (finite027StairSample i : ℝ) * Real.exp (-(i : ℝ) / 2560))
    (hB : B ≤ 7.856 * w - 0.0000000136 * (11 / 4 : ℝ) ^ n) :
    B ≤ Real.exp ((k : ℝ) / 2560) * finite027StairCorrelation ((k : ℝ) / 1280) := by
  have hcap := (hbk.trans (Nat.mul_le_mul_left 1280 hb)).trans_lt
    (by decide : (1280 : ℕ) * 23 < 36160)
  have hprefix := hW.trans
    (staircase_signed_prefix_mono hm (hm'.trans (Nat.sub_le_sub_left hbk 36160)))
  have hv := mul_le_mul finite027_lag_scale_lower hprefix (mul_nonneg hw (by norm_num only))
    (mul_nonneg (by norm_num only) (Real.exp_pos _).le)
  have hmass := (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.sub_le 36160 k))
    (fun i _ _ ↦ abs_nonneg (finite027StairSample i : ℝ))).trans staircase_absolute_mass
  have hExp : Real.exp ((k : ℝ) / 2560) ≤ (11 / 4 : ℝ) ^ n := by
    refine (Real.exp_le_exp.mpr ?_).trans (staircase_exp_nat_bound n)
    have hkR : (k : ℝ) ≤ (1280 : ℝ) * b := by exact_mod_cast hbk
    linarith only [hkR, he]
  have herr₀ := mul_le_mul hExp hmass (Finset.sum_nonneg (fun _ _ ↦ abs_nonneg _))
    (pow_nonneg (by norm_num only) _)
  have herr := mul_le_mul_of_nonneg_left herr₀ (by norm_num only : (0 : ℝ) ≤ 4000000)
  have ha := (abs_le.mp (finite027_stair_lag_error hk hcap)).1
  have hden : 0 < (1280 : ℝ) * 10 ^ 30 := by norm_num only
  have hl := div_le_div_of_nonneg_right hv hden.le
  have hu := div_le_div_of_nonneg_right herr hden.le
  nlinarith only [ha, hl, hu, hB]

private theorem staircase_grid_to_band {a b : ℕ} {B : ℝ} (hab : a ≤ b) (hb : b ≤ 23)
    (hB : 0 ≤ B)
    (hgrid : ∀ k : ℕ, 1280 * a ≤ k → k ≤ 1280 * b →
      B ≤ Real.exp ((k : ℝ) / 2560) * finite027StairCorrelation ((k : ℝ) / 1280)) :
    ∀ y ∈ Set.Icc (a : ℝ) b, B ≤ Real.exp (y / 2) * finite027StairCorrelation y := by
  intro y hy
  by_cases hlast : y = (b : ℝ)
  · have hz := hgrid (1280 * b) (Nat.mul_le_mul_left _ hab) le_rfl
    rw [hlast]
    simp only [Nat.cast_mul, Nat.cast_ofNat] at hz
    rw [show (1280 : ℝ) * b / 2560 = (b : ℝ) / 2 by ring,
      show (1280 : ℝ) * b / 1280 = (b : ℝ) by ring] at hz
    exact hz
  have hy₀ := (Nat.cast_nonneg (α := ℝ) a).trans hy.1
  have hx : 0 ≤ 1280 * y := mul_nonneg (by norm_num only) hy₀
  let k := ⌊1280 * y⌋₊
  let t := 1280 * y - (k : ℝ)
  have hka : 1280 * a ≤ k := by
    apply (Nat.le_floor_iff hx).mpr
    rw [Nat.cast_mul, Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left hy.1 (by norm_num only)
  have hkb : k < 1280 * b := by
    apply (Nat.floor_lt hx).mpr
    rw [Nat.cast_mul, Nat.cast_ofNat]
    exact mul_lt_mul_of_pos_left (lt_of_le_of_ne hy.2 hlast) (by norm_num only)
  have hcap : k < 36160 := (hkb.trans_le (Nat.mul_le_mul_left 1280 hb)).trans
    (by decide : (1280 : ℕ) * 23 < 36160)
  have ht₀ : 0 ≤ t := sub_nonneg.mpr (Nat.floor_le hx)
  have ht₁ : t ≤ 1 := by
    dsimp only [t, k]
    linarith only [Nat.lt_floor_add_one (1280 * y)]
  have hr := hgrid (k + 1) (hka.trans (Nat.le_succ k)) hkb
  simp only [Nat.cast_succ] at hr
  have h := finite027_weighted_corr_cell_lower hcap ht₀ ht₁ hB
    (hgrid k hka hkb.le) hr
  rw [show ((k : ℝ) + t) / 2560 = y / 2 by dsimp only [t]; ring,
    show (1 / 1280 : ℝ) * ((k : ℝ) + t) = y by dsimp only [t]; ring] at h
  exact h

/-- Four lower envelopes of the weighted correlation through log 23.
Signed cubic prefixes and geometric bounds for the rounded tail give
the grid values. The local interpolation preserves each lower bound. -/
public theorem finite027_weighted_correlation_lower :
    (∀ y ∈ Set.Icc (8 : ℝ) 18, (3.06 : ℝ) ≤ Real.exp (y / 2) * finite027StairCorrelation y) ∧
    (∀ y ∈ Set.Icc (18 : ℝ) 21, (3.02 : ℝ) ≤ Real.exp (y / 2) * finite027StairCorrelation y) ∧
    (∀ y ∈ Set.Icc (21 : ℝ) 22, (2.94 : ℝ) ≤ Real.exp (y / 2) * finite027StairCorrelation y) ∧
    (∀ y ∈ Set.Icc (22 : ℝ) 23, (2.74 : ℝ) ≤ Real.exp (y / 2) * finite027StairCorrelation y) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply staircase_grid_to_band (a := 8) (b := 18) (by decide) (by decide) (by norm_num only)
    intro k ha hb
    exact staircase_grid_lower (b := 18) (n := 9) (m := 13120) (w := 0.39066) hb
      ((by decide : 8320 ≤ 1280 * 8).trans ha) (by decide)
      (by decide) (by decide) (by norm_num only) (by norm_num only) finite027_stair_signed_masses.1
      (by norm_num only)
  · apply staircase_grid_to_band (a := 18) (b := 21) (by decide) (by decide) (by norm_num only)
    intro k ha hb
    exact staircase_grid_lower (b := 21) (n := 11) (m := 9280) (w := 0.38536) hb
      ((by decide : 8320 ≤ 1280 * 18).trans ha) (by decide)
      (by decide) (by decide) (by norm_num only) (by norm_num only) finite027_stair_signed_masses.2
      (by norm_num only)
  · apply staircase_grid_to_band (a := 21) (b := 22) (by decide) (by decide) (by norm_num only)
    intro k ha hb
    exact staircase_grid_lower (b := 22) (n := 11) (m := 8000) (w := 0.37580) hb
      ((by decide : 8320 ≤ 1280 * 21).trans ha) (by decide)
      (by decide) (by decide) (by norm_num only) (by norm_num only)
      finite027_cubic_signed_masses.2.1 (by norm_num only)
  · apply staircase_grid_to_band (a := 22) (b := 23) (by decide) (by decide) (by norm_num only)
    intro k ha hb
    exact staircase_grid_lower (b := 23) (n := 12) (m := 6720) (w := 0.34973) hb
      ((by decide : 8320 ≤ 1280 * 22).trans ha) (by decide)
      (by decide) (by decide) (by norm_num only) (by norm_num only) finite027_cubic_signed_masses.1
      (by norm_num only)

private theorem finite027_corr_band_sum {a b B M : ℝ} (hB : 0 ≤ B)
    (hP : ∀ y ∈ Set.Icc a b, B ≤ Real.exp (y / 2) * finite027StairCorrelation y)
    (hM : M ≤ ∑ m ∈ Finset.Ioc ⌊Real.exp a⌋₊ ⌊Real.exp b⌋₊,
      ArithmeticFunction.vonMangoldt m / (m : ℝ)) :
    B * M ≤ ∑ m ∈ Finset.Ioc ⌊Real.exp a⌋₊ ⌊Real.exp b⌋₊,
      (Real.exp (Real.log m / 2) * finite027StairCorrelation (Real.log m)) *
        (ArithmeticFunction.vonMangoldt m / (m : ℝ)) := by
  refine (mul_le_mul_of_nonneg_left hM hB).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro m hm
  exact mul_le_mul_of_nonneg_right (hP _ (finite027_log_nat_band hm))
    (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _))

private theorem finite027_middle_corr_sum_of_mass
    (h₁ : (9.755 : ℝ) ≤ ∑ m ∈ Finset.Ioc ⌊Real.exp 8⌋₊ ⌊Real.exp 18⌋₊,
      ArithmeticFunction.vonMangoldt m / (m : ℝ))
    (h₂ : (2.992 : ℝ) ≤ ∑ m ∈ Finset.Ioc ⌊Real.exp 18⌋₊ ⌊Real.exp 21⌋₊,
      ArithmeticFunction.vonMangoldt m / (m : ℝ))
    (h₃ : (0.997 : ℝ) ≤ ∑ m ∈ Finset.Ioc ⌊Real.exp 21⌋₊ ⌊Real.exp 22⌋₊,
      ArithmeticFunction.vonMangoldt m / (m : ℝ))
    (h₄ : (0.998 : ℝ) ≤ ∑ m ∈ Finset.Ioc ⌊Real.exp 22⌋₊ ⌊Real.exp 23⌋₊,
      ArithmeticFunction.vonMangoldt m / (m : ℝ)) :
    (44.55 : ℝ) ≤ ∑ m ∈ Finset.Ioc ⌊Real.exp 8⌋₊ ⌊Real.exp 23⌋₊,
      (Real.exp (Real.log m / 2) * finite027StairCorrelation (Real.log m)) *
        (ArithmeticFunction.vonMangoldt m / (m : ℝ)) := by
  obtain ⟨p₁, p₂, p₃, p₄⟩ := finite027_weighted_correlation_lower
  have b₁ := finite027_corr_band_sum (by norm_num only) p₁ h₁
  have b₂ := finite027_corr_band_sum (by norm_num only) p₂ h₂
  have b₃ := finite027_corr_band_sum (by norm_num only) p₃ h₃
  have b₄ := finite027_corr_band_sum (by norm_num only) p₄ h₄
  have e₁ := Nat.floor_mono (Real.exp_le_exp.mpr (by norm_num only : (8 : ℝ) ≤ 18))
  have e₂ := Nat.floor_mono (Real.exp_le_exp.mpr (by norm_num only : (18 : ℝ) ≤ 21))
  have e₃ := Nat.floor_mono (Real.exp_le_exp.mpr (by norm_num only : (21 : ℝ) ≤ 22))
  have e₄ := Nat.floor_mono (Real.exp_le_exp.mpr (by norm_num only : (22 : ℝ) ≤ 23))
  rw [← Finset.sum_Ioc_consecutive _ (e₁.trans (e₂.trans e₃)) e₄,
    ← Finset.sum_Ioc_consecutive _ (e₁.trans e₂) e₃, ← Finset.sum_Ioc_consecutive _ e₁ e₂]
  linarith only [b₁, b₂, b₃, b₄]

private theorem finite027_reciprocal_floor_lower (hRH : RiemannHypothesis) {a b q M : ℝ}
    (ha : 8 ≤ a) (hab : a ≤ b) (hq : Real.exp (-a / 2) ≤ q)
    (hM : M ≤ b - a - ((3 * a ^ 2 + 8 * a + 16) * q) / 24) :
    M ≤ ∑ m ∈ Finset.Ioc ⌊Real.exp a⌋₊ ⌊Real.exp b⌋₊,
      ArithmeticFunction.vonMangoldt m / (m : ℝ) := by
  have h := AnalyticNumberTheory.Arithmetic.reciprocal_mangoldt_interval_lower hRH
    (Real.exp_pos a) (Real.exp_le_exp.mpr hab) (by simpa only [Real.log_exp] using ha)
  simp only [Real.log_exp] at h
  have hP : 0 ≤ 3 * a ^ 2 + 8 * a + 16 := by nlinarith only [ha, sq_nonneg a]
  have hq₀ := (Real.exp_pos _).le.trans hq
  have hπ : 24 ≤ 8 * Real.pi := by linarith only [Real.pi_gt_three]
  have hcap :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hq hP)
      (mul_nonneg (by norm_num only) Real.pi_pos.le)).trans
      (div_le_div_of_nonneg_left (mul_nonneg hP hq₀) (by norm_num only) hπ)
  linarith only [h, hM, hcap]

private theorem finite027_reciprocal_exp_bounds :
    Real.exp (-8 / 2 : ℝ) ≤ 0.019 ∧ Real.exp (-18 / 2 : ℝ) ≤ 0.00013 ∧
    Real.exp (-21 / 2 : ℝ) ≤ 0.000030 ∧ Real.exp (-22 / 2 : ℝ) ≤ 0.000019 := by
  have q₁ : Analysis.gammaExpTaylorUpper 4 ≤ (19 / 1000 : ℚ) := by decide +kernel
  have q₂ : Analysis.gammaExpTaylorUpper 9 ≤ (13 / 100000 : ℚ) := by decide +kernel
  have q₃ : Analysis.gammaExpTaylorUpper (21 / 2) ≤ (30 / 1000000 : ℚ) := by decide +kernel
  have q₄ : Analysis.gammaExpTaylorUpper 11 ≤ (19 / 1000000 : ℚ) := by decide +kernel
  have h₁ := (Analysis.gamma_exp_taylor_upper_valid (t := 4) (by norm_num only)).trans
    ((Rat.cast_le (K := ℝ)).mpr q₁)
  have h₂ := (Analysis.gamma_exp_taylor_upper_valid (t := 9) (by norm_num only)).trans
    ((Rat.cast_le (K := ℝ)).mpr q₂)
  have h₃ := (Analysis.gamma_exp_taylor_upper_valid (t := 21 / 2) (by norm_num only)).trans
    ((Rat.cast_le (K := ℝ)).mpr q₃)
  have h₄ := (Analysis.gamma_exp_taylor_upper_valid (t := 11) (by norm_num only)).trans
    ((Rat.cast_le (K := ℝ)).mpr q₄)
  norm_num only [Rat.cast_div, Rat.cast_ofNat, neg_div] at h₁ h₂ h₃ h₄ ⊢
  exact ⟨h₁, h₂, h₃, h₄⟩

private theorem finite027_reciprocal_bands (hRH : RiemannHypothesis) :
    ((9.755 : ℝ) ≤ ∑ m ∈ Finset.Ioc ⌊Real.exp 8⌋₊ ⌊Real.exp 18⌋₊,
      ArithmeticFunction.vonMangoldt m / (m : ℝ)) ∧
    ((2.992 : ℝ) ≤ ∑ m ∈ Finset.Ioc ⌊Real.exp 18⌋₊ ⌊Real.exp 21⌋₊,
      ArithmeticFunction.vonMangoldt m / (m : ℝ)) ∧
    ((0.997 : ℝ) ≤ ∑ m ∈ Finset.Ioc ⌊Real.exp 21⌋₊ ⌊Real.exp 22⌋₊,
      ArithmeticFunction.vonMangoldt m / (m : ℝ)) ∧
    ((0.998 : ℝ) ≤ ∑ m ∈ Finset.Ioc ⌊Real.exp 22⌋₊ ⌊Real.exp 23⌋₊,
      ArithmeticFunction.vonMangoldt m / (m : ℝ)) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := finite027_reciprocal_exp_bounds
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact finite027_reciprocal_floor_lower hRH (by norm_num only) (by norm_num only) h₁
      (by norm_num only)
  · exact finite027_reciprocal_floor_lower hRH (by norm_num only) (by norm_num only) h₂
      (by norm_num only)
  · exact finite027_reciprocal_floor_lower hRH (by norm_num only) (by norm_num only) h₃
      (by norm_num only)
  · exact finite027_reciprocal_floor_lower hRH (by norm_num only) (by norm_num only) h₄
      (by norm_num only)

/-- Under RH, the unshifted correlation sum over prime powers with
logarithms in (8, 23] is at least 44.55. Four grid-certified correlation
bounds are combined with the reciprocal Mangoldt interval estimate. -/
public theorem finite027_middle_corr_sum_lower (hRH : RiemannHypothesis) :
    (44.55 : ℝ) ≤ ∑ m ∈ Finset.Ioc ⌊Real.exp 8⌋₊ ⌊Real.exp 23⌋₊,
      (Real.exp (Real.log m / 2) * finite027StairCorrelation (Real.log m)) *
        (ArithmeticFunction.vonMangoldt m / (m : ℝ)) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := finite027_reciprocal_bands hRH
  exact finite027_middle_corr_sum_of_mass h₁ h₂ h₃ h₄

private theorem finite027_negative_product {t p cap : ℝ}
    (ht : t ∈ Set.Icc (-1 / 3 : ℝ) 1) (hp₀ : -0.007 ≤ p)
    (hp₁ : p ≤ cap) (hc : 0.021 ≤ cap) :
    -2 * (t * p) ≤ (2 / 3) * cap := by
  by_cases h : 0 ≤ p
  · have ht' : -2 * t ≤ (2 / 3 : ℝ) := by linarith only [ht.1]
    calc
      _ = (-2 * t) * p := by ring
      _ ≤ (2 / 3) * p := mul_le_mul_of_nonneg_right ht' h
      _ ≤ _ := mul_le_mul_of_nonneg_left hp₁ (by norm_num only)
  · have hh := mul_le_mul_of_nonneg_left ht.2
      (mul_nonneg (by norm_num only : (0 : ℝ) ≤ 2) (neg_nonneg.mpr (le_of_not_ge h)))
    nlinarith only [hh, hp₀, hc]

private theorem finite027_late_corr_band (hRH : RiemannHypothesis) {a b cap : ℝ} {T : ℕ → ℝ}
    (ha : 23 ≤ a) (hab : a ≤ b) (hb : b ≤ 28.25) (hc : 0.021 ≤ cap)
    (hT : ∀ m, T m ∈ Set.Icc (-1 / 3 : ℝ) 1)
    (hP : ∀ y ∈ Set.Icc a b, Real.exp (y / 2) * finite027StairCorrelation y ≤ cap) :
    -2 * (∑ m ∈ Finset.Ioc ⌊Real.exp a⌋₊ ⌊Real.exp b⌋₊,
      (T m * (Real.exp (Real.log m / 2) * finite027StairCorrelation (Real.log m))) *
        (ArithmeticFunction.vonMangoldt m / (m : ℝ))) ≤ (2 / 3) * cap * (b - a + 0.002) := by
  have h := AnalyticNumberTheory.Arithmetic.reciprocal_mangoldt_interval_error hRH
    (Real.exp_pos a) (Real.exp_le_exp.mpr hab)
    (by simpa only [Real.log_exp] using ha) (by simpa only [Real.log_exp] using hb)
  simp only [Real.log_exp] at h
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ m ∈ Finset.Ioc ⌊Real.exp a⌋₊ ⌊Real.exp b⌋₊,
        ((2 / 3) * cap) * (ArithmeticFunction.vonMangoldt m / (m : ℝ)) := by
      apply Finset.sum_le_sum
      intro m hm
      have hy := finite027_log_nat_band hm
      have hp := finite027_weighted_corr_tail_floor (ha.trans hy.1)
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (finite027_negative_product (hT m) hp.le (hP _ hy) hc)
        (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _))
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (by linarith only [(abs_lt.mp h).2])
        (mul_nonneg (by norm_num only) ((by norm_num only : (0 : ℝ) ≤ 0.021).trans hc))

/-- Under RH the long-lag part of the signed unshifted correlation
contributes at most 4.142 after multiplication by -2. This combines
the four upper caps with the floor -0.007 and the allowed sign range. -/
public theorem finite027_late_corr_correction (hRH : RiemannHypothesis) {T : ℕ → ℝ}
    (hT : ∀ m, T m ∈ Set.Icc (-1 / 3 : ℝ) 1) :
    -2 * (∑ m ∈ Finset.Ioc ⌊Real.exp 23⌋₊ ⌊Real.exp 28.25⌋₊,
      (T m * (Real.exp (Real.log m / 2) * finite027StairCorrelation (Real.log m))) *
        (ArithmeticFunction.vonMangoldt m / (m : ℝ))) ≤ 4.142 := by
  obtain ⟨p₁, p₂, p₃, p₄⟩ := finite027_weighted_correlation_caps
  have h₁ := finite027_late_corr_band hRH (by norm_num only) (by norm_num only)
    (by norm_num only) (by norm_num only) hT p₁
  have h₂ := finite027_late_corr_band hRH (by norm_num only) (by norm_num only)
    (by norm_num only) (by norm_num only) hT p₂
  have h₃ := finite027_late_corr_band hRH (by norm_num only) (by norm_num only)
    (by norm_num only) (by norm_num only) hT p₃
  have h₄ := finite027_late_corr_band hRH (by norm_num only) (by norm_num only)
    (by norm_num only) (by norm_num only) hT p₄
  have e₁ := Nat.floor_mono (Real.exp_le_exp.mpr (by norm_num only : (23 : ℝ) ≤ 24))
  have e₂ := Nat.floor_mono (Real.exp_le_exp.mpr (by norm_num only : (24 : ℝ) ≤ 25))
  have e₃ := Nat.floor_mono (Real.exp_le_exp.mpr (by norm_num only : (25 : ℝ) ≤ 26))
  have e₄ := Nat.floor_mono (Real.exp_le_exp.mpr (by norm_num only : (26 : ℝ) ≤ 28.25))
  rw [← Finset.sum_Ioc_consecutive _ (e₁.trans (e₂.trans e₃)) e₄,
    ← Finset.sum_Ioc_consecutive _ (e₁.trans e₂) e₃, ← Finset.sum_Ioc_consecutive _ e₁ e₂]
  linarith only [h₁, h₂, h₃, h₄]

/-- The unshifted signed term has correction at most -130.238 under RH
when the sign factor equals one through log 23 and the finite initial
correlation sum is at least 22.64. The three ranges meet at log 8 and log 23. -/
public theorem finite027_unshifted_corr_correction (hRH : RiemannHypothesis) {T : ℕ → ℝ}
    (hT : ∀ m, T m ∈ Set.Icc (-1 / 3 : ℝ) 1)
    (hpass : ∀ m ∈ Finset.Ioc 1 ⌊Real.exp 23⌋₊, T m = 1)
    (hsmall : (22.64 : ℝ) ≤ ∑ m ∈ Finset.Ioc 1 ⌊Real.exp 8⌋₊,
      (Real.exp (Real.log m / 2) * finite027StairCorrelation (Real.log m)) *
        (ArithmeticFunction.vonMangoldt m / (m : ℝ))) :
    -2 * (∑ m ∈ Finset.Ioc 1 ⌊Real.exp 28.25⌋₊,
      (T m * (Real.exp (Real.log m / 2) * finite027StairCorrelation (Real.log m))) *
        (ArithmeticFunction.vonMangoldt m / (m : ℝ))) ≤ -130.238 := by
  let W (m : ℕ) : ℝ := (Real.exp (Real.log m / 2) * finite027StairCorrelation (Real.log m)) *
    (ArithmeticFunction.vonMangoldt m / (m : ℝ))
  let WT (m : ℕ) : ℝ :=
    (T m * (Real.exp (Real.log m / 2) * finite027StairCorrelation (Real.log m))) *
      (ArithmeticFunction.vonMangoldt m / (m : ℝ))
  have hmid := finite027_middle_corr_sum_lower hRH
  have hlate := finite027_late_corr_correction hRH hT
  change _ ≤ ∑ m ∈ Finset.Ioc 1 ⌊Real.exp 8⌋₊, W m at hsmall
  change _ ≤ ∑ m ∈ Finset.Ioc ⌊Real.exp 8⌋₊ ⌊Real.exp 23⌋₊, W m at hmid
  change -2 * (∑ m ∈ Finset.Ioc ⌊Real.exp 23⌋₊ ⌊Real.exp 28.25⌋₊, WT m) ≤ _ at hlate
  have e₁ : 1 ≤ ⌊Real.exp 8⌋₊ := by
    simpa only [Nat.floor_one] using Nat.floor_mono
      (Real.one_le_exp_iff.mpr (by norm_num only : (0 : ℝ) ≤ 8))
  have e₂ := Nat.floor_mono (Real.exp_le_exp.mpr (by norm_num only : (8 : ℝ) ≤ 23))
  have e₃ := Nat.floor_mono (Real.exp_le_exp.mpr (by norm_num only : (23 : ℝ) ≤ 28.25))
  have hp : (∑ m ∈ Finset.Ioc 1 ⌊Real.exp 23⌋₊, WT m) =
      ∑ m ∈ Finset.Ioc 1 ⌊Real.exp 23⌋₊, W m := by
    apply Finset.sum_congr rfl
    intro m hm
    simp only [WT, W, hpass m hm, one_mul]
  change -2 * (∑ m ∈ Finset.Ioc 1 ⌊Real.exp 28.25⌋₊, WT m) ≤ _
  rw [← Finset.sum_Ioc_consecutive _ (e₁.trans e₂) e₃, hp, ← Finset.sum_Ioc_consecutive _ e₁ e₂]
  linarith only [hsmall, hmid, hlate]

/-- The coarse staircase and the certified small-prime weight bound
supply the initial contribution to the signed unshifted correction. The
three error bounds compare the block means with the original samples. -/
public theorem finite027_unshifted_corr_of_coarse (hRH : RiemannHypothesis) {T : ℕ → ℝ}
    (hT : ∀ m, T m ∈ Set.Icc (-1 / 3 : ℝ) 1)
    (hpass : ∀ m ∈ Finset.Ioc 1 ⌊Real.exp 23⌋₊, T m = 1)
    (hCoarse : (22.643 : ℝ) ≤ ∑ m ∈ Finset.Ioc 1 ⌊Real.exp 8⌋₊,
      finite027CoarseCorrelation (Real.log m) * finite027SmallWeight m) :
    -2 * (∑ m ∈ Finset.Ioc 1 ⌊Real.exp 28.25⌋₊,
      (T m * (Real.exp (Real.log m / 2) * finite027StairCorrelation (Real.log m))) *
        (ArithmeticFunction.vonMangoldt m / (m : ℝ))) ≤ -130.238 := by
  exact finite027_unshifted_corr_correction hRH hT hpass
    (finite027_small_sum_of_coarse finite027_coarse_prefix_bound finite027_coarse_variation_bound
      finite027_coarse_square_bound hCoarse)

/-- The signed unshifted correction follows from the certified coarse mass
and the errors between the block means and the original samples. The trace
lies in [-1/3, 1] and equals one for 1 < m ≤ floor (exp 23). -/
public theorem finite027_unshifted_corr_certified (hRH : RiemannHypothesis) {T : ℕ → ℝ}
    (hT : ∀ m, T m ∈ Set.Icc (-1 / 3 : ℝ) 1)
    (hpass : ∀ m ∈ Finset.Ioc 1 ⌊Real.exp 23⌋₊, T m = 1) :
    -2 * (∑ m ∈ Finset.Ioc 1 ⌊Real.exp 28.25⌋₊,
      (T m * (Real.exp (Real.log m / 2) * finite027StairCorrelation (Real.log m))) *
        (ArithmeticFunction.vonMangoldt m / (m : ℝ))) ≤ -130.238 := by
  exact finite027_unshifted_corr_of_coarse hRH hT hpass finite027_coarse_mass

/-- The certified staircase correlations give the overlap allowance
above the prime cutoff, using the real logarithm of each prime power
and the four reciprocal Mangoldt intervals. -/
public theorem finite027_stair_overlap_error (hRH : RiemannHypothesis) {L : ℝ} {T : ℕ → ℝ}
    (hL : L ∈ Set.Icc (245354 : ℝ) 300000) (hT : ∀ m, T m ∈ Set.Icc (-1 / 3 : ℝ) 1) :
    let P (m : ℕ) := Real.exp (Real.log m / 2) * finite027StairCorrelation (Real.log m)
    2 * (∑ m ∈ Finset.Ioc ⌊0.27 * L ^ 2⌋₊ ⌊Real.exp 28.25⌋₊, finite027Overlap T P m) ≤
      (8 / 3) * finite027Rho (Real.log (0.27 * L ^ 2)) := by
  intro P
  have hx : 0 < 0.27 * L ^ 2 :=
    (by norm_num only : (0 : ℝ) < 406340450883 / 25).trans_le (finite027_cutoff_band hL).1
  have hlog := (by norm_num only : (23 : ℝ) ≤ 23.51).trans (finite027_log_band hL).1
  have hfloor : ⌊Real.exp 23⌋₊ ≤ ⌊(0.27 : ℝ) * L ^ 2⌋₊ :=
    Nat.floor_mono (by simpa only [Real.exp_log hx] using Real.exp_le_exp.mpr hlog)
  obtain ⟨h₁, h₂, h₃, h₄⟩ := finite027_weighted_correlation_caps
  apply finite027_overlap_error hRH hL hT
  · intro m hm
    obtain ⟨ha, hb⟩ := Finset.mem_Ioc.mp hm
    exact h₁ (Real.log m) (finite027_log_nat_band (Finset.mem_Ioc.mpr ⟨hfloor.trans_lt ha, hb⟩))
  · exact fun m hm ↦ h₂ (Real.log m) (finite027_log_nat_band hm)
  · exact fun m hm ↦ h₃ (Real.log m) (finite027_log_nat_band hm)
  · exact fun m hm ↦ h₄ (Real.log m) (finite027_log_nat_band hm)

/-- For a trace that is one through the prime cutoff, an unsigned correlation
mass of at least 72.22 gives the stronger signed correction on the interval
from 245354 to 300000. The only difference from the unsigned mass is the
overlap above the cutoff, bounded by the four reciprocal Mangoldt intervals. -/
public theorem finite027_signed_corr_of_unsigned (hRH : RiemannHypothesis) {L : ℝ} {T : ℕ → ℝ}
    (hL : L ∈ Set.Icc (245354 : ℝ) 300000) (hT : ∀ m, T m ∈ Set.Icc (-1 / 3 : ℝ) 1) :
    let P (m : ℕ) := Real.exp (Real.log m / 2) * finite027StairCorrelation (Real.log m)
    let X : ℝ := 0.27 * L ^ 2
    let C := Finset.Ioc 1 ⌊Real.exp 28.25⌋₊
    (∀ m ∈ Finset.Ioc 1 ⌊X⌋₊, T m = 1) →
    (72.22 : ℝ) ≤ ∑ m ∈ C, P m * (ArithmeticFunction.vonMangoldt m / (m : ℝ)) →
    -2 * (∑ m ∈ C, (T m * P m) * (ArithmeticFunction.vonMangoldt m / (m : ℝ))) ≤
      -144.44 + (8 / 3) * finite027Rho (Real.log X) := by
  intro P X C hpass hU
  let J := Finset.Ioc ⌊X⌋₊ ⌊Real.exp 28.25⌋₊
  have hX : (1 : ℝ) ≤ X :=
    (by norm_num only : (1 : ℝ) ≤ 406340450883 / 25).trans (finite027_cutoff_band hL).1
  have hcut : 1 ≤ ⌊X⌋₊ := Nat.le_floor (by simpa only [Nat.cast_one] using hX)
  have hsub : J ⊆ C := by
    intro m hm
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hm
    exact Finset.mem_Ioc.mpr ⟨hcut.trans_lt hlo, hhi⟩
  have hsame : (∑ m ∈ C, finite027Overlap T P m) = ∑ m ∈ J, finite027Overlap T P m := by
    symm
    apply Finset.sum_subset hsub
    intro m hm hex
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hm
    have hle : m ≤ ⌊X⌋₊ :=
      le_of_not_gt (fun h ↦ hex (Finset.mem_Ioc.mpr ⟨h, hhi⟩))
    rw [finite027Overlap, hpass m (Finset.mem_Ioc.mpr ⟨hlo, hle⟩), sub_self, zero_mul, zero_mul]
  have hdecomp :
      (∑ m ∈ C, (T m * P m) * (ArithmeticFunction.vonMangoldt m / (m : ℝ))) =
        (∑ m ∈ C, P m * (ArithmeticFunction.vonMangoldt m / (m : ℝ))) -
          ∑ m ∈ C, finite027Overlap T P m := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro m _
    unfold finite027Overlap
    ring
  have hW : 2 * (∑ m ∈ J, finite027Overlap T P m) ≤
      (8 / 3) * finite027Rho (Real.log X) := finite027_stair_overlap_error hRH hL hT
  rw [hdecomp, hsame]
  linarith only [hW, hU]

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
      (quarter_nonuniform_witness hn ho hc hu hGRH).mono
        (max_le_max_left _ (mul_le_mul_of_nonneg_right (by norm_num only) (sq_nonneg _)))

end PseudoPrime.PrimeTestBounds.MillerRabin
