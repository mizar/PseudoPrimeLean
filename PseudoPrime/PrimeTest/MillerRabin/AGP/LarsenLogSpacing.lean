/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Order.Interval.Finset.Nat
public import PseudoPrime.PrimeTest.MillerRabin.AGP.LarsenResonance
public import PseudoPrime.AnalyticNumberTheory.AGP.LarsenProgressions
import PseudoPrime.AnalyticNumberTheory.AGP.LarsenPrimeSupply
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Chebyshev

/-! # Spacing of progression log differences -/

@[expose] public section

namespace PseudoPrime.PrimeTest.MillerRabin.AGP

/-- The logarithmic difference of two candidates evaluated at a shared
real parameter. The argument is used on the positive sieve interval. -/
noncomputable def larsenLogDifference (a b h : ℝ) : ℝ :=
  Real.log (a * h + 1) - Real.log (b * h + 1)

/-- The derivative of the log difference is controlled by the difference
of the two coefficients, with both candidate values in the denominator. -/
theorem hasDerivAt_larsen_log_difference {a b h : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hh : 0 ≤ h) :
    HasDerivAt (larsenLogDifference a b) ((a - b) / ((a * h + 1) * (b * h + 1))) h := by
  have h₁ : 0 < a * h + 1 := add_pos_of_nonneg_of_pos (mul_nonneg ha.le hh) zero_lt_one
  have h₂ : 0 < b * h + 1 := add_pos_of_nonneg_of_pos (mul_nonneg hb hh) zero_lt_one
  have hd := (((hasDerivAt_id h).const_mul a).add_const 1).log h₁.ne'
  have he := (((hasDerivAt_id h).const_mul b).add_const 1).log h₂.ne'
  have hf := hd.sub he
  simp only [mul_one, id_eq] at hf
  have hr : a / (a * h + 1) - b / (b * h + 1) = (a - b) / ((a * h + 1) * (b * h + 1)) := by
    rw [div_sub_div _ _ h₁.ne' h₂.ne']
    congr 1
    ring
  rw [hr] at hf
  exact hf

/-- On a fixed positive parameter interval, the log difference for ordered
positive coefficients has an explicit positive lower slope. -/
theorem larsen_log_difference_slope {a b Y x y : ℝ} (hb : 0 ≤ b) (hab : b < a) (hY : 0 ≤ Y)
    (hx : Y ≤ x) (hxy : x ≤ y) (hy : y ≤ 2 * Y) :
    ((a - b) / ((a * (2 * Y) + 1) * (b * (2 * Y) + 1))) * (y - x) ≤
      larsenLogDifference a b y - larsenLogDifference a b x := by
  rcases lt_or_eq_of_le hxy with hlt | rfl
  · let f := larsenLogDifference a b
    let D (v : ℝ) := (a - b) / ((a * v + 1) * (b * v + 1))
    have ha := hb.trans_lt hab
    have hd (v : ℝ) (hv : v ∈ Set.Icc x y) : HasDerivAt f (D v) v :=
      hasDerivAt_larsen_log_difference ha hb ((hY.trans hx).trans hv.1)
    obtain ⟨v, hv, he⟩ :=
      exists_hasDerivAt_eq_slope f D hlt (fun v hv ↦ (hd v hv).continuousAt.continuousWithinAt)
        (fun v hv ↦ hd v ⟨hv.1.le, hv.2.le⟩)
    have hupper := hv.2.le.trans hy
    have hv₀ := (hY.trans hx).trans hv.1.le
    have hden : 0 < (a * v + 1) * (b * v + 1) :=
      mul_pos (add_pos_of_nonneg_of_pos (mul_nonneg ha.le hv₀) zero_lt_one)
        (add_pos_of_nonneg_of_pos (mul_nonneg hb hv₀) zero_lt_one)
    have hc : D (2 * Y) ≤ D v :=
      div_le_div_of_nonneg_left (sub_nonneg.mpr hab.le) hden
        (mul_le_mul (add_le_add (mul_le_mul_of_nonneg_left hupper ha.le) le_rfl)
          (add_le_add (mul_le_mul_of_nonneg_left hupper hb) le_rfl)
          (add_nonneg (mul_nonneg hb hv₀) zero_le_one)
          (add_nonneg (mul_nonneg ha.le (mul_nonneg zero_le_two hY)) zero_le_one))
    exact (le_div_iff₀ (sub_pos.mpr hlt)).mp (hc.trans_eq he)
  · rw [sub_self, sub_self, mul_zero]

/-- A finite set of integer parameters occupies at most its real diameter
plus one positions. This transfers the analytic separation estimate to counting. -/
private theorem larsen_count_of_diameter (J : Finset ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hdiam : ∀ x ∈ J, ∀ y ∈ J, x ≤ y → (y : ℝ) - x ≤ B) : (J.card : ℝ) ≤ 1 + B := by
  by_cases hJ : J.Nonempty
  · let lo := J.min' hJ
    let hi := J.max' hJ
    have hlo : lo ∈ J := Finset.min'_mem _ _
    have hhi : hi ∈ J := Finset.max'_mem _ _
    have hlh : lo ≤ hi := Finset.le_max' _ _ hlo
    have hsub : J ⊆ Finset.Icc lo hi := fun z hz ↦
      Finset.mem_Icc.mpr ⟨Finset.min'_le _ _ hz, Finset.le_max' _ _ hz⟩
    have hn : J.card ≤ hi + 1 - lo := by
      rw [← Nat.card_Icc]
      exact Finset.card_le_card hsub
    have hc : (J.card : ℝ) ≤ ((hi + 1 - lo : ℕ) : ℝ) := Nat.cast_le.mpr hn
    rw [Nat.cast_sub (hlh.trans (Nat.le_succ _)), Nat.cast_succ] at hc
    linarith only [hc, hdiam lo hlo hi hhi hlh]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hJ, Finset.card_empty, Nat.cast_zero]
    exact zero_le_one.trans (le_add_of_nonneg_right hB)

/-- A finite set of integer parameters whose log differences lie in one
window has cardinality bounded by the window width divided by the smallest
increment, plus one. The parameters may lie on any positive-step progression. -/
theorem larsen_log_window_card (I : Finset ℕ) {a b Y step offset c ε : ℝ} (hb : 0 ≤ b) (hab : b < a)
    (hY : 0 ≤ Y) (hstep : 0 < step) (hε : 0 ≤ ε)
    (hI : ∀ t ∈ I, step * (t : ℝ) + offset ∈ Set.Icc Y (2 * Y)) :
    let m := (a - b) / ((a * (2 * Y) + 1) * (b * (2 * Y) + 1))
    letI :
      DecidablePred (fun t : ℕ ↦ |larsenLogDifference a b (step * (t : ℝ) + offset) - c| < ε) :=
      Classical.decPred _
    ((I.filter (fun t : ℕ ↦ |larsenLogDifference a b (step * (t : ℝ) + offset) - c| < ε)).card :
        ℝ) ≤
      1 + 2 * ε / (m * step) := by
  classical
  let m := (a - b) / ((a * (2 * Y) + 1) * (b * (2 * Y) + 1))
  let h (t : ℕ) := step * (t : ℝ) + offset
  let J := I.filter (fun t : ℕ ↦ |larsenLogDifference a b (h t) - c| < ε)
  change (J.card : ℝ) ≤ 1 + 2 * ε / (m * step)
  have ha := hb.trans_lt hab
  have hm : 0 < m :=
    div_pos (sub_pos.mpr hab)
      (mul_pos (add_pos_of_nonneg_of_pos (mul_nonneg ha.le (mul_nonneg zero_le_two hY)) zero_lt_one)
        (add_pos_of_nonneg_of_pos (mul_nonneg hb (mul_nonneg zero_le_two hY)) zero_lt_one))
  have hms := mul_pos hm hstep
  apply larsen_count_of_diameter J (div_nonneg (mul_nonneg zero_le_two hε) hms.le)
  intro lo hlo hi hhi hlh
  obtain ⟨hlI, hlb⟩ := Finset.mem_filter.mp hlo
  obtain ⟨hhI, hhb⟩ := Finset.mem_filter.mp hhi
  have horder : h lo ≤ h hi :=
    add_le_add (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hlh) hstep.le) le_rfl
  have hspread := larsen_log_difference_slope hb hab hY (hI lo hlI).1 horder (hI hi hhI).2
  have he : m * (h hi - h lo) = (m * step) * ((hi : ℝ) - (lo : ℝ)) := by
    dsimp only [h]
    ring
  rw [he] at hspread
  apply (le_div_iff₀ hms).2
  have hl := (abs_lt.mp hlb).1
  have hh := (abs_lt.mp hhb).2
  linarith only [hspread, hl, hh]

/-- Two simultaneous resonances with the same integer modes force their
frequencies close. The parallel approximation enters only through the
product of its error radius and the frequency bound. -/
private theorem larsen_parallel_frequency_gap {x₁ x₂ y₁ y₂ ω₁ ω₂ α W δ ε : ℝ} {j k : ℤ} (hα : 0 < α)
    (hω₁ : |ω₁| ≤ W) (hω₂ : |ω₂| ≤ W) (hp₁ : |x₁ - y₁ - α| ≤ δ) (hp₂ : |x₂ - y₂ - α| ≤ δ)
    (hx₁ : |ω₁ * x₁ - (j : ℝ)| ≤ ε) (hy₁ : |ω₁ * y₁ - (k : ℝ)| ≤ ε) (hx₂ : |ω₂ * x₂ - (j : ℝ)| ≤ ε)
    (hy₂ : |ω₂ * y₂ - (k : ℝ)| ≤ ε) : |ω₁ - ω₂| ≤ 2 * (2 * ε + W * δ) / α := by
  have hnear {x y ω : ℝ} (hω : |ω| ≤ W) (hp : |x - y - α| ≤ δ) (hx : |ω * x - (j : ℝ)| ≤ ε)
    (hy : |ω * y - (k : ℝ)| ≤ ε) : |ω * α - ((j : ℝ) - k)| ≤ 2 * ε + W * δ := by
    have hd : |(ω * x - (j : ℝ)) - (ω * y - (k : ℝ))| ≤ 2 * ε :=
      (abs_sub _ _).trans ((add_le_add hx hy).trans_eq (two_mul ε).symm)
    have hm : |ω * (x - y - α)| ≤ W * δ := by
      rw [abs_mul]
      exact mul_le_mul hω hp (abs_nonneg _) ((abs_nonneg _).trans hω)
    rw [show ω * α - ((j : ℝ) - k) = ((ω * x - (j : ℝ)) - (ω * y - (k : ℝ))) - ω * (x - y - α) by
        ring]
    exact (abs_sub _ _).trans (add_le_add hd hm)
  have h :=
    (abs_sub (ω₁ * α - ((j : ℝ) - k)) (ω₂ * α - ((j : ℝ) - k))).trans
      (add_le_add (hnear hω₁ hp₁ hx₁ hy₁) (hnear hω₂ hp₂ hx₂ hy₂))
  rw [show ω₁ * α - ((j : ℝ) - k) - (ω₂ * α - ((j : ℝ) - k)) = (ω₁ - ω₂) * α by ring, abs_mul,
    abs_of_pos hα, ← two_mul] at h
  exact (le_div_iff₀ hα).mpr h

/-- For fixed nonzero first mode and fixed second mode, even if the
frequencies vary, the first logarithm lies in a narrow window. Multiplying
the diameter by the magnitude of the nonzero mode exhibits the harmonic
factor used when summing over modes in Larsen's nonconcentration argument. -/
theorem larsen_same_modes_diameter {x₁ x₂ y₁ y₂ ω₁ ω₂ A α W δ ε : ℝ} {j k : ℤ} (hj : j ≠ 0)
    (hα : 0 < α) (hε : ε ≤ 1 / 2) (hx₁A : |x₁| ≤ A) (hx₂A : |x₂| ≤ A) (hω₁ : |ω₁| ≤ W)
    (hω₂ : |ω₂| ≤ W) (hp₁ : |x₁ - y₁ - α| ≤ δ) (hp₂ : |x₂ - y₂ - α| ≤ δ)
    (hx₁ : |ω₁ * x₁ - (j : ℝ)| ≤ ε) (hy₁ : |ω₁ * y₁ - (k : ℝ)| ≤ ε) (hx₂ : |ω₂ * x₂ - (j : ℝ)| ≤ ε)
    (hy₂ : |ω₂ * y₂ - (k : ℝ)| ≤ ε) :
    |(j : ℝ)| * |x₁ - x₂| ≤ 2 * A * (2 * ε + (2 * (2 * ε + W * δ) / α) * A) := by
  have hfreq := larsen_parallel_frequency_gap hα hω₁ hω₂ hp₁ hp₂ hx₁ hy₁ hx₂ hy₂
  have hA : 0 ≤ A := (abs_nonneg x₁).trans hx₁A
  have hdiff : |ω₁| * |x₁ - x₂| ≤ 2 * ε + (2 * (2 * ε + W * δ) / α) * A := by
    rw [← abs_mul,
      show ω₁ * (x₁ - x₂) = ((ω₁ * x₁ - (j : ℝ)) - (ω₂ * x₂ - (j : ℝ))) - (ω₁ - ω₂) * x₂ by ring]
    refine
      (abs_sub _ _).trans
        (add_le_add ((abs_sub _ _).trans ((add_le_add hx₁ hx₂).trans_eq (two_mul ε).symm)) ?_)
    rw [abs_mul]
    exact mul_le_mul hfreq hx₂A (abs_nonneg _) ((abs_nonneg _).trans hfreq)
  have hj₁ : 1 ≤ |(j : ℝ)| := by
    rw [← Int.cast_abs, ← Int.cast_one, Int.cast_le]
    exact Int.add_one_le_iff.mpr (abs_pos.mpr hj)
  have hjω : |(j : ℝ)| ≤ 2 * A * |ω₁| := by
    have ht := (abs_sub_le (j : ℝ) (ω₁ * x₁) 0)
    rw [sub_zero, sub_zero, abs_sub_comm (j : ℝ), abs_mul] at ht
    have hh := mul_le_mul_of_nonneg_left hx₁A (abs_nonneg ω₁)
    nlinarith only [ht, hh, hj₁, hε, hx₁]
  calc
    _ ≤ (2 * A * |ω₁|) * |x₁ - x₂| := mul_le_mul_of_nonneg_right hjω (abs_nonneg _)
    _ = (2 * A) * (|ω₁| * |x₁ - x₂|) := mul_assoc _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hdiff (mul_nonneg zero_le_two hA)

/-- Count the parameters admitting a simultaneous resonance at fixed integer
modes when the frequency is allowed to vary. The progression's lower
logarithmic slope converts the diameter bound into a count with a factor
`1 / |j|`, ready for summation over the first mode. -/
theorem larsen_same_modes_card (I : Finset ℕ) {a b Y step offset W ε A : ℝ} {j k : ℤ} (hj : j ≠ 0)
    (hb : 1 ≤ b) (hab : b < a) (hY : 0 < Y) (hstep : 0 < step) (hW : 0 ≤ W) (hε₀ : 0 ≤ ε)
    (hε : ε ≤ 1 / 2) (hA : 0 ≤ A) (hI : ∀ t ∈ I, step * (t : ℝ) + offset ∈ Set.Icc Y (2 * Y))
    (hval : ∀ t ∈ I, |Real.log (a * (step * (t : ℝ) + offset) + 1)| ≤ A) :
    let h (t : ℕ) := step * (t : ℝ) + offset
    let bad (t : ℕ) :=
      ∃ ω : ℝ,
        |ω| ≤ W ∧
          |ω * Real.log (a * h t + 1) - (j : ℝ)| ≤ ε ∧ |ω * Real.log (b * h t + 1) - (k : ℝ)| ≤ ε
    letI : DecidablePred bad := Classical.decPred _
    ((I.filter bad).card : ℝ) ≤
      1 +
        (2 * A * (2 * ε + (2 * (2 * ε + W * Y⁻¹) / Real.log (a / b)) * A)) /
          ((a / (a * (2 * Y) + 1)) * step * |(j : ℝ)|) := by
  classical
  let h (t : ℕ) := step * (t : ℝ) + offset
  let B :=
    (2 * A * (2 * ε + (2 * (2 * ε + W * Y⁻¹) / Real.log (a / b)) * A)) /
      ((a / (a * (2 * Y) + 1)) * step * |(j : ℝ)|)
  have hb₀ := zero_lt_one.trans_le hb
  have ha := hb₀.trans hab
  have hα : 0 < Real.log (a / b) := Real.log_pos ((one_lt_div hb₀).2 hab)
  have hden : 0 < (a / (a * (2 * Y) + 1)) * step * |(j : ℝ)| :=
    mul_pos
      (mul_pos
        (div_pos ha
          (add_pos_of_nonneg_of_pos (mul_nonneg ha.le (mul_nonneg zero_le_two hY.le)) zero_lt_one))
        hstep)
      (abs_pos.mpr (Int.cast_ne_zero.mpr hj))
  have hB : 0 ≤ B :=
    div_nonneg
      (mul_nonneg (mul_nonneg zero_le_two hA)
        (add_nonneg (mul_nonneg zero_le_two hε₀)
          (mul_nonneg
            (div_nonneg
              (mul_nonneg zero_le_two
                (add_nonneg (mul_nonneg zero_le_two hε₀) (mul_nonneg hW (inv_nonneg.mpr hY.le))))
              hα.le)
            hA)))
      hden.le
  apply larsen_count_of_diameter _ hB
  intro x hx y hy hxy
  obtain ⟨hxI, wx, hwx, hxp, hxq⟩ := Finset.mem_filter.mp hx
  obtain ⟨hyI, wy, hwy, hyp, hyq⟩ := Finset.mem_filter.mp hy
  have hparallel (t : ℕ) (ht : t ∈ I) :
    |Real.log (a * h t + 1) - Real.log (b * h t + 1) - Real.log (a / b)| ≤ Y⁻¹ :=
    larsen_log_ratio_error (hb.trans hab.le) hb hY (hI t ht).1
  have hdiam :=
    larsen_same_modes_diameter hj hα hε (hval y hyI) (hval x hxI) hwy hwx (hparallel y hyI)
      (hparallel x hxI) hyp hyq hxp hxq
  have horder : h x ≤ h y :=
    add_le_add (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hxy) hstep.le) le_rfl
  have hs :=
    larsen_log_difference_slope (a := a) (b := 0) (le_refl 0) ha hY.le (hI x hxI).1 horder
      (hI y hyI).2
  simp only [sub_zero, zero_mul, zero_add, mul_one, larsenLogDifference, Real.log_one] at hs
  apply (le_div_iff₀ hden).mpr
  calc
    _ = |(j : ℝ)| * ((a / (a * (2 * Y) + 1)) * (h y - h x)) := by
      dsimp only [h]
      ring
    _ ≤ |(j : ℝ)| * |Real.log (a * h y + 1) - Real.log (a * h x + 1)| :=
      mul_le_mul_of_nonneg_left (hs.trans (le_abs_self _)) (abs_nonneg _)
    _ ≤ _ := hdiam

/-- On a bounded frequency band the integer mode of a logarithmic value
lies in a finite interval. -/
private theorem larsen_mode_mem {ω z W A ε : ℝ} {j : ℤ} {K : ℕ} (hω : |ω| ≤ W) (hz : |z| ≤ A)
    (he : |ω * z - (j : ℝ)| ≤ ε) (hK : W * A + ε ≤ K) : j ∈ Finset.Icc (-(K : ℤ)) (K : ℤ) := by
  have h := abs_sub_le (j : ℝ) (ω * z) 0
  rw [sub_zero, sub_zero, abs_sub_comm (j : ℝ), abs_mul] at h
  have hm := mul_le_mul hω hz (abs_nonneg _) ((abs_nonneg _).trans hω)
  have hj : |(j : ℝ)| ≤ K := by linarith only [h, hm, he, hK]
  obtain ⟨hl, hh⟩ := abs_le.mp hj
  exact Finset.mem_Icc.mpr ⟨by exact_mod_cast hl, by exact_mod_cast hh⟩

/-- Uniformly over the whole frequency band, bad parameters are covered by
finitely many nonzero mode pairs. Summing their bounds retains the harmonic
weight in the first mode. -/
theorem larsen_resonant_parameter_count (I : Finset ℕ) (K : ℕ) {a b Y step offset W ε A : ℝ}
    (hb : 1 ≤ b) (hab : b < a) (hY : 0 < Y) (hstep : 0 < step) (hW : 0 ≤ W) (hε₀ : 0 ≤ ε)
    (hε : ε ≤ 1 / 2) (hA : 0 ≤ A) (hK : W * A + ε ≤ K)
    (hI : ∀ t ∈ I, step * (t : ℝ) + offset ∈ Set.Icc Y (2 * Y))
    (hval :
      ∀ t ∈ I,
        |Real.log (a * (step * (t : ℝ) + offset) + 1)| ≤ A ∧
          |Real.log (b * (step * (t : ℝ) + offset) + 1)| ≤ A) :
    let h (t : ℕ) := step * (t : ℝ) + offset
    let bad (t : ℕ) :=
      ∃ ω : ℝ,
        ∃ j k : ℤ,
          |ω| ≤ W ∧
            j ≠ 0 ∧
            k ≠ 0 ∧
            |ω * Real.log (a * h t + 1) - (j : ℝ)| ≤ ε ∧ |ω * Real.log (b * h t + 1) - (k : ℝ)| ≤ ε
    letI : DecidablePred bad := Classical.decPred _
    let T := (Finset.Icc (-(K : ℤ)) (K : ℤ)).erase 0
    ((I.filter bad).card : ℝ) ≤
      ∑ j ∈ T,
        ∑ _k ∈ T,
          (1 +
            (2 * A * (2 * ε + (2 * (2 * ε + W * Y⁻¹) / Real.log (a / b)) * A)) /
              ((a / (a * (2 * Y) + 1)) * step * |(j : ℝ)|)) := by
  classical
  let h (t : ℕ) := step * (t : ℝ) + offset
  let T := (Finset.Icc (-(K : ℤ)) (K : ℤ)).erase 0
  let B₀ (j k : ℤ) :=
    I.filter
      (fun t ↦
        ∃ ω : ℝ,
          |ω| ≤ W ∧
            |ω * Real.log (a * h t + 1) - (j : ℝ)| ≤ ε ∧ |ω * Real.log (b * h t + 1) - (k : ℝ)| ≤ ε)
  let B (jk : ℤ × ℤ) := B₀ jk.1 jk.2
  have hterm (jk : ℤ × ℤ) (hj : jk ∈ T ×ˢ T) :
    ((B jk).card : ℝ) ≤
      1 +
        (2 * A * (2 * ε + (2 * (2 * ε + W * Y⁻¹) / Real.log (a / b)) * A)) /
          ((a / (a * (2 * Y) + 1)) * step * |(jk.1 : ℝ)|) :=
    larsen_same_modes_card I (Finset.mem_erase.mp (Finset.mem_product.mp hj).1).1 hb hab hY hstep hW
      hε₀ hε hA hI (fun t ht ↦ (hval t ht).1)
  dsimp only
  rw [← Finset.sum_product']
  refine (Nat.cast_le.mpr (Finset.card_le_card (t := (T ×ˢ T).biUnion B) ?_)).trans ?_
  · intro t ht
    obtain ⟨htI, ω, j, k, hω, hj, hk, hx, hy⟩ := Finset.mem_filter.mp ht
    have hjT : j ∈ T := Finset.mem_erase.mpr ⟨hj, larsen_mode_mem hω (hval t htI).1 hx hK⟩
    have hkT : k ∈ T := Finset.mem_erase.mpr ⟨hk, larsen_mode_mem hω (hval t htI).2 hy hK⟩
    exact
      Finset.mem_biUnion.mpr
        ⟨(j, k), Finset.mem_product.mpr ⟨hjT, hkT⟩, Finset.mem_filter.mpr ⟨htI, ω, hω, hx, hy⟩⟩
  · have hc : (((T ×ˢ T).biUnion B).card : ℝ) ≤ ((∑ jk ∈ T ×ˢ T, (B jk).card : ℕ) : ℝ) :=
      Nat.cast_le.mpr (Finset.card_biUnion_le (s := T ×ˢ T) (t := B))
    rw [Nat.cast_sum] at hc
    exact hc.trans (Finset.sum_le_sum hterm)

/-- Positive magnitudes and their two signs enumerate the nonzero bounded
integer modes. This identifies the count and sums of even weights at once. -/
private theorem larsen_signed_mode_sum (K : ℕ) (F : ℕ → ℝ) :
    (∑ j ∈ (Finset.Icc (-(K : ℤ)) (K : ℤ)).erase 0, F j.natAbs) =
      2 * ∑ i ∈ Finset.Icc 1 K, F i := by
  let sign (x : ℕ × Bool) : ℤ := if x.2 then (x.1 : ℤ) else -(x.1 : ℤ)
  have hsign (x : ℕ × Bool) : (sign x).natAbs = x.1 := by
    rcases x with ⟨i, b⟩
    cases b <;>
      simp only [sign, Bool.false_eq_true, ite_false, ite_true, Int.natAbs_neg, Int.natAbs_natCast]
  have hp :
    (∑ x ∈ Finset.Icc 1 K ×ˢ (Finset.univ : Finset Bool), F x.1) =
      ∑ j ∈ (Finset.Icc (-(K : ℤ)) (K : ℤ)).erase 0, F j.natAbs := by
    refine Finset.sum_bij (fun x _ ↦ sign x) ?_ ?_ ?_ ?_
    · rintro ⟨i, b⟩ h
      obtain ⟨hi, hK⟩ := Finset.mem_Icc.mp (Finset.mem_product.mp h).1
      have hi' : (0 : ℤ) < i := Int.natCast_pos.mpr hi
      have hK' : (i : ℤ) ≤ K := by exact_mod_cast hK
      have hk₀ : (0 : ℤ) ≤ K := Int.natCast_nonneg _
      apply Finset.mem_erase.mpr
      cases b
      · exact
          ⟨(neg_lt_zero.mpr hi').ne,
            Finset.mem_Icc.mpr ⟨neg_le_neg hK', (neg_nonpos.mpr hi'.le).trans hk₀⟩⟩
      · exact ⟨hi'.ne', Finset.mem_Icc.mpr ⟨(neg_nonpos.mpr hk₀).trans hi'.le, hK'⟩⟩
    · rintro ⟨i, b⟩ hi ⟨j, c⟩ hj h
      have hij := (hsign (i, b)).symm.trans ((congrArg Int.natAbs h).trans (hsign (j, c)))
      change i = j at hij
      subst j
      have hpos : (0 : ℤ) < i :=
        Int.natCast_pos.mpr ((Finset.mem_Icc.mp (Finset.mem_product.mp hi).1).1)
      cases b <;> cases c
      · rfl
      · change -(i : ℤ) = i at h
        exact (hpos.not_gt (h ▸ neg_lt_zero.mpr hpos)).elim
      · change (i : ℤ) = -(i : ℤ) at h
        exact (hpos.not_gt (h.symm ▸ neg_lt_zero.mpr hpos)).elim
      · rfl
    · intro j hj
      obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hj
      have ha : (j.natAbs : ℤ) ≤ K := by
        rw [Int.natCast_natAbs]; exact abs_le.mpr (Finset.mem_Icc.mp hm)
      have hp₀ : 0 < j.natAbs := Int.natAbs_pos.mpr hne
      have hjK : j.natAbs ≤ K := by exact_mod_cast ha
      have ht : ∀ b : Bool, (j.natAbs, b) ∈ Finset.Icc 1 K ×ˢ (Finset.univ : Finset Bool) := fun b ↦
        Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hp₀, hjK⟩, Finset.mem_univ b⟩
      rcases le_or_gt 0 j with hj₀ | hj₀
      · refine ⟨(j.natAbs, true), ht true, ?_⟩
        change (j.natAbs : ℤ) = j
        rw [Int.natCast_natAbs, abs_of_nonneg hj₀]
      · refine ⟨(j.natAbs, false), ht false, ?_⟩
        change -(j.natAbs : ℤ) = j
        rw [Int.natCast_natAbs, abs_of_neg hj₀, neg_neg]
    · exact fun x _ ↦ congrArg F (hsign x).symm
  rw [← hp, Finset.sum_product]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul, Nat.cast_ofNat,
    Finset.mul_sum]

/-- Sum the one-mode counts using the exact number of signed modes and
the harmonic upper bound. The logarithmic factor replaces the mode sum. -/
theorem larsen_mode_budget (K : ℕ) {C : ℝ} (hC : 0 ≤ C) :
    (∑ j ∈ (Finset.Icc (-(K : ℤ)) (K : ℤ)).erase 0,
        ∑ _k ∈ (Finset.Icc (-(K : ℤ)) (K : ℤ)).erase 0, (1 + C / |(j : ℝ)|)) ≤
      (2 * (K : ℝ)) * (2 * K + 2 * C * (1 + Real.log K)) := by
  let T := (Finset.Icc (-(K : ℤ)) (K : ℤ)).erase 0
  have hn : (T.card : ℝ) = 2 * K := by
    have h := larsen_signed_mode_sum K (fun _ ↦ 1)
    simpa only [T, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc, Nat.add_sub_cancel,
      Nat.cast_ofNat] using h
  have hh : (∑ j ∈ T, |(j : ℝ)|⁻¹) ≤ 2 * (1 + Real.log K) := by
    have he : (∑ j ∈ T, |(j : ℝ)|⁻¹) = 2 * (harmonic K : ℝ) := by
      have h := larsen_signed_mode_sum K (fun i ↦ (i : ℝ)⁻¹)
      have hcast (j : ℤ) : (j.natAbs : ℝ) = |(j : ℝ)| := by
        rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
      simpa only [T, hcast, harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using
        h
    rw [he]
    exact mul_le_mul_of_nonneg_left (harmonic_le_one_add_log K) zero_le_two
  change (∑ j ∈ T, ∑ _k ∈ T, (1 + C / |(j : ℝ)|)) ≤ _
  simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, hn, div_eq_mul_inv,
    Finset.sum_add_distrib, mul_one]
  exact
    mul_le_mul_of_nonneg_left
      (add_le_add le_rfl
        (by simpa only [mul_assoc, mul_left_comm C] using mul_le_mul_of_nonneg_left hh hC))
      (mul_nonneg zero_le_two (Nat.cast_nonneg _))

/-- The two logarithms at parameter `t` simultaneously approach nonzero integer
modes at a frequency in the band of radius `W` and with tolerance `ε`. -/
def LarsenResonant (a b step offset W ε : ℝ) (t : ℕ) : Prop :=
  let h := step * (t : ℝ) + offset
  ∃ (ω : ℝ) (j k : ℤ),
    |ω| ≤ W ∧
      j ≠ 0 ∧
      k ≠ 0 ∧ |ω * Real.log (a * h + 1) - (j : ℝ)| ≤ ε ∧ |ω * Real.log (b * h + 1) - (k : ℝ)| ≤ ε

/-- The logarithmic upper bound on the number of resonant parameters for a
pair with slopes `a, b`, mesh size `step`, and parameters in `[Y, 2Y]`. -/
noncomputable def larsenPairBudget (K : ℕ) (a b Y step W ε A : ℝ) : ℝ :=
  let C :=
    (2 * A * (2 * ε + (2 * (2 * ε + W * Y⁻¹) / Real.log (a / b)) * A)) /
      ((a / (a * (2 * Y) + 1)) * step)
  (2 * (K : ℝ)) * (2 * K + 2 * C * (1 + Real.log K))

/-- Bound the cost of a resonant pair while retaining the logarithmic
dependence on the mode cutoff `K`. Only the logarithm and reciprocal
spacing of the progression values are bounded by the parameter `P`. -/
theorem larsen_pair_budget_log_modes (K : ℕ) {a b Y step W ε A P E : ℝ} (hb : 1 ≤ b) (hab : b < a)
    (hY : 1 ≤ Y) (hstep : 0 < step) (hW : 0 ≤ W) (hε : 0 ≤ ε) (hA : 0 ≤ A) (hP : 1 ≤ P)
    (hAP : A ≤ P) (hgap : (Real.log (a / b))⁻¹ ≤ P) (hwidth : 2 * ε + W * Y⁻¹ ≤ E) :
    larsenPairBudget K a b Y step W ε A ≤
      4 * (K : ℝ) ^ 2 + 72 * (Y / step) * P ^ 3 * ((K : ℝ) * (1 + Real.log K)) * E := by
  have hY₀ := zero_lt_one.trans_le hY
  have ha := hb.trans hab.le
  have ha₀ := zero_lt_one.trans_le ha
  have hb₀ := zero_lt_one.trans_le hb
  have hlog := Real.log_pos ((one_lt_div hb₀).mpr hab)
  have hP₀ := zero_le_one.trans hP
  have hw₀ := add_nonneg (mul_nonneg zero_le_two hε) (mul_nonneg hW (inv_nonneg.mpr hY₀.le))
  have hE := hw₀.trans hwidth
  have hεE := (le_add_of_nonneg_right (mul_nonneg hW (inv_nonneg.mpr hY₀.le))).trans hwidth
  have hratio : 1 / (3 * Y) ≤ a / (a * (2 * Y) + 1) := by
    have hd := add_pos (mul_pos ha₀ (mul_pos zero_lt_two hY₀)) zero_lt_one
    apply (div_le_div_iff₀ (mul_pos (by norm_num only) hY₀) hd).mpr
    have hh := mul_le_mul_of_nonneg_left hY ha₀.le
    nlinarith only [hh, ha]
  have hden : step / (3 * Y) ≤ (a / (a * (2 * Y) + 1)) * step := by
    simpa only [div_mul_eq_mul_div, one_mul] using mul_le_mul_of_nonneg_right hratio hstep.le
  have hdiv : 2 * (2 * ε + W * Y⁻¹) / Real.log (a / b) ≤ 2 * E * P := by
    rw [div_eq_mul_inv]
    exact
      mul_le_mul (mul_le_mul_of_nonneg_left hwidth zero_le_two) hgap (inv_nonneg.mpr hlog.le)
        (mul_nonneg zero_le_two hE)
  have hterm := mul_le_mul hdiv hAP hA (mul_nonneg (mul_nonneg zero_le_two hE) hP₀)
  have hP2 : 1 ≤ P ^ 2 := one_le_pow₀ hP
  have hEP : E ≤ E * P ^ 2 := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hP2 hE
  have hinner : 2 * ε + (2 * (2 * ε + W * Y⁻¹) / Real.log (a / b)) * A ≤ 3 * E * P ^ 2 := by
    nlinarith only [hεE, hterm, hEP]
  have hinner₀ : 0 ≤ 2 * ε + (2 * (2 * ε + W * Y⁻¹) / Real.log (a / b)) * A :=
    add_nonneg (mul_nonneg zero_le_two hε)
      (mul_nonneg (div_nonneg (mul_nonneg zero_le_two hw₀) hlog.le) hA)
  have hC :
    (2 * A * (2 * ε + (2 * (2 * ε + W * Y⁻¹) / Real.log (a / b)) * A)) /
        ((a / (a * (2 * Y) + 1)) * step) ≤
      18 * (Y / step) * P ^ 3 * E := by
    have htop :=
      mul_le_mul (mul_le_mul_of_nonneg_left hAP zero_le_two) hinner hinner₀
        (mul_nonneg zero_le_two hP₀)
    have hpos := div_pos hstep (mul_pos (by norm_num only : (0 : ℝ) < 3) hY₀)
    refine
      (div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg zero_le_two hA) hinner₀) hpos hden).trans
        ((div_le_div_of_nonneg_right htop hpos.le).trans_eq ?_)
    rw [div_div_eq_mul_div]
    ring
  have hlogK : 0 ≤ 1 + Real.log (K : ℝ) :=
    (Real.log_natCast_nonneg K).trans (le_add_of_nonneg_left zero_le_one)
  dsimp only [larsenPairBudget]
  calc
    _ ≤ (2 * (K : ℝ)) * (2 * K + 2 * (18 * (Y / step) * P ^ 3 * E) * (1 + Real.log K)) :=
      mul_le_mul_of_nonneg_left
        (add_le_add le_rfl
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC zero_le_two) hlogK))
        (mul_nonneg zero_le_two (Nat.cast_nonneg K))
    _ = _ := by ring

/-- If the mesh spans a scale `Y` and all mode, ordinate and reciprocal
spacing bounds are at most `P`, the pair budget has a polynomial term
and a term proportional to the width of the resonance windows. -/
theorem larsen_pair_budget_uniform (K : ℕ) {a b Y step W ε A P E : ℝ} (hb : 1 ≤ b) (hab : b < a)
    (hY : 1 ≤ Y) (hstep : 0 < step) (hW : 0 ≤ W) (hε : 0 ≤ ε) (hA : 0 ≤ A) (hP : 1 ≤ P)
    (hAP : A ≤ P) (hKP : (K : ℝ) ≤ P) (hgap : (Real.log (a / b))⁻¹ ≤ P)
    (hwidth : 2 * ε + W * Y⁻¹ ≤ E) :
    larsenPairBudget K a b Y step W ε A ≤ 4 * P ^ 2 + 72 * (Y / step) * P ^ 5 * E := by
  have hP₀ := zero_le_one.trans hP
  have hK₀ : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hE :=
    (add_nonneg (mul_nonneg zero_le_two hε)
          (mul_nonneg hW (inv_nonneg.mpr (zero_le_one.trans hY)))).trans
      hwidth
  have hlogK : 1 + Real.log (K : ℝ) ≤ P := by
    by_cases hK : K = 0
    · subst K
      simpa only [Nat.cast_zero, Real.log_zero, add_zero] using hP
    · have hK₁ : (1 : ℝ) ≤ K := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hK
      have hlog := Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hK₁)
      linarith only [hlog, hKP]
  have hcoeff : 0 ≤ 72 * (Y / step) * P ^ 3 :=
    mul_nonneg (mul_nonneg (by norm_num only) (div_nonneg (zero_le_one.trans hY) hstep.le))
      (pow_nonneg hP₀ _)
  have hproduct : (K : ℝ) * (1 + Real.log K) ≤ P ^ 2 := by
    rw [pow_two]
    exact mul_le_mul hKP hlogK (add_nonneg zero_le_one (Real.log_natCast_nonneg K)) hP₀
  calc
    _ ≤ 4 * (K : ℝ) ^ 2 + 72 * (Y / step) * P ^ 3 * ((K : ℝ) * (1 + Real.log K)) * E :=
      larsen_pair_budget_log_modes K hb hab hY hstep hW hε hA hP hAP hgap hwidth
    _ ≤ 4 * P ^ 2 + 72 * (Y / step) * P ^ 3 * P ^ 2 * E :=
      add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hK₀ hKP _) (by norm_num only))
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hproduct hcoeff) hE)
    _ = _ := by ring

/-- Bound the number of parameters resonant for one progression pair by an
explicit logarithmic expression, uniformly over the given frequency band. -/
theorem larsen_resonant_parameter_log_bound (I : Finset ℕ) (K : ℕ) {a b Y step offset W ε A : ℝ}
    (hb : 1 ≤ b) (hab : b < a) (hY : 0 < Y) (hstep : 0 < step) (hW : 0 ≤ W) (hε₀ : 0 ≤ ε)
    (hε : ε ≤ 1 / 2) (hA : 0 ≤ A) (hK : W * A + ε ≤ K)
    (hI : ∀ t ∈ I, step * (t : ℝ) + offset ∈ Set.Icc Y (2 * Y))
    (hval :
      ∀ t ∈ I,
        |Real.log (a * (step * (t : ℝ) + offset) + 1)| ≤ A ∧
          |Real.log (b * (step * (t : ℝ) + offset) + 1)| ≤ A) :
    letI : DecidablePred (LarsenResonant a b step offset W ε) := Classical.decPred _
    ((I.filter (LarsenResonant a b step offset W ε)).card : ℝ) ≤
      larsenPairBudget K a b Y step W ε A := by
  dsimp only [larsenPairBudget]
  have hb₀ : 0 < b := zero_lt_one.trans_le hb
  have ha := hb₀.trans hab
  have hlog := Real.log_pos ((one_lt_div hb₀).mpr hab)
  have hwidth := add_nonneg (mul_nonneg zero_le_two hε₀) (mul_nonneg hW (inv_nonneg.mpr hY.le))
  have hinner :=
    add_nonneg (mul_nonneg zero_le_two hε₀)
      (mul_nonneg (div_nonneg (mul_nonneg zero_le_two hwidth) hlog.le) hA)
  have hscale := add_pos (mul_pos ha (mul_pos zero_lt_two hY)) zero_lt_one
  have hden := mul_pos (div_pos ha hscale) hstep
  have hC := div_nonneg (mul_nonneg (mul_nonneg zero_le_two hA) hinner) hden.le
  have hcount := larsen_resonant_parameter_count I K hb hab hY hstep hW hε₀ hε hA hK hI hval
  refine hcount.trans ?_
  simpa only [div_div] using larsen_mode_budget K hC

/-- Removing parameters that belong to any forbidden set costs at most the sum
of the individual real-valued budgets, even if the forbidden sets overlap. -/
theorem larsen_clean_parameter_supply {ι : Type*} (I : Finset ℕ) (pairs : Finset ι)
    (bad : ι → Finset ℕ) (budget : ι → ℝ) {target : ℝ}
    (hbad : ∀ p ∈ pairs, ((bad p).card : ℝ) ≤ budget p)
    (hsupply : target + ∑ p ∈ pairs, budget p ≤ (I.card : ℝ)) :
    target ≤ (((I \ pairs.biUnion bad).card : ℕ) : ℝ) := by
  have hcard :
    ((I : Finset ℕ).card : ℝ) ≤
      ((I \ pairs.biUnion bad).card : ℝ) + ((pairs.biUnion bad).card : ℝ) := by
    rw [← Nat.cast_add]
    exact Nat.cast_le.mpr Finset.card_le_card_sdiff_add_card
  have hunion : ((pairs.biUnion bad).card : ℝ) ≤ ∑ p ∈ pairs, ((bad p).card : ℝ) := by
    rw [← Nat.cast_sum]
    exact Nat.cast_le.mpr Finset.card_biUnion_le
  exact
    (add_le_add_iff_right _).mp
      (hsupply.trans (hcard.trans (add_le_add le_rfl (hunion.trans (Finset.sum_le_sum hbad)))))

/-- If the initial parameter set covers the sum of the pair budgets plus
`target`, at least `target` parameters avoid resonance for every pair. The
initial set can already be restricted to parameters supplying primes. -/
theorem larsen_nonresonant_supply {ι : Type*} (I : Finset ℕ) (pairs : Finset ι) (K : ℕ)
    (a b : ι → ℝ) {Y step offset W ε A target : ℝ} (hslopes : ∀ p ∈ pairs, 1 ≤ b p ∧ b p < a p)
    (hY : 0 < Y) (hstep : 0 < step) (hW : 0 ≤ W) (hε₀ : 0 ≤ ε) (hε : ε ≤ 1 / 2) (hA : 0 ≤ A)
    (hK : W * A + ε ≤ K) (hI : ∀ t ∈ I, step * (t : ℝ) + offset ∈ Set.Icc Y (2 * Y))
    (hval :
      ∀ p ∈ pairs,
        ∀ t ∈ I,
          |Real.log (a p * (step * (t : ℝ) + offset) + 1)| ≤ A ∧
            |Real.log (b p * (step * (t : ℝ) + offset) + 1)| ≤ A)
    (hsupply : target + ∑ p ∈ pairs, larsenPairBudget K (a p) (b p) Y step W ε A ≤ I.card) :
    let clean (t : ℕ) := ∀ p ∈ pairs, ¬LarsenResonant (a p) (b p) step offset W ε t
    letI : DecidablePred clean := Classical.decPred _
    target ≤ ((I.filter clean).card : ℝ) := by
  classical
  let bad (p : ι) := I.filter (LarsenResonant (a p) (b p) step offset W ε)
  have hbad (p : ι) (hp : p ∈ pairs) :
    ((bad p).card : ℝ) ≤ larsenPairBudget K (a p) (b p) Y step W ε A :=
    larsen_resonant_parameter_log_bound I K (hslopes p hp).1 (hslopes p hp).2 hY hstep hW hε₀ hε hA
      hK hI (hval p hp)
  refine
    (larsen_clean_parameter_supply I pairs bad _ hbad hsupply).trans
      (Nat.cast_le.mpr (Finset.card_le_card ?_))
  intro t ht
  obtain ⟨htI, htbad⟩ := Finset.mem_sdiff.mp ht
  let clean (t : ℕ) := ∀ p ∈ pairs, ¬LarsenResonant (a p) (b p) step offset W ε t
  exact
    (@Finset.mem_filter ℕ clean (Classical.decPred clean) I t).mpr
      ⟨htI, fun p hp hr ↦ htbad (Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_filter.mpr ⟨htI, hr⟩⟩)⟩

/-- A common polynomial bound on the slopes and mode count pays for all
pair exclusions at once. Any initial supply exceeding this cost by
`target` yields at least that many parameters clean for every pair. -/
theorem larsen_nonresonant_uniform {ι : Type*} (I : Finset ℕ) (pairs : Finset ι) (K : ℕ)
    (a b : ι → ℝ) {Y step offset W ε A P E target : ℝ} (hslopes : ∀ p ∈ pairs, 1 ≤ b p ∧ b p < a p)
    (hY : 1 ≤ Y) (hstep : 0 < step) (hW : 0 ≤ W) (hε₀ : 0 ≤ ε) (hε : ε ≤ 1 / 2) (hA : 0 ≤ A)
    (hK : W * A + ε ≤ K) (hP : 1 ≤ P) (hAP : A ≤ P) (hKP : (K : ℝ) ≤ P)
    (hgap : ∀ p ∈ pairs, (Real.log (a p / b p))⁻¹ ≤ P) (hwidth : 2 * ε + W * Y⁻¹ ≤ E)
    (hI : ∀ t ∈ I, step * (t : ℝ) + offset ∈ Set.Icc Y (2 * Y))
    (hval :
      ∀ p ∈ pairs,
        ∀ t ∈ I,
          |Real.log (a p * (step * (t : ℝ) + offset) + 1)| ≤ A ∧
            |Real.log (b p * (step * (t : ℝ) + offset) + 1)| ≤ A)
    (hsupply : target + (pairs.card : ℝ) * (4 * P ^ 2 + 72 * (Y / step) * P ^ 5 * E) ≤ I.card) :
    let clean (t : ℕ) := ∀ p ∈ pairs, ¬LarsenResonant (a p) (b p) step offset W ε t
    letI : DecidablePred clean := Classical.decPred _
    target ≤ ((I.filter clean).card : ℝ) := by
  refine
    larsen_nonresonant_supply I pairs K a b hslopes (zero_lt_one.trans_le hY) hstep hW hε₀ hε hA hK
      hI hval ?_
  have hsum :=
    Finset.sum_le_sum
      (fun p hp ↦
        larsen_pair_budget_uniform K (hslopes p hp).1 (hslopes p hp).2 hY hstep hW hε₀ hA hP hAP hKP
          (hgap p hp) hwidth)
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  exact (add_le_add le_rfl hsum).trans hsupply

/-- Any fixed power of the Larsen scale is eventually smaller than a
positive multiple of the exponential at scale `y / log y`. -/
private theorem larsen_pow_le_exp (d : ℕ) {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ) :
    ∀ᶠ y : ℝ in Filter.atTop, y ^ d ≤ δ * Real.exp (c * (y / Real.log y)) := by
  have h := (isLittleO_pow_exp_pos_mul_atTop (2 * d) (b := c / 2) (half_pos hc)).bound hδ
  filter_upwards [Real.tendsto_sqrt_atTop.eventually h, Filter.eventually_ge_atTop (2 : ℝ)] with y
    hy hy₂
  have hy₀ : 0 ≤ y := (by norm_num only : (0 : ℝ) ≤ 2).trans hy₂
  have hy₁ : 1 < y := (by norm_num only : (1 : ℝ) < 2).trans_le hy₂
  have hlog := Real.log_pos hy₁
  have hs := Real.sqrt_nonneg y
  have hlogS := Real.log_le_rpow_div hy₀ (half_pos (one_pos : (0 : ℝ) < 1))
  rw [← Real.sqrt_eq_rpow] at hlogS
  have hscale : Real.sqrt y / 2 ≤ y / Real.log y := by
    apply (le_div_iff₀ hlog).mpr
    have hm := mul_le_mul_of_nonneg_left hlogS (div_nonneg hs zero_le_two)
    have hsq := Real.sq_sqrt hy₀
    nlinarith only [hm, hsq]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hs _),
    abs_of_pos (Real.exp_pos _), pow_mul, Real.sq_sqrt hy₀] at hy
  refine hy.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hδ.le)
  have hm := mul_le_mul_of_nonneg_left hscale hc.le
  linarith only [hm]

/-- For a fixed number of pairs and fixed polynomial powers, the uniform
resonance cost eventually uses at most half the sieve supply. The mesh scale
`U` grows at least as fast as the exponential at `y / log y`, while
the combined window width `E` decays at least as fast as its reciprocal. -/
theorem larsen_resonance_absorption (N d M : ℕ) {c γ : ℝ} (hc : 0 < c) (hγ : 0 < γ) :
    ∀ᶠ y : ℝ in Filter.atTop,
      ∀ {U E : ℝ},
        Real.exp (c * (y / Real.log y)) ≤ U →
          E ≤ Real.exp (-(c * (y / Real.log y))) →
          γ * U / (2 * y ^ M) + (N : ℝ) * (4 * (y ^ d) ^ 2 + 72 * U * (y ^ d) ^ 5 * E) ≤
            γ * U / y ^ M := by
  let δ := γ / (152 * ((N : ℝ) + 1))
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hD : 0 < 152 * ((N : ℝ) + 1) :=
    mul_pos (by norm_num only) (add_pos_of_nonneg_of_pos hN one_pos)
  have hδ : 0 < δ := div_pos hγ hD
  have hcN : 76 * (N : ℝ) * δ ≤ γ / 2 := by
    dsimp only [δ]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hD).mpr
    nlinarith only [mul_nonneg hN hγ.le, hγ.le]
  filter_upwards [larsen_pow_le_exp (d * 2 + M) hc hδ, larsen_pow_le_exp (d * 5 + M) hc hδ,
    Filter.eventually_ge_atTop (2 : ℝ)] with y h₁ h₂ hy
  intro U E hU hE
  let z := c * (y / Real.log y)
  have hy₀ : 0 < y := (by norm_num only : (0 : ℝ) < 2).trans_le hy
  have hUM : 0 ≤ U := (Real.exp_pos _).le.trans hU
  have hM := pow_pos hy₀ M
  have hleft : (y ^ d) ^ 2 * y ^ M ≤ δ * U := by
    rw [← pow_mul, ← pow_add]
    exact h₁.trans (mul_le_mul_of_nonneg_left hU hδ.le)
  have hright : (y ^ d) ^ 5 * y ^ M * E ≤ δ := by
    rw [← pow_mul, ← pow_add]
    refine (mul_le_mul_of_nonneg_left hE (pow_nonneg hy₀.le _)).trans ?_
    change y ^ (d * 5 + M) * Real.exp (-z) ≤ δ
    calc
      _ ≤ (δ * Real.exp z) * Real.exp (-z) := mul_le_mul_of_nonneg_right h₂ (Real.exp_pos _).le
      _ = δ := by rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have hc' := mul_le_mul_of_nonneg_right hcN hUM
  have hleft' := mul_le_mul_of_nonneg_left hleft (mul_nonneg (by norm_num only : (0 : ℝ) ≤ 4) hN)
  have hright' :=
    mul_le_mul_of_nonneg_left hright
      (mul_nonneg (mul_nonneg (by norm_num only : (0 : ℝ) ≤ 72) hN) hUM)
  apply (le_div_iff₀ hM).mpr
  rw [add_mul]
  have hden : γ * U / (2 * y ^ M) * y ^ M = γ * U / 2 := by
    rw [div_mul_eq_div_div, div_mul_cancel₀ _ hM.ne']
  rw [hden]
  nlinarith only [hleft', hright', hc']

/-- A mode cutoff growing at rate `k` is compatible with the logarithmic
resonance budget if the width decays faster than `k` and the sieve length
grows faster than `2 * k`. Polynomial factors can then be absorbed into
the two positive rate gaps. -/
theorem larsen_log_modes_absorption (N d M : ℕ) {k u e γ : ℝ} (hk : 0 < k) (hu : 2 * k < u)
    (he : k < e) (hγ : 0 < γ) :
    ∀ᶠ y : ℝ in Filter.atTop,
      let z := y / Real.log y
      ∀ (K : ℕ) {U E : ℝ},
        0 ≤ E →
          (K : ℝ) ≤ Real.exp (k * z) →
          Real.exp (u * z) ≤ U →
          E ≤ Real.exp (-(e * z)) →
          γ * U / (2 * y ^ M) +
              (N : ℝ) *
                (4 * (K : ℝ) ^ 2 + 72 * U * (y ^ d) ^ 3 * ((K : ℝ) * (1 + Real.log K)) * E) ≤
            γ * U / y ^ M := by
  let δ₁ := γ / (16 * ((N : ℝ) + 1))
  let δ₂ := γ / (288 * ((N : ℝ) + 1) * (1 + k))
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hD₁ : 0 < 16 * ((N : ℝ) + 1) :=
    mul_pos (by norm_num only) (add_pos_of_nonneg_of_pos hN zero_lt_one)
  have hD₂ : 0 < 288 * ((N : ℝ) + 1) * (1 + k) :=
    mul_pos (mul_pos (by norm_num only) (add_pos_of_nonneg_of_pos hN zero_lt_one))
      (add_pos one_pos hk)
  have hδ₁ : 0 < δ₁ := div_pos hγ hD₁
  have hδ₂ : 0 < δ₂ := div_pos hγ hD₂
  filter_upwards [larsen_pow_le_exp M (sub_pos.mpr hu) hδ₁,
    larsen_pow_le_exp (d * 3 + M + 1) (sub_pos.mpr he) hδ₂,
    Filter.eventually_ge_atTop (max 2 (Real.exp 1))] with y h₁ h₂ hy
  intro z K U E hE₀ hK hU hE
  have hy₁ := one_le_two.trans ((le_max_left _ _).trans hy)
  have hy₀ := zero_lt_one.trans_le hy₁
  have hlog₁ : 1 ≤ Real.log y := by
    have h := Real.log_le_log (Real.exp_pos 1) ((le_max_right _ _).trans hy)
    rwa [Real.log_exp] at h
  have hlog₀ := zero_lt_one.trans_le hlog₁
  have hz₀ : 0 ≤ z := div_nonneg hy₀.le hlog₀.le
  have hzy : z ≤ y := (div_le_iff₀ hlog₀).mpr (le_mul_of_one_le_right hy₀.le hlog₁)
  have hUY := (Real.exp_pos _).le.trans hU
  have hY : 0 < y ^ M := pow_pos hy₀ _
  have hK₀ : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hKlog : 1 + Real.log (K : ℝ) ≤ (1 + k) * y := by
    have hlog : Real.log (K : ℝ) ≤ k * z := by
      by_cases h : K = 0
      · subst K
        simpa only [Nat.cast_zero, Real.log_zero] using mul_nonneg hk.le hz₀
      · exact
          (Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h)) hK).trans_eq (Real.log_exp _)
    have h := hlog.trans (mul_le_mul_of_nonneg_left hzy hk.le)
    nlinarith only [h, hy₁]
  have hquad : (K : ℝ) ^ 2 * y ^ M ≤ δ₁ * U := by
    have hK₂ : (K : ℝ) ^ 2 ≤ Real.exp ((2 * k) * z) := by
      refine (pow_le_pow_left₀ hK₀ hK _).trans_eq ?_
      rw [← Real.exp_natCast_mul, Nat.cast_ofNat, mul_assoc]
    calc
      _ ≤ Real.exp ((2 * k) * z) * (δ₁ * Real.exp ((u - 2 * k) * z)) :=
        mul_le_mul hK₂ h₁ hY.le (Real.exp_pos _).le
      _ = δ₁ * Real.exp (u * z) := by rw [mul_left_comm, ← Real.exp_add, ← add_mul, add_sub_cancel]
      _ ≤ _ := mul_le_mul_of_nonneg_left hU hδ₁.le
  have hlinear : (y ^ d) ^ 3 * ((K : ℝ) * (1 + Real.log K)) * E * y ^ M ≤ (1 + k) * δ₂ := by
    have hKlog' :=
      mul_le_mul hK hKlog (add_nonneg zero_le_one (Real.log_natCast_nonneg K)) (Real.exp_pos _).le
    have hpow : 0 ≤ (y ^ d) ^ 3 := pow_nonneg (pow_nonneg hy₀.le _) _
    have ht :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hKlog' hpow) hE₀) hY.le
    have hright : 0 ≤ (y ^ d) ^ 3 * (Real.exp (k * z) * ((1 + k) * y)) :=
      mul_nonneg hpow
        (mul_nonneg (Real.exp_pos _).le (mul_nonneg (add_nonneg zero_le_one hk.le) hy₀.le))
    have hwidth := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE hright) hY.le
    refine ht.trans (hwidth.trans ?_)
    calc
      _ = ((1 + k) * y ^ (d * 3 + M + 1)) * (Real.exp (k * z) * Real.exp (-(e * z))) := by
        rw [pow_add, pow_add, pow_mul, pow_one]
        ring
      _ = ((1 + k) * y ^ (d * 3 + M + 1)) * Real.exp (-((e - k) * z)) := by
        rw [← Real.exp_add]
        congr 2
        ring
      _ ≤ ((1 + k) * (δ₂ * Real.exp ((e - k) * z))) * Real.exp (-((e - k) * z)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₂ (add_nonneg zero_le_one hk.le))
          (Real.exp_pos _).le
      _ = _ := by
        rw [← mul_assoc (1 + k), mul_assoc ((1 + k) * δ₂), ← Real.exp_add, add_neg_cancel,
          Real.exp_zero, mul_one]
  have hN₁ : 4 * (N : ℝ) * δ₁ ≤ γ / 4 := by
    dsimp only [δ₁]
    rw [← mul_div_assoc, div_le_iff₀ hD₁]
    nlinarith only [hγ.le]
  have hN₂ : 72 * (N : ℝ) * ((1 + k) * δ₂) ≤ γ / 4 := by
    dsimp only [δ₂]
    rw [← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ hD₂]
    nlinarith only [mul_nonneg hγ.le (add_nonneg zero_le_one hk.le)]
  have hpart₁ := mul_le_mul_of_nonneg_left hquad (mul_nonneg (by norm_num only : (0 : ℝ) ≤ 4) hN)
  have hpart₂ :=
    mul_le_mul_of_nonneg_left hlinear
      (mul_nonneg (mul_nonneg (by norm_num only : (0 : ℝ) ≤ 72) hN) hUY)
  have hh₁ := mul_le_mul_of_nonneg_right hN₁ hUY
  have hh₂ := mul_le_mul_of_nonneg_right hN₂ hUY
  apply (le_div_iff₀ hY).mpr
  have hden : γ * U / (2 * y ^ M) * y ^ M = γ * U / 2 := by
    rw [div_mul_eq_div_div, div_mul_cancel₀ _ hY.ne']
  rw [add_mul, hden]
  nlinarith only [hpart₁, hpart₂, hh₁, hh₂]

/-- A sieve supply retains at least half its stipulated lower bound after
removing resonances with exponential mode cutoff. In units of `y / log y`,
the cutoff rate is smaller than the window decay rate and twice the cutoff
rate is smaller than the mesh growth rate. -/
theorem larsen_exp_modes_nonresonant {ι : Type*} (N d M : ℕ) {k u e γ : ℝ} (hk : 0 < k)
    (hu : 2 * k < u) (he : k < e) (hγ : 0 < γ) :
    ∀ᶠ y : ℝ in Filter.atTop,
      let z := y / Real.log y
      ∀ (I : Finset ℕ) (pairs : Finset ι) (K : ℕ) (a b : ι → ℝ) {Y step offset W ε A E : ℝ},
        pairs.card = N →
          (∀ p ∈ pairs, 1 ≤ b p ∧ b p < a p) →
            1 ≤ Y →
              0 < step →
                0 ≤ W →
                  0 ≤ ε →
                    ε ≤ 1 / 2 →
                      0 ≤ A →
                        W * A + ε ≤ K →
                          A ≤ y ^ d →
                            (∀ p ∈ pairs, (Real.log (a p / b p))⁻¹ ≤ y ^ d) →
                              (K : ℝ) ≤ Real.exp (k * z) →
                                Real.exp (u * z) ≤ Y / step →
                                  2 * ε + W * Y⁻¹ ≤ E →
                                    E ≤ Real.exp (-(e * z)) →
                                      (∀ t ∈ I, step * (t : ℝ) + offset ∈ Set.Icc Y (2 * Y)) →
                                        (∀ p ∈ pairs,
                                            ∀ t ∈ I,
                                              |Real.log (a p * (step * (t : ℝ) + offset) + 1)| ≤ A ∧
                                                |Real.log (b p * (step * (t : ℝ) + offset) + 1)| ≤
                                                  A) →
                                          γ * (Y / step) / y ^ M ≤ I.card →
                                            let clean (t : ℕ) :=
                                              ∀ p ∈ pairs,
                                                ¬LarsenResonant (a p) (b p) step offset W ε t
                                            letI : DecidablePred clean := Classical.decPred _
                                            γ * (Y / step) / (2 * y ^ M) ≤
                                              ((I.filter clean).card : ℝ) := by
  filter_upwards [larsen_log_modes_absorption N d M hk hu he hγ,
    Filter.eventually_ge_atTop (1 : ℝ)] with y H hy
  intro z I pairs K a b Y step offset W ε A E hN hslopes hY hstep hW hε₀ hε hA hK hAP hgap hKexp hU
    hwidth hE hI hval hsupply
  have hE₀ :=
    (add_nonneg (mul_nonneg zero_le_two hε₀)
          (mul_nonneg hW (inv_nonneg.mpr (zero_le_one.trans hY)))).trans
      hwidth
  refine
    larsen_nonresonant_supply I pairs K a b hslopes (zero_lt_one.trans_le hY) hstep hW hε₀ hε hA hK
      hI hval ?_
  have hsum :=
    Finset.sum_le_sum (s := pairs)
      (fun p hp ↦
        larsen_pair_budget_log_modes K (hslopes p hp).1 (hslopes p hp).2 hY hstep hW hε₀ hA
          (one_le_pow₀ hy) hAP (hgap p hp) hwidth)
  rw [Finset.sum_const, nsmul_eq_mul, hN] at hsum
  exact (add_le_add le_rfl hsum).trans ((H K hE₀ hKexp hU hE).trans hsupply)

/-- Eventually a sieve supply of size `γ * (Y / step) / y^M` leaves at
least half that many nonresonant parameters, provided the common mode
and spacing bounds are polynomial and the window width decays exponentially. -/
theorem larsen_nonresonant_eventually {ι : Type*} (N d M : ℕ) {c γ : ℝ} (hc : 0 < c) (hγ : 0 < γ) :
    ∀ᶠ y : ℝ in Filter.atTop,
      ∀ (I : Finset ℕ) (pairs : Finset ι) (K : ℕ) (a b : ι → ℝ) {Y step offset W ε A : ℝ},
        pairs.card = N →
          (∀ p ∈ pairs, 1 ≤ b p ∧ b p < a p) →
            1 ≤ Y →
              0 < step →
                0 ≤ W →
                  0 ≤ ε →
                    ε ≤ 1 / 2 →
                      0 ≤ A →
                        W * A + ε ≤ K →
                          A ≤ y ^ d →
                            (K : ℝ) ≤ y ^ d →
                              (∀ p ∈ pairs, (Real.log (a p / b p))⁻¹ ≤ y ^ d) →
                                Real.exp (c * (y / Real.log y)) ≤ Y / step →
                                  2 * ε + W * Y⁻¹ ≤ Real.exp (-(c * (y / Real.log y))) →
                                    (∀ t ∈ I, step * (t : ℝ) + offset ∈ Set.Icc Y (2 * Y)) →
                                      (∀ p ∈ pairs,
                                          ∀ t ∈ I,
                                            |Real.log (a p * (step * (t : ℝ) + offset) + 1)| ≤ A ∧
                                              |Real.log (b p * (step * (t : ℝ) + offset) + 1)| ≤
                                                A) →
                                        γ * (Y / step) / y ^ M ≤ I.card →
                                          let clean (t : ℕ) :=
                                            ∀ p ∈ pairs,
                                              ¬LarsenResonant (a p) (b p) step offset W ε t
                                          letI : DecidablePred clean := Classical.decPred _
                                          γ * (Y / step) / (2 * y ^ M) ≤
                                            ((I.filter clean).card : ℝ) := by
  filter_upwards [larsen_resonance_absorption N d M hc hγ, Filter.eventually_ge_atTop (1 : ℝ)] with
    y habs hy
  intro I pairs K a b Y step offset W ε A hN hslopes hY hstep hW hε₀ hε hA hK hAP hKP hgap hscale
    hwidth hI hval hsupply
  refine
    larsen_nonresonant_uniform I pairs K a b hslopes hY hstep hW hε₀ hε hA hK (one_le_pow₀ hy) hAP
      hKP hgap hwidth hI hval ?_
  rw [hN]
  exact (habs hscale le_rfl).trans hsupply

/-- The residue lift of an integer in the sieve block lies in the real
interval used for logarithmic spacing. The strict integer upper endpoint
leaves enough room for an offset of up to one mesh step. -/
theorem larsen_sieve_lift_mem {D U c t : ℕ} (hc : c ≤ 2 * D) (ht : t ∈ Finset.Ico U (2 * U)) :
    2 * (D : ℝ) * t + c ∈ Set.Icc (2 * (D : ℝ) * U) (2 * (2 * (D : ℝ) * U)) := by
  obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp ht
  have hD₀ := mul_nonneg zero_le_two (Nat.cast_nonneg (α := ℝ) D)
  have hlo' : (U : ℝ) ≤ t := by exact_mod_cast hlo
  have hhi' : (t : ℝ) + 1 ≤ 2 * (U : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hhi
  have hc' : (c : ℝ) ≤ 2 * (D : ℝ) := by exact_mod_cast hc
  exact
    ⟨(mul_le_mul_of_nonneg_left hlo' hD₀).trans (le_add_of_nonneg_right (Nat.cast_nonneg _)), by
      linarith only [mul_le_mul_of_nonneg_left hhi' hD₀, hc']⟩

/-- The fixed sieve block supplies a common upper bound on every logarithm
with divisor parameter at most `D`. -/
theorem larsen_sieve_log_bound {D R U c d t : ℕ} (hc : c ≤ 2 * D) (hd : d ≤ D)
    (ht : t ∈ Finset.Ico U (2 * U)) :
    |Real.log (2 * (R : ℝ) * d * (2 * (D : ℝ) * t + c) + 1)| ≤
      Real.log (8 * (R : ℝ) * D ^ 2 * U + 1) := by
  have hs := larsen_sieve_lift_mem hc ht
  have hR₀ := mul_nonneg zero_le_two (Nat.cast_nonneg (α := ℝ) R)
  have hd' : (d : ℝ) ≤ D := by exact_mod_cast hd
  have hH₀ :=
    add_nonneg
      (mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg (α := ℝ) D)) (Nat.cast_nonneg t))
      (Nat.cast_nonneg c)
  have ha₀ := mul_nonneg hR₀ (Nat.cast_nonneg (α := ℝ) d)
  have harg := le_add_of_nonneg_left (a := (1 : ℝ)) (mul_nonneg ha₀ hH₀)
  rw [abs_of_nonneg (Real.log_nonneg harg)]
  apply Real.log_le_log (zero_lt_one.trans_le harg)
  refine add_le_add ?_ le_rfl
  calc
    _ ≤ (2 * (R : ℝ) * D) * (2 * (2 * (D : ℝ) * U)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hd' hR₀) hs.2 hH₀ (mul_nonneg hR₀ (Nat.cast_nonneg _))
    _ = _ := by ring

/-- On actual Larsen forms, the common multiplier of the two slopes
cancels from their logarithmic spacing. -/
private theorem larsen_sieve_slope_ratio {R : ℕ} (hR : 0 < R) (d e : ℕ) :
    (2 * (R : ℝ) * d) / (2 * (R : ℝ) * e) = (d : ℝ) / e := by
  have hR' : (0 : ℝ) < R := Nat.cast_pos.mpr hR
  exact mul_div_mul_left _ _ (mul_pos zero_lt_two hR').ne'

/-- A relative gap between divisor parameters controls the reciprocal
logarithmic gap. This bound is unchanged by the common slope multiplier. -/
theorem larsen_inv_log_le_ratio {d e : ℝ} (he : 0 < e) (hed : e < d) :
    (Real.log (d / e))⁻¹ ≤ d / (d - e) := by
  have hd := he.trans hed
  have h := Real.log_le_sub_one_of_pos (div_pos he hd)
  rw [Real.log_div he.ne' hd.ne'] at h
  have hl : (d - e) / d ≤ Real.log (d / e) := by
    rw [Real.log_div hd.ne' he.ne', sub_div, div_self hd.ne']
    linarith only [h]
  have hz := div_pos (sub_pos.mpr hed) hd
  simpa only [inv_div] using (inv_le_inv₀ (hz.trans_le hl) hz).mpr hl

/-- View the natural affine form as the real expression used in the
logarithmic resonance estimates. -/
private theorem larsen_form_real (D R c d t : ℕ) :
    (AnalyticNumberTheory.AGP.larsenForm D R c d t : ℝ) =
      2 * (R : ℝ) * d * (2 * (D : ℝ) * t + c) + 1 := by
  rw [AnalyticNumberTheory.AGP.larsen_form_affine]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  ring

/-- Simultaneous nonzero-mode resonance for the two integer affine forms
with divisor parameters `d` and `e` at the same sieve index. -/
def LarsenFormResonant (D R c d e : ℕ) (W ε : ℝ) (t : ℕ) : Prop :=
  ∃ (ω : ℝ) (j k : ℤ),
    |ω| ≤ W ∧
      j ≠ 0 ∧
      k ≠ 0 ∧
      |ω * Real.log (AnalyticNumberTheory.AGP.larsenForm D R c d t) - (j : ℝ)| ≤ ε ∧
      |ω * Real.log (AnalyticNumberTheory.AGP.larsenForm D R c e t) - (k : ℝ)| ≤ ε

/-- A clean real-parameter progression gives a clean integer affine form
at the same index. The two logarithm expressions agree by lifting casts. -/
private theorem larsen_form_clean_convert {ι : Type*} (I : Finset ℕ) (pairs : Finset ι) (D R c : ℕ)
    (d b : ι → ℕ) (W ε : ℝ) {B : ℝ} :
    let src (t : ℕ) :=
      ∀ p ∈ pairs, ¬LarsenResonant (2 * (R : ℝ) * d p) (2 * (R : ℝ) * b p) (2 * D) c W ε t
    let clean (t : ℕ) := ∀ p ∈ pairs, ¬LarsenFormResonant D R c (d p) (b p) W ε t
    let : DecidablePred src := Classical.decPred _
    let : DecidablePred clean := Classical.decPred _
    B ≤ ((I.filter src).card : ℝ) → B ≤ ((I.filter clean).card : ℝ) := by
  intro src clean _ _ h
  refine h.trans (Nat.cast_le.mpr (Finset.card_le_card ?_))
  intro t ht
  obtain ⟨htI, hclean⟩ := Finset.mem_filter.mp ht
  apply Finset.mem_filter.mpr
  refine ⟨htI, fun p hp hr ↦ hclean p hp ?_⟩
  simpa only [LarsenFormResonant, LarsenResonant, larsen_form_real] using hr

/-- A resonance at smaller frequency and error cutoffs is also a resonance
at the common larger cutoffs. Use the contrapositive after choosing a prefix. -/
theorem larsen_form_resonant_mono {D R c d b t : ℕ} {W W' ε ε' : ℝ} (hW : W ≤ W') (hε : ε ≤ ε') :
    LarsenFormResonant D R c d b W ε t → LarsenFormResonant D R c d b W' ε' t := by
  rintro ⟨ω, j, k, hω, hj, hk, ha, hb⟩
  exact ⟨ω, j, k, hω.trans hW, hj, hk, ha.trans hε, hb.trans hε⟩

/-- Apply nonresonant supply to the affine forms in a Larsen sieve block.
The quotient scale is the integer block length `U`, and the reciprocal
spacing only depends on the two divisor parameters. -/
theorem larsen_sieve_nonresonant {ι : Type*} (N d₀ M : ℕ) {α γ : ℝ} (hα : 0 < α) (hγ : 0 < γ) :
    ∀ᶠ y : ℝ in Filter.atTop,
      ∀ (I : Finset ℕ) (pairs : Finset ι) (K D R U c : ℕ) (d e : ι → ℕ) {W ε A : ℝ},
        pairs.card = N →
          0 < D →
            0 < R →
              0 < U →
                c ≤ 2 * D →
                  (∀ p ∈ pairs, 0 < e p ∧ e p < d p ∧ d p ≤ D) →
                    0 ≤ W →
                      0 ≤ ε →
                        ε ≤ 1 / 2 →
                          W * A + ε ≤ K →
                            Real.log (8 * (R : ℝ) * D ^ 2 * U + 1) ≤ A →
                              A ≤ y ^ d₀ →
                                (K : ℝ) ≤ y ^ d₀ →
                                  (∀ p ∈ pairs, (Real.log ((d p : ℝ) / e p))⁻¹ ≤ y ^ d₀) →
                                    Real.exp (α * (y / Real.log y)) ≤ U →
                                      2 * ε + W * (2 * (D : ℝ) * U)⁻¹ ≤
                                          Real.exp (-(α * (y / Real.log y))) →
                                        I ⊆ Finset.Ico U (2 * U) →
                                          γ * U / y ^ M ≤ I.card →
                                            let clean (t : ℕ) :=
                                              ∀ p ∈ pairs,
                                                ¬LarsenFormResonant D R c (d p) (e p) W ε t
                                            letI : DecidablePred clean := Classical.decPred _
                                            γ * U / (2 * y ^ M) ≤ ((I.filter clean).card : ℝ) := by
  filter_upwards [larsen_nonresonant_eventually (ι := ι) N d₀ M hα hγ] with y H
  intro I pairs K D R U c d e W ε A hN hD hR hU hc hp hW hε₀ hε hK hlog hAP hKP hgap hscale hwidth
    hI hsupply
  have hD' : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hU' : (1 : ℝ) ≤ U := by exact_mod_cast hU
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hstep : 0 < 2 * (D : ℝ) := mul_pos zero_lt_two (zero_lt_one.trans_le hD')
  have hY : 1 ≤ 2 * (D : ℝ) * U := by
    have hh := mul_le_mul (show (1 : ℝ) ≤ 2 * D by linarith only [hD']) hU' zero_le_one hstep.le
    simpa only [one_mul] using hh
  have hA :=
    (Real.log_nonneg
          (le_add_of_nonneg_left
            (mul_nonneg
              (mul_nonneg (mul_nonneg (by norm_num only : (0 : ℝ) ≤ 8) (Nat.cast_nonneg R))
                (sq_nonneg (D : ℝ)))
              (Nat.cast_nonneg U)))).trans
      hlog
  have hlo (p : ι) (hmem : p ∈ pairs) : 1 ≤ 2 * (R : ℝ) * e p := by
    have he : (1 : ℝ) ≤ e p := by exact_mod_cast (hp p hmem).1
    have hh :=
      mul_le_mul (show (1 : ℝ) ≤ 2 * R by linarith only [hR']) he zero_le_one
        (mul_nonneg zero_le_two (Nat.cast_nonneg _))
    simpa only [one_mul] using hh
  have hlt (p : ι) (hmem : p ∈ pairs) : 2 * (R : ℝ) * e p < 2 * (R : ℝ) * d p :=
    mul_lt_mul_of_pos_left (Nat.cast_lt.mpr (hp p hmem).2.1)
      (mul_pos zero_lt_two (Nat.cast_pos.mpr hR))
  have heq : (2 * (D : ℝ) * U) / (2 * D) = U := mul_div_cancel_left₀ _ hstep.ne'
  have h :=
    H I pairs K (fun p ↦ 2 * (R : ℝ) * d p) (fun p ↦ 2 * (R : ℝ) * e p) hN
      (fun p hmem ↦ ⟨hlo p hmem, hlt p hmem⟩) hY hstep hW hε₀ hε hA hK hAP hKP
      (fun p hmem ↦ by
        rw [larsen_sieve_slope_ratio hR]; exact hgap p hmem)
      (heq.symm ▸ hscale) hwidth (fun t ht ↦ larsen_sieve_lift_mem hc (hI ht))
      (fun p hmem t ht ↦
        ⟨(larsen_sieve_log_bound hc (hp p hmem).2.2 (hI ht)).trans hlog,
          (larsen_sieve_log_bound hc ((hp p hmem).2.1.le.trans (hp p hmem).2.2) (hI ht)).trans
            hlog⟩)
      (heq.symm ▸ hsupply)
  dsimp only at h
  rw [heq] at h
  exact larsen_form_clean_convert I pairs D R c d e W ε h

/-- The Larsen sieve length is the natural ceiling of the exponential
at exponent `y^s`; the paper uses `s = 2 + 2Δ`. -/
noncomputable def larsenSieveLength (s y : ℝ) : ℕ :=
  ⌈Real.exp (y ^ s)⌉₊

/-- Rounding the sieve length upwards changes its logarithm by at most
`log 2` when the exponent is nonnegative. -/
theorem larsen_sieve_log_bounds {s y : ℝ} (hy : 0 ≤ y) :
    y ^ s ≤ Real.log (larsenSieveLength s y) ∧
      Real.log (larsenSieveLength s y) ≤ Real.log 2 + y ^ s := by
  have hU : Real.exp (y ^ s) ≤ (larsenSieveLength s y : ℝ) := Nat.le_ceil _
  have hceil := (Nat.ceil_lt_add_one (Real.exp_pos (y ^ s)).le).le
  have he₁ : 1 ≤ Real.exp (y ^ s) := by
    rw [← Real.exp_zero]
    exact Real.exp_monotone (Real.rpow_nonneg hy _)
  have hlo := Real.log_le_log (Real.exp_pos _) hU
  have hhi :=
    Real.log_le_log ((Real.exp_pos _).trans_le hU)
      (hceil.trans (by linarith only [he₁] : Real.exp (y ^ s) + 1 ≤ 2 * Real.exp (y ^ s)))
  rw [Real.log_exp] at hlo
  rw [Real.log_mul (by norm_num only) (Real.exp_pos _).ne', Real.log_exp] at hhi
  exact ⟨hlo, hhi⟩

/-- For a superlinear exponent at least two, the rounded sieve length
dominates the exponential at scale `y / log y`. Its logarithm is positive
and bounded by any integral power with exponent at least `s + 1`. -/
theorem larsen_sieve_length_bounds {s α : ℝ} (hs : 2 ≤ s) (m : ℕ) (hm : s + 1 ≤ (m : ℝ)) :
    ∀ᶠ y : ℝ in Filter.atTop,
      let U := (larsenSieveLength s y : ℝ)
      Real.exp (α * (y / Real.log y)) ≤ U ∧ 0 < Real.log U ∧ Real.log U ≤ y ^ m := by
  filter_upwards [Filter.eventually_ge_atTop (max (Real.exp 1) (max 2 α))] with y hy
  have hyE := (le_max_left _ _).trans hy
  have hy₂ := (le_max_left _ _).trans ((le_max_right _ _).trans hy)
  have hyα := (le_max_right _ _).trans ((le_max_right _ _).trans hy)
  have hy₁ : 1 ≤ y := (by norm_num only : (1 : ℝ) ≤ 2).trans hy₂
  have hy₀ := zero_lt_one.trans_le hy₁
  have hylog := Real.log_le_log (Real.exp_pos _) hyE
  rw [Real.log_exp] at hylog
  have hpow : y ^ (2 : ℕ) ≤ y ^ s := by
    rw [← Real.rpow_natCast, Nat.cast_ofNat]
    exact Real.rpow_le_rpow_of_exponent_le hy₁ hs
  have hpow₁ : 1 ≤ y ^ s := (one_le_pow₀ hy₁ : 1 ≤ y ^ (2 : ℕ)).trans hpow
  have hU : Real.exp (y ^ s) ≤ (larsenSieveLength s y : ℝ) := Nat.le_ceil _
  have hlog := larsen_sieve_log_bounds (s := s) hy₀.le
  refine ⟨?_, ?_, ?_⟩
  · have hdiv : y / Real.log y ≤ y := by
      apply (div_le_iff₀ (zero_lt_one.trans_le hylog)).mpr
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hylog hy₀.le
    have hαy := mul_le_mul hyα hdiv (div_nonneg hy₀.le (zero_le_one.trans hylog)) hy₀.le
    exact (Real.exp_le_exp.mpr (hαy.trans (by rwa [← sq]))).trans hU
  · exact (zero_lt_one.trans_le hpow₁).trans_le hlog.1
  · have hlog2 := Real.log_le_sub_one_of_pos (by norm_num only : (0 : ℝ) < 2)
    have hm' : y ^ (s + 1) ≤ y ^ m := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hy₁ hm
    apply le_trans hlog.2
    apply le_trans _ hm'
    rw [Real.rpow_add hy₀, Real.rpow_one]
    have hmul := mul_le_mul_of_nonneg_left hy₂ (zero_le_one.trans hpow₁)
    nlinarith only [hlog2, hpow₁, hmul]

/-- Convert a sieve lower bound with a power of the logarithm of the
block length into the polynomial denominator used by nonresonant supply. -/
theorem larsen_sieve_supply_of_log {y U γ : ℝ} {m M : ℕ} {C : ℝ} (hlog₀ : 0 < Real.log U)
    (hlog : Real.log U ≤ y ^ m) (hγU : 0 ≤ γ * U) (hsupply : γ * U / Real.log U ^ M ≤ C) :
    γ * U / y ^ (m * M) ≤ C := by
  rw [pow_mul]
  exact
    (div_le_div_of_nonneg_left hγU (pow_pos hlog₀ M) (pow_le_pow_left₀ hlog₀.le hlog M)).trans
      hsupply

/-- With the rounded Larsen length, a sieve bound in powers of the
logarithm of that length gives a nonresonant supply with a polynomial
denominator in `y`. The length and denominator comparisons are internal. -/
theorem larsen_rounded_sieve_nonresonant {ι : Type*} (N d₀ M m : ℕ) {s α γ : ℝ} (hs : 2 ≤ s)
    (hm : s + 1 ≤ (m : ℝ)) (hα : 0 < α) (hγ : 0 < γ) :
    ∀ᶠ y : ℝ in Filter.atTop,
      let U := larsenSieveLength s y
      ∀ (I : Finset ℕ) (pairs : Finset ι) (K D R c : ℕ) (d e : ι → ℕ) {W ε A : ℝ},
        pairs.card = N →
          0 < D →
            0 < R →
              c ≤ 2 * D →
                (∀ p ∈ pairs, 0 < e p ∧ e p < d p ∧ d p ≤ D) →
                  0 ≤ W →
                    0 ≤ ε →
                      ε ≤ 1 / 2 →
                        W * A + ε ≤ K →
                          Real.log (8 * (R : ℝ) * D ^ 2 * U + 1) ≤ A →
                            A ≤ y ^ d₀ →
                              (K : ℝ) ≤ y ^ d₀ →
                                (∀ p ∈ pairs, (Real.log ((d p : ℝ) / e p))⁻¹ ≤ y ^ d₀) →
                                  2 * ε + W * (2 * (D : ℝ) * U)⁻¹ ≤
                                      Real.exp (-(α * (y / Real.log y))) →
                                    I ⊆ Finset.Ico U (2 * U) →
                                      γ * U / Real.log U ^ M ≤ I.card →
                                        let clean (t : ℕ) :=
                                          ∀ p ∈ pairs, ¬LarsenFormResonant D R c (d p) (e p) W ε t
                                        letI : DecidablePred clean := Classical.decPred _
                                        γ * U / (2 * y ^ (m * M)) ≤
                                          ((I.filter clean).card : ℝ) := by
  filter_upwards [larsen_sieve_length_bounds (α := α) hs m hm,
    larsen_sieve_nonresonant (ι := ι) N d₀ (m * M) hα hγ] with y hlen H
  dsimp only at hlen ⊢
  obtain ⟨hscale, hlog₀, hlog⟩ := hlen
  intro I pairs K D R c d e W ε A hN hD hR hc hp hW hε₀ hε hK hlogA hAP hKP hgap hwidth hI hsup
  have hU₀ : (0 : ℝ) < larsenSieveLength s y := (Real.exp_pos _).trans_le hscale
  have hU := Nat.cast_pos.mp hU₀
  have hsup' := larsen_sieve_supply_of_log hlog₀ hlog (mul_nonneg hγ.le hU₀.le) hsup
  exact
    H I pairs K D R (larsenSieveLength s y) c d e hN hD hR hU hc hp hW hε₀ hε hK hlogA hAP hKP hgap
      hscale hwidth hI hsup'

/-- For the Larsen window `8 * sqrt(L / Q)`, a polynomial upper bound on
`L` and an exponential lower bound on `Q` give the required width. The
additional error `W / Y` is absorbed using polynomial frequency growth. -/
theorem larsen_window_eventually (w q : ℕ) {α : ℝ} (hα : 0 < α) :
    ∀ᶠ y : ℝ in Filter.atTop,
      let z := α * (y / Real.log y)
      ∀ {W Y L Q : ℝ},
        W ≤ y ^ w →
          Real.exp (3 * z) ≤ Y →
            0 ≤ L →
              L ≤ y ^ q →
                Real.exp (6 * z) ≤ Q →
                  let ε := 8 * Real.sqrt (L / Q)
                  0 ≤ ε ∧ ε ≤ 1 / 2 ∧ 2 * ε + W * Y⁻¹ ≤ Real.exp (-z) := by
  have hα₂ := mul_pos zero_lt_two hα
  filter_upwards [larsen_pow_le_exp w hα (δ := 1) one_pos,
    larsen_pow_le_exp q hα₂ (δ := 1 / 64) (by norm_num only),
    larsen_pow_le_exp 1 hα (δ := 1) one_pos, Filter.eventually_ge_atTop (3 : ℝ)] with y hw hq h₃ hy
  dsimp only
  intro W Y L Q hW hY hL₀ hL hQ
  let z := α * (y / Real.log y)
  have hY₀ := (Real.exp_pos _).trans_le hY
  have hQ₀ := (Real.exp_pos _).trans_le hQ
  have hz : 3 ≤ Real.exp z := hy.trans (by simpa only [pow_one, one_mul, z] using h₃)
  have hL' : L ≤ 1 / 64 * Real.exp (2 * z) := hL.trans (by simpa only [mul_assoc, z] using hq)
  have hW' : W ≤ Real.exp z := hW.trans (by simpa only [one_mul, z] using hw)
  have hWdiv : W * Y⁻¹ ≤ Real.exp (-(2 * z)) := by
    rw [← div_eq_mul_inv]
    calc
      W / Y ≤ Real.exp z / Real.exp (3 * z) :=
        (div_le_div_of_nonneg_right hW' hY₀.le).trans
          (div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.exp_pos _) hY)
      _ = _ := by rw [← Real.exp_sub, show z - 3 * z = -(2 * z) by ring]
  have hLdiv : 64 * (L / Q) ≤ Real.exp (-(2 * z)) ^ 2 := by
    rw [← mul_div_assoc, ← Real.exp_natCast_mul, Nat.cast_ofNat]
    have hL64 : 64 * L ≤ Real.exp (2 * z) := by linarith only [hL']
    calc
      64 * L / Q ≤ Real.exp (2 * z) / Real.exp (6 * z) :=
        (div_le_div_of_nonneg_right hL64 hQ₀.le).trans
          (div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.exp_pos _) hQ)
      _ = _ := by rw [← Real.exp_sub, show 2 * z - 6 * z = 2 * -(2 * z) by ring]
  have hε₀ := mul_nonneg (by norm_num only : (0 : ℝ) ≤ 8) (Real.sqrt_nonneg (L / Q))
  have hε : 8 * Real.sqrt (L / Q) ≤ Real.exp (-(2 * z)) := by
    apply (sq_le_sq₀ hε₀ (Real.exp_pos _).le).mp
    rw [mul_pow, Real.sq_sqrt (div_nonneg hL₀ hQ₀.le)]
    norm_num only at hLdiv ⊢
    exact hLdiv
  have hsmall : 3 * Real.exp (-(2 * z)) ≤ Real.exp (-z) := by
    calc
      _ ≤ Real.exp z * Real.exp (-(2 * z)) := mul_le_mul_of_nonneg_right hz (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add, show z + -(2 * z) = -z by ring]
  have hthird : Real.exp (-z) ≤ 1 / 3 := by
    rw [Real.exp_neg, one_div]
    exact (inv_le_inv₀ (Real.exp_pos _) (by norm_num only)).mpr hz
  exact ⟨hε₀, by linarith only [hε, hsmall, hthird], by linarith only [hε, hWdiv, hsmall]⟩

/-- The rounded sieve length supplies the lower bound for the span in the
window estimate. The span `2 * D * U` only requires a positive modulus. -/
theorem larsen_rounded_window_eventually (w q m : ℕ) {s α : ℝ} (hs : 2 ≤ s) (hm : s + 1 ≤ (m : ℝ))
    (hα : 0 < α) :
    ∀ᶠ y : ℝ in Filter.atTop,
      let z := α * (y / Real.log y)
      let U := larsenSieveLength s y
      ∀ (D : ℕ) {W L Q : ℝ},
        0 < D →
          W ≤ y ^ w →
            0 ≤ L →
              L ≤ y ^ q →
                Real.exp (6 * z) ≤ Q →
                  let ε := 8 * Real.sqrt (L / Q)
                  0 ≤ ε ∧ ε ≤ 1 / 2 ∧ 2 * ε + W * (2 * (D : ℝ) * U)⁻¹ ≤ Real.exp (-z) := by
  filter_upwards [larsen_window_eventually w q hα,
    larsen_sieve_length_bounds (α := 3 * α) hs m hm] with y hwin hlen
  dsimp only at hwin hlen ⊢
  intro D W L Q hD hW hL₀ hL hQ
  have hD' : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hm' : (1 : ℝ) ≤ 2 * D := by linarith only [hD']
  have hU₀ := Nat.cast_nonneg (α := ℝ) (larsenSieveLength s y)
  have hspan := mul_le_mul_of_nonneg_right hm' hU₀
  rw [one_mul] at hspan
  have hlen' : Real.exp (3 * (α * (y / Real.log y))) ≤ (larsenSieveLength s y : ℝ) := by
    simpa only [mul_assoc] using hlen.1
  exact hwin hW (hlen'.trans hspan) hL₀ hL hQ

/-- If the requested log-power in the final interval width exceeds two,
choose the Gaussian, exponent, mode and error rates with positive slack
for both the interval width and the common resonance window. -/
theorem larsen_window_rates {α r : ℝ} (hα : 0 < α) (hα₁ : α ≤ 1) (hr : 2 < r) :
    ∃ γ δ k e u : ℝ,
      0 < γ ∧ γ ≤ 1 ∧ α / r < γ ∧ 0 < δ ∧ γ + δ < k ∧ k < e ∧ e + δ < α / 2 ∧ k + e < u := by
  have hlo : α / r < α / 2 := div_lt_div_of_pos_left hα zero_lt_two hr
  have hlo₀ : 0 < α / r := div_pos hα (zero_lt_two.trans hr)
  let γ := (α / r + α / 2) / 2
  let δ := (α / 2 - γ) / 4
  let k := (γ + α / 2) / 2
  let e := (k + α / 2 - δ) / 2
  refine ⟨γ, δ, k, e, k + e + 1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only [γ, δ, k, e] <;>
    linarith only [hlo, hlo₀, hα₁]

/-- Dropping the denominator `2 * π` bounds the two quantities in the
frequency units of the integer-mode test. -/
private theorem larsen_normalized_window_le {A H N l W ε : ℝ} (hA : 0 ≤ A) (hH : 0 ≤ H) (hl : 0 < l)
    (hW : 4 * A * H * l ≤ W) (hε : 8 * Real.sqrt (H / N) * l ≤ ε) :
    4 * A * H / (2 * Real.pi / l) ≤ W ∧ 8 * Real.sqrt (H / N) / (2 * Real.pi / l) ≤ ε := by
  have hπ : 1 ≤ 2 * Real.pi := by linarith only [Real.pi_gt_three]
  rw [div_div_eq_mul_div, div_div_eq_mul_div]
  exact
    ⟨(div_le_self (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num only) hA) hH) hl.le) hπ).trans
        hW,
      (div_le_self (mul_nonneg (mul_nonneg (by norm_num only) (Real.sqrt_nonneg _)) hl.le) hπ).trans
        hε⟩

/-- A common resonance window works for every prefix containing at least
half the nominal number of endpoints. The cutoff rate exceeds the sum of the
Gaussian and exponent growth rates, and the width rate is below half the
endpoint growth rate minus the exponent growth rate. The sieve length
also pays for the error from the affine progression mesh. -/
theorem larsen_exp_window_eventually {s α γ δ k e u : ℝ} (hs : 2 ≤ s) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ)
    (hk : γ + δ < k) (he : k < e) (hdecay : e + δ < α / 2) (hmesh : k + e < u) (m d : ℕ)
    (hm : s + 1 ≤ (m : ℝ)) :
    ∀ᶠ y : ℝ in Filter.atTop,
      let U := larsenSieveLength s y
      let z := y / Real.log y
      let W := Real.exp (((k + γ + δ) / 2) * z)
      let E := Real.exp (-(e * z))
      let ε := E / 4
      let K : ℕ := ⌈W * y ^ d + ε⌉₊
      0 ≤ W ∧
        0 ≤ ε ∧
        ε ≤ 1 / 2 ∧
        W * y ^ d + ε ≤ K ∧
        (K : ℝ) ≤ Real.exp (k * z) ∧
        Real.exp (u * z) ≤ (U : ℝ) ∧
        (∀ D : ℕ, 0 < D → 2 * ε + W * (2 * (D : ℝ) * U)⁻¹ ≤ E) ∧
        ∀ {l N H : ℝ},
          0 < l →
            l ≤ Real.exp (δ * z) →
            Real.exp (α * z) / 2 ≤ N →
            0 ≤ H →
            H ≤ 14 * y ^ d →
            4 * Real.exp (γ * z) * H / (2 * Real.pi / l) ≤ W ∧
              8 * Real.sqrt (H / N) / (2 * Real.pi / l) ≤ ε := by
  let k₀ := (k + γ + δ) / 2
  have hp : 0 < k := (add_nonneg hγ hδ).trans_lt hk
  have he₀ : 0 < e := hp.trans he
  have hgap₁ : 0 < k₀ - (γ + δ) := by
    dsimp only [k₀]; linarith only [hk]
  have hgap₂ : 0 < k - k₀ := by
    dsimp only [k₀]; linarith only [hk]
  have hgap₃ : 0 < u - (k₀ + e) := by
    dsimp only [k₀]; linarith only [hk, hmesh]
  have hgap₄ : 0 < α - 2 * δ - 2 * e := by linarith only [hdecay]
  filter_upwards [larsen_sieve_length_bounds (α := u) hs m hm,
    larsen_pow_le_exp d hgap₁ (δ := 1 / 56) (by norm_num only),
    larsen_pow_le_exp d hgap₂ (δ := 1 / 2) (by norm_num only),
    larsen_pow_le_exp 0 hp (δ := 1 / 3) (by norm_num only),
    larsen_pow_le_exp 0 hgap₃ (δ := 1 / 2) (by norm_num only),
    larsen_pow_le_exp d hgap₄ (δ := 1 / 28672) (by norm_num only),
    Filter.eventually_ge_atTop (2 : ℝ)] with y hlen h₁ h₂ h₃ h₄ h₅ hy
  intro U z W E ε K
  have hz₀ : 0 ≤ z := div_nonneg (zero_le_two.trans hy) (Real.log_nonneg (one_le_two.trans hy))
  have hW₀ : 0 ≤ W := (Real.exp_pos _).le
  have hE₀ : 0 ≤ E := (Real.exp_pos _).le
  have hE₁ : E ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (neg_nonpos.mpr (mul_nonneg he₀.le hz₀))
  have hε₀ : 0 ≤ ε := div_nonneg hE₀ (by norm_num only)
  have hε₁ : ε ≤ 1 / 2 := by
    change Real.exp (-(e * z)) / 4 ≤ _
    linarith only [hE₁]
  have hmode : W * y ^ d + ε ≤ (K : ℝ) := Nat.le_ceil _
  have hU : Real.exp (u * z) ≤ (U : ℝ) := hlen.1
  have hK : (K : ℝ) ≤ Real.exp (k * z) := by
    have hmass : W * y ^ d ≤ Real.exp (k * z) / 2 := by
      calc
        _ ≤ W * ((1 / 2) * Real.exp ((k - k₀) * z)) := mul_le_mul_of_nonneg_left h₂ hW₀
        _ = _ := by
          change Real.exp (k₀ * z) * _ = _
          rw [← mul_left_comm (1 / 2 : ℝ), ← Real.exp_add, ← add_mul, add_sub_cancel]
          ring
    have h₃' : 1 ≤ (1 / 3) * Real.exp (k * z) := by simpa only [pow_zero] using h₃
    exact
      (Nat.ceil_lt_add_one
            (add_nonneg (mul_nonneg hW₀ (pow_nonneg (zero_le_two.trans hy) _)) hε₀)).le.trans
        (by linarith only [hmass, h₃', hε₁])
  refine ⟨hW₀, hε₀, hε₁, hmode, hK, hU, ?_, ?_⟩
  · intro D hD
    have hD' : (1 : ℝ) ≤ D := Nat.one_le_cast.mpr hD
    have hspan : Real.exp (u * z) ≤ 2 * (D : ℝ) * U :=
      hU.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) (by linarith only [hD']))
    have hhalf : W * (2 * (D : ℝ) * U)⁻¹ ≤ E / 2 := by
      rw [← div_eq_mul_inv]
      calc
        _ ≤ W / Real.exp (u * z) := div_le_div_of_nonneg_left hW₀ (Real.exp_pos _) hspan
        _ = E * Real.exp (-((u - (k₀ + e)) * z)) := by
          change Real.exp (k₀ * z) / Real.exp (u * z) = _
          rw [← Real.exp_sub, ← Real.exp_add]
          congr 1
          ring
        _ ≤ _ := by
          rw [div_eq_mul_inv]
          refine mul_le_mul_of_nonneg_left ?_ hE₀
          rw [Real.exp_neg]
          refine (inv_le_inv₀ (Real.exp_pos _) zero_lt_two).mpr ?_
          have h : 1 ≤ (1 / 2) * Real.exp ((u - (k₀ + e)) * z) := by simpa only [pow_zero] using h₄
          linarith only [h]
    change 2 * (E / 4) + _ ≤ E
    linarith only [hhalf]
  · intro l N H hl hlmax hN hH hHmax
    have hN₀ : 0 < N := (half_pos (Real.exp_pos _)).trans_le hN
    have hw' : 4 * Real.exp (γ * z) * H * l ≤ W := by
      calc
        _ ≤ 4 * Real.exp (γ * z) * (14 * y ^ d) * Real.exp (δ * z) :=
          mul_le_mul
            (mul_le_mul_of_nonneg_left hHmax (mul_nonneg (by norm_num only) (Real.exp_pos _).le))
            hlmax hl.le
            (mul_nonneg (mul_nonneg (by norm_num only) (Real.exp_pos _).le)
              (mul_nonneg (by norm_num only) (pow_nonneg (zero_le_two.trans hy) _)))
        _ = (56 * y ^ d) * Real.exp ((γ + δ) * z) := by
          rw [add_mul, Real.exp_add]; ring
        _ ≤ (56 * ((1 / 56) * Real.exp ((k₀ - (γ + δ)) * z))) * Real.exp ((γ + δ) * z) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ (by norm_num only))
            (Real.exp_pos _).le
        _ = W := by
          change _ = Real.exp (k₀ * z)
          rw [← mul_assoc 56, show (56 : ℝ) * (1 / 56) = 1 by norm_num only, one_mul, ←
            Real.exp_add, ← add_mul, sub_add_cancel]
    have he' : 8 * Real.sqrt (H / N) * l ≤ ε := by
      have hx : 0 ≤ H / N := div_nonneg hH hN₀.le
      have hratio : H / N ≤ 28 * y ^ d * Real.exp (-(α * z)) := by
        calc
          _ ≤ (14 * y ^ d) / (Real.exp (α * z) / 2) :=
            (div_le_div_of_nonneg_left hH (half_pos (Real.exp_pos _)) hN).trans
              (div_le_div_of_nonneg_right hHmax (half_pos (Real.exp_pos _)).le)
          _ = _ := by
            rw [div_div_eq_mul_div, Real.exp_neg, div_eq_mul_inv]; ring
      have hl₂ : l ^ 2 ≤ Real.exp ((2 * δ) * z) := by
        refine (pow_le_pow_left₀ hl.le hlmax _).trans_eq ?_
        rw [← Real.exp_natCast_mul, Nat.cast_ofNat, mul_assoc]
      apply
        (sq_le_sq₀ (mul_nonneg (mul_nonneg (by norm_num only) (Real.sqrt_nonneg _)) hl.le) hε₀).mp
      calc
        _ = 64 * (H / N) * l ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hx]
          norm_num only
        _ ≤ 64 * (28 * y ^ d * Real.exp (-(α * z))) * Real.exp ((2 * δ) * z) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hratio (by norm_num only)) hl₂ (sq_nonneg _)
            (mul_nonneg (by norm_num only)
              (mul_nonneg (mul_nonneg (by norm_num only) (pow_nonneg (zero_le_two.trans hy) _))
                (Real.exp_pos _).le))
        _ = (1792 * y ^ d) * Real.exp (((2 * δ) - α) * z) := by
          rw [sub_mul, Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg]
          ring
        _ ≤
            (1792 * ((1 / 28672) * Real.exp ((α - 2 * δ - 2 * e) * z))) *
              Real.exp (((2 * δ) - α) * z) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₅ (by norm_num only))
            (Real.exp_pos _).le
        _ = ε ^ 2 := by
          change _ = (Real.exp (-(e * z)) / 4) ^ 2
          rw [div_pow, ← Real.exp_natCast_mul, Nat.cast_ofNat, ← mul_assoc 1792,
            show (1792 : ℝ) * (1 / 28672) = 1 / 16 by norm_num only, mul_assoc, ← Real.exp_add]
          rw [show (α - 2 * δ - 2 * e) * z + (2 * δ - α) * z = 2 * -(e * z) by ring]
          ring
    exact larsen_normalized_window_le (Real.exp_pos _).le hH hl hw' he'

/-- A ceiling of the frequency times the log bound plus the window radius
is an admissible integer mode cutoff. Its size stays polynomial. -/
theorem larsen_sieve_mode_cap {y W A ε : ℝ} (w a : ℕ) (hy : 3 ≤ y) (hW₀ : 0 ≤ W) (hW : W ≤ y ^ w)
    (hA₀ : 0 ≤ A) (hA : A ≤ y ^ a) (hε₀ : 0 ≤ ε) (hε : ε ≤ 1 / 2) :
    let K := ⌈W * A + ε⌉₊
    W * A + ε ≤ (K : ℝ) ∧ (K : ℝ) ≤ y ^ (w + a + 1) := by
  dsimp only
  refine ⟨Nat.le_ceil _, (Nat.ceil_lt_add_one (add_nonneg (mul_nonneg hW₀ hA₀) hε₀)).le.trans ?_⟩
  have hy₁ : 1 ≤ y := (by norm_num only : (1 : ℝ) ≤ 3).trans hy
  have hpow : 1 ≤ y ^ (w + a) := one_le_pow₀ hy₁
  have hWA := mul_le_mul hW hA hA₀ (pow_nonneg (zero_le_one.trans hy₁) _)
  rw [← pow_add] at hWA
  rw [pow_succ]
  have hm := mul_le_mul_of_nonneg_left hy (zero_le_one.trans hpow)
  nlinarith only [hWA, hε, hpow, hm]

/-- With the Larsen window and the rounded sieve length, both the
admissible mode cutoff and the required window bound follow from the
polynomial and exponential inputs. -/
theorem larsen_windowed_sieve_nonresonant {ι : Type*} (N w a q M m : ℕ) {s α γ : ℝ} (hs : 2 ≤ s)
    (hm : s + 1 ≤ (m : ℝ)) (hα : 0 < α) (hγ : 0 < γ) :
    ∀ᶠ y : ℝ in Filter.atTop,
      let U := larsenSieveLength s y
      ∀ (I : Finset ℕ) (pairs : Finset ι) (D R c : ℕ) (d e : ι → ℕ) {W A L Q : ℝ},
        pairs.card = N →
          0 < D →
            0 < R →
              c ≤ 2 * D →
                (∀ p ∈ pairs, 0 < e p ∧ e p < d p ∧ d p ≤ D) →
                  0 ≤ W →
                    W ≤ y ^ w →
                      0 ≤ L →
                        L ≤ y ^ q →
                          Real.exp (6 * (α * (y / Real.log y))) ≤ Q →
                            Real.log (8 * (R : ℝ) * D ^ 2 * U + 1) ≤ A →
                              A ≤ y ^ a →
                                (∀ p ∈ pairs, (Real.log ((d p : ℝ) / e p))⁻¹ ≤ y ^ (w + a + 1)) →
                                  I ⊆ Finset.Ico U (2 * U) →
                                    γ * U / Real.log U ^ M ≤ I.card →
                                      let ε := 8 * Real.sqrt (L / Q)
                                      let clean (t : ℕ) :=
                                        ∀ p ∈ pairs, ¬LarsenFormResonant D R c (d p) (e p) W ε t
                                      letI : DecidablePred clean := Classical.decPred _
                                      γ * U / (2 * y ^ (m * M)) ≤ ((I.filter clean).card : ℝ) := by
  filter_upwards [larsen_rounded_sieve_nonresonant (ι := ι) N (w + a + 1) M m hs hm hα hγ,
    larsen_rounded_window_eventually w q m hs hm hα, Filter.eventually_ge_atTop (3 : ℝ)] with y H
    Hwin hy
  dsimp only at H Hwin ⊢
  intro I pairs D R c d e W A L Q hN hD hR hc hp hW₀ hW hL₀ hL hQ hlogA hA hgap hI hsup
  let ε := 8 * Real.sqrt (L / Q)
  obtain ⟨hε₀, hε, hwidth⟩ := Hwin D hD hW hL₀ hL hQ
  have hU₀ := Nat.cast_nonneg (α := ℝ) (larsenSieveLength s y)
  have hproduct :=
    mul_nonneg
      (mul_nonneg (mul_nonneg (by norm_num only : (0 : ℝ) ≤ 8) (Nat.cast_nonneg (α := ℝ) R))
        (sq_nonneg (D : ℝ)))
      hU₀
  have hA₀ := (Real.log_nonneg (le_add_of_nonneg_left hproduct)).trans hlogA
  have hcap := larsen_sieve_mode_cap w a hy hW₀ hW hA₀ hA hε₀ hε
  have hy₁ : 1 ≤ y := (by norm_num only : (1 : ℝ) ≤ 3).trans hy
  have hAP := hA.trans (pow_le_pow_right₀ hy₁ (Nat.le_succ_of_le (Nat.le_add_left a w)))
  exact
    H I pairs ⌈W * A + ε⌉₊ D R c d e hN hD hR hc hp hW₀ hε₀ hε hcap.1 hlogA hAP hcap.2 hgap hwidth
      hI hsup

/-- A product of distinct primes at most `y` has logarithm at most
`log 4 * y`. Removing exceptional prime factors preserves this bound. -/
theorem larsen_log_prime_product (P : Finset ℕ) {y : ℝ} (hy : 0 ≤ y)
    (hP : ∀ p ∈ P, p.Prime ∧ (p : ℝ) ≤ y) : Real.log (∏ p ∈ P, (p : ℝ)) ≤ Real.log 4 * y := by
  rw [Real.log_prod (s := P) (f := fun p : ℕ ↦ (p : ℝ))
      (fun p hp ↦ (Nat.cast_pos.mpr (hP p hp).1.pos : (0 : ℝ) < p).ne')]
  refine le_trans ?_ (Chebyshev.theta_le_log4_mul_x hy)
  rw [Chebyshev.theta_eq_sum_primesLE]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro p hp
    exact Nat.mem_primesLE.mpr ⟨Nat.le_floor ((hP p hp).2), (hP p hp).1⟩
  · intro p hp _
    exact Real.log_nonneg (Nat.one_le_cast.mpr (Nat.mem_primesLE.mp hp).2.one_le)

/-- Reduce the common affine-form logarithm to the logarithms of the
two auxiliary products and the sieve length. -/
private theorem larsen_log_affine_bound {D R U : ℝ} (hD : 1 ≤ D) (hR : 1 ≤ R) (hU : 1 ≤ U) :
    Real.log (8 * R * D ^ 2 * U + 1) ≤ Real.log 16 + Real.log R + 2 * Real.log D + Real.log U := by
  have hD₀ := zero_lt_one.trans_le hD
  have hR₀ := zero_lt_one.trans_le hR
  have hU₀ := zero_lt_one.trans_le hU
  have hD2 : 1 ≤ D ^ 2 := one_le_pow₀ hD
  have h8 : (0 : ℝ) < 8 := by norm_num only
  have h16 : (0 : ℝ) < 16 := by norm_num only
  have hprod := mul_pos (mul_pos (mul_pos h8 hR₀) (pow_pos hD₀ 2)) hU₀
  have h1R : 1 ≤ 8 * R := by linarith only [hR]
  have h1RD := one_le_mul_of_one_le_of_one_le h1R hD2
  have h1 := one_le_mul_of_one_le_of_one_le h1RD hU
  have hle : 8 * R * D ^ 2 * U + 1 ≤ 16 * R * D ^ 2 * U := by linarith only [h1]
  refine (Real.log_le_log (add_pos hprod zero_lt_one) hle).trans_eq ?_
  rw [Real.log_mul (mul_ne_zero (mul_ne_zero h16.ne' hR₀.ne') (pow_ne_zero _ hD₀.ne')) hU₀.ne',
    Real.log_mul (mul_ne_zero h16.ne' hR₀.ne') (pow_ne_zero _ hD₀.ne'),
    Real.log_mul h16.ne' hR₀.ne', Real.log_pow, Nat.cast_ofNat]

/-- Every positive-coefficient sieve form at index `t ≥ U` has logarithm
at least `log U`, since its value is at least `t`. -/
private theorem larsen_form_log_ge {D R U c d t : ℕ} (hD : 0 < D) (hR : 0 < R) (hU : 0 < U)
    (hd : 0 < d) (ht : U ≤ t) :
    Real.log U ≤ Real.log (AnalyticNumberTheory.AGP.larsenForm D R c d t) := by
  apply Real.log_le_log (Nat.cast_pos.mpr hU)
  apply Nat.cast_le.mpr
  have h₁ : t ≤ 2 * D * t + c :=
    (Nat.le_mul_of_pos_left t (Nat.mul_pos (by decide) hD)).trans (Nat.le_add_right _ _)
  have h₂ : 2 * D * t + c ≤ 2 * R * d * (2 * D * t + c) + 1 :=
    (Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.mul_pos (by decide) hR) hd)).trans
      (Nat.le_add_right _ _)
  exact ht.trans (h₁.trans h₂)

/-- The Chebyshev bounds for the auxiliary products absorb the affine
logarithmic excess into a quarter of the log sieve length for `y ≥ 64`. -/
private theorem larsen_excess_le_log {s y D R : ℝ} (hs : 2 ≤ s) (hy : 64 ≤ y)
    (hD : Real.log D ≤ Real.log 4 * y) (hR : Real.log R ≤ Real.log 4 * y) :
    Real.log 16 + Real.log R + 2 * Real.log D + Real.log (larsenSieveLength s y) ≤
      (5 / 4) * Real.log (larsenSieveLength s y) := by
  have hy₁ : 1 ≤ y := (by norm_num only : (1 : ℝ) ≤ 64).trans hy
  have hy₀ : 0 ≤ y := zero_le_one.trans hy₁
  have hy2 : y ^ (2 : ℕ) ≤ Real.log (larsenSieveLength s y) := by
    rw [← Real.rpow_natCast]
    exact
      (Real.rpow_le_rpow_of_exponent_le hy₁ (by simpa only [Nat.cast_ofNat] using hs)).trans
        (larsen_sieve_log_bounds hy₀).1
  have hlog4 := Real.log_le_sub_one_of_pos (by norm_num only : (0 : ℝ) < 4)
  have hlog16 := Real.log_le_sub_one_of_pos (by norm_num only : (0 : ℝ) < 16)
  have hDY := mul_le_mul_of_nonneg_right hlog4 hy₀
  have hquad := mul_le_mul_of_nonneg_right hy hy₀
  nlinarith only [hD, hR, hDY, hlog16, hy, hy2, hquad]

/-- For `s ≥ 2` and `y ≥ 64`, each valid sieve form has log between
`log U` and `(5/4) * log U`, where `U` is the rounded sieve length. Both
auxiliary moduli are products of distinct primes at most `y`. -/
theorem larsen_sieve_form_log_range {s y : ℝ} (hs : 2 ≤ s) (hy : 64 ≤ y) (P S : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ (p : ℝ) ≤ y) (hS : ∀ p ∈ S, p.Prime ∧ (p : ℝ) ≤ y) :
    let D : ℕ := ∏ p ∈ P, p
    let R : ℕ := ∏ p ∈ S, p
    let U := larsenSieveLength s y
    ∀ {c d t : ℕ},
      c ≤ 2 * D →
        0 < d →
        d ≤ D →
        t ∈ Finset.Ico U (2 * U) →
        Real.log U ≤ Real.log (AnalyticNumberTheory.AGP.larsenForm D R c d t) ∧
          Real.log (AnalyticNumberTheory.AGP.larsenForm D R c d t) ≤ (5 / 4) * Real.log U := by
  intro D R U c d t hc hd hdD ht
  have hD : 0 < D := Finset.prod_pos (fun p hp ↦ (hP p hp).1.pos)
  have hR : 0 < R := Finset.prod_pos (fun p hp ↦ (hS p hp).1.pos)
  have hU : 0 < U := Nat.cast_pos.mp ((Real.exp_pos (y ^ s)).trans_le (Nat.le_ceil _))
  have hy₀ : 0 ≤ y := (by norm_num only : (0 : ℝ) ≤ 64).trans hy
  have hcap :=
    larsen_log_affine_bound (Nat.one_le_cast.mpr hD) (Nat.one_le_cast.mpr hR)
      (Nat.one_le_cast.mpr hU)
  have hlogD : Real.log D ≤ Real.log 4 * y := by
    rw [show (D : ℝ) = ∏ p ∈ P, (p : ℝ) from Nat.cast_prod id P]
    exact larsen_log_prime_product P hy₀ hP
  have hlogR : Real.log R ≤ Real.log 4 * y := by
    rw [show (R : ℝ) = ∏ p ∈ S, (p : ℝ) from Nat.cast_prod id S]
    exact larsen_log_prime_product S hy₀ hS
  refine ⟨larsen_form_log_ge hD hR hU hd (Finset.mem_Ico.mp ht).1, ?_⟩
  simp only [AnalyticNumberTheory.AGP.larsenForm, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_one]
  exact
    (le_abs_self _).trans
      ((larsen_sieve_log_bound hc hdD ht).trans
        (hcap.trans (larsen_excess_le_log hs hy hlogD hlogR)))

/-- For a positive growth rate, the rounded pair budget eventually exceeds any fixed
real threshold. This absorbs the threshold in the Gaussian subset count. -/
theorem larsen_pair_budget_ge {α : ℝ} (hα : 0 < α) (b : ℝ) :
    ∀ᶠ y : ℝ in Filter.atTop, b ≤ Real.exp (α * (y / Real.log y)) := by
  have hb : 0 < max 1 b := zero_lt_one.trans_le (le_max_left _ _)
  filter_upwards [larsen_pow_le_exp 0 hα (inv_pos.mpr hb)] with y hy
  rw [pow_zero] at hy
  have h := mul_le_mul_of_nonneg_left hy hb.le
  rw [mul_one, ← mul_assoc, mul_inv_cancel₀ hb.ne', one_mul] at h
  exact (le_max_right _ _).trans h

/-- The lower bound on the rounded pair budget holds for every sufficiently
large sieve parameter as soon as its exponential coefficient is positive. -/
theorem larsen_pair_budget_eventually {α : ℝ} (hα : 0 < α) :
    ∀ᶠ y : ℝ in Filter.atTop, 60 ≤ Real.exp (α * (y / Real.log y)) := by
  exact larsen_pair_budget_ge hα 60

/-- For the rounded Larsen length and auxiliary products of primes up to
`y`, the common affine-form logarithm is eventually bounded by `y^(m+1)`. -/
theorem larsen_log_affine_eventually {s : ℝ} (hs : 2 ≤ s) (m : ℕ) (hm : s + 1 ≤ (m : ℝ)) :
    ∀ᶠ y : ℝ in Filter.atTop,
      ∀ (P S : Finset ℕ),
        (∀ p ∈ P, p.Prime ∧ (p : ℝ) ≤ y) →
          (∀ p ∈ S, p.Prime ∧ (p : ℝ) ≤ y) →
          Real.log (8 * (∏ p ∈ S, (p : ℝ)) * (∏ p ∈ P, (p : ℝ)) ^ 2 * larsenSieveLength s y + 1) ≤
            y ^ (m + 1) := by
  filter_upwards [larsen_sieve_length_bounds (α := 0) hs m hm,
    Filter.eventually_ge_atTop (32 : ℝ)] with y hlen hy
  dsimp only at hlen
  intro P S hP hS
  have hy₀ : 0 ≤ y := (by norm_num only : (0 : ℝ) ≤ 32).trans hy
  have hy₁ : 1 ≤ y := (by norm_num only : (1 : ℝ) ≤ 32).trans hy
  have hU : (1 : ℝ) ≤ larsenSieveLength s y := by simpa only [zero_mul, Real.exp_zero] using hlen.1
  have hD : 1 ≤ ∏ p ∈ P, (p : ℝ) := by
    rw [← Nat.cast_prod]
    exact
      Nat.one_le_cast.mpr (Finset.one_le_prod (s := P) (f := id) (fun p hp ↦ (hP p hp).1.one_le))
  have hR : 1 ≤ ∏ p ∈ S, (p : ℝ) := by
    rw [← Nat.cast_prod]
    exact
      Nat.one_le_cast.mpr (Finset.one_le_prod (s := S) (f := id) (fun p hp ↦ (hS p hp).1.one_le))
  have hlog4 := Real.log_le_sub_one_of_pos (by norm_num only : (0 : ℝ) < 4)
  have hlog16 := Real.log_le_sub_one_of_pos (by norm_num only : (0 : ℝ) < 16)
  have hD' := larsen_log_prime_product P hy₀ hP
  have hR' := larsen_log_prime_product S hy₀ hS
  have hlog4y := mul_le_mul_of_nonneg_right hlog4 hy₀
  have hm₁ : 1 ≤ m := by exact_mod_cast (show (1 : ℝ) ≤ m by linarith only [hs, hm])
  have hyp : y ≤ y ^ m := by simpa only [pow_one] using pow_le_pow_right₀ hy₁ hm₁
  have hmul := mul_le_mul_of_nonneg_left hy (pow_nonneg hy₀ m)
  refine (larsen_log_affine_bound hD hR hU).trans ?_
  rw [pow_succ]
  nlinarith only [hlog16, hlog4y, hD', hR', hlen.2.2, hyp, hmul, hy]

/-- A single exponential window removes resonant indices from all pairs
of a divisor block at a fixed residue. The sieve lower bound loses at
most the stated factor, and the window works for every allowed prefix. -/
theorem larsen_exp_sieve_supply {ι : Type*} (J M m : ℕ) {s α γ δ k e u ξ : ℝ} (hs : 2 ≤ s)
    (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hk : γ + δ < k) (he : k < e) (hdecay : e + δ < α / 2)
    (hmesh : k + e < u) (hξ : 0 < ξ) (hm : s + 1 ≤ (m : ℝ)) :
    ∀ᶠ y : ℝ in Filter.atTop,
      let U := larsenSieveLength s y
      let z := y / Real.log y
      let W := Real.exp (((k + γ + δ) / 2) * z)
      let ε := Real.exp (-(e * z)) / 4
      ∀ (I : Finset ℕ) (pairs : Finset ι) (P S : Finset ℕ) (c : ℕ) (d b : ι → ℕ),
        let D := P.prod id
        let R := S.prod id
        pairs.card = J →
          (∀ p ∈ P, p.Prime ∧ (p : ℝ) ≤ y) →
            (∀ p ∈ S, p.Prime ∧ (p : ℝ) ≤ y) →
              c ≤ 2 * D →
                (∀ p ∈ pairs, 0 < b p ∧ b p < d p ∧ d p ≤ D ∧ 1 ≤ Real.log ((d p : ℝ) / b p)) →
                  I ⊆ Finset.Ico U (2 * U) →
                    ξ * U / Real.log U ^ M ≤ I.card →
                      let clean (t : ℕ) := ∀ p ∈ pairs, ¬LarsenFormResonant D R c (d p) (b p) W ε t
                      let : DecidablePred clean := Classical.decPred _
                      ξ * U / (2 * y ^ (m * M)) ≤ ((I.filter clean).card : ℝ) := by
  have hk₀ : 0 < k := (add_nonneg hγ hδ).trans_lt hk
  have hu : 2 * k < u := by linarith only [he, hmesh]
  filter_upwards [larsen_exp_window_eventually hs hγ hδ hk he hdecay hmesh m (m + 1) hm,
    larsen_exp_modes_nonresonant (ι := ι) J (m + 1) (m * M) hk₀ hu he hξ,
    larsen_log_affine_eventually hs m hm, larsen_sieve_length_bounds (α := u) hs m hm,
    Filter.eventually_ge_atTop (2 : ℝ)] with y Hwindow Hfilter Hlog Hlen hy
  intro U z W ε I pairs P S c d b D R hJ hP hS hc hp hI hsupply
  let E := Real.exp (-(e * z))
  let K : ℕ := ⌈W * y ^ (m + 1) + ε⌉₊
  let A := Real.log (8 * (R : ℝ) * D ^ 2 * U + 1)
  obtain ⟨hW, hε₀, hε, hmode, hK, hU, hwidth, _⟩ := Hwindow
  have hD : 0 < D := Finset.prod_pos (fun p hpP ↦ (hP p hpP).1.pos)
  have hR : 0 < R := Finset.prod_pos (fun p hpS ↦ (hS p hpS).1.pos)
  have hD₁ : (1 : ℝ) ≤ D := Nat.one_le_cast.mpr hD
  have hR₁ : (1 : ℝ) ≤ R := Nat.one_le_cast.mpr hR
  have hU₀ : (0 : ℝ) < U := (Real.exp_pos _).trans_le hU
  have hU₁ : (1 : ℝ) ≤ U := by exact_mod_cast (Nat.cast_pos.mp hU₀)
  have hstep : 0 < 2 * (D : ℝ) := mul_pos zero_lt_two (Nat.cast_pos.mpr hD)
  have hY : 1 ≤ 2 * (D : ℝ) * U := by
    have h := mul_le_mul (show (1 : ℝ) ≤ 2 * D by linarith only [hD₁]) hU₁ zero_le_one hstep.le
    simpa only [one_mul] using h
  have hA : 0 ≤ A :=
    Real.log_nonneg
      (le_add_of_nonneg_left
        (mul_nonneg
          (mul_nonneg (mul_nonneg (by norm_num only) (Nat.cast_nonneg R)) (sq_nonneg (D : ℝ)))
          hU₀.le))
  have hAP : A ≤ y ^ (m + 1) := by
    simpa only [A, D, R, U, Nat.cast_prod, id_eq] using Hlog P S hP hS
  have hmode' : W * A + ε ≤ (K : ℝ) :=
    (add_le_add (mul_le_mul_of_nonneg_left hAP hW) le_rfl).trans hmode
  have hslopes (p : ι) (hmem : p ∈ pairs) :
    1 ≤ 2 * (R : ℝ) * b p ∧ 2 * (R : ℝ) * b p < 2 * (R : ℝ) * d p := by
    have hb₁ : (1 : ℝ) ≤ b p := Nat.one_le_cast.mpr (hp p hmem).1
    have hR₂ : (1 : ℝ) ≤ 2 * R := by linarith only [hR₁]
    exact
      ⟨one_le_mul_of_one_le_of_one_le hR₂ hb₁,
        mul_lt_mul_of_pos_left (Nat.cast_lt.mpr (hp p hmem).2.1)
          (mul_pos zero_lt_two (Nat.cast_pos.mpr hR))⟩
  have hgap (p : ι) (hmem : p ∈ pairs) :
    (Real.log ((2 * (R : ℝ) * d p) / (2 * (R : ℝ) * b p)))⁻¹ ≤ y ^ (m + 1) := by
    rw [larsen_sieve_slope_ratio hR]
    exact
      ((inv_le_one₀ (zero_lt_one.trans_le (hp p hmem).2.2.2)).mpr (hp p hmem).2.2.2).trans
        (one_le_pow₀ (one_le_two.trans hy))
  have heq : (2 * (D : ℝ) * U) / (2 * D) = U := mul_div_cancel_left₀ _ hstep.ne'
  have hsup' : ξ * U / y ^ (m * M) ≤ I.card :=
    larsen_sieve_supply_of_log Hlen.2.1 Hlen.2.2 (mul_nonneg hξ.le hU₀.le) hsupply
  have h :=
    Hfilter I pairs K (fun p ↦ 2 * (R : ℝ) * d p) (fun p ↦ 2 * (R : ℝ) * b p) hJ hslopes hY hstep hW
      hε₀ hε hA hmode' hAP hgap hK (heq.symm ▸ hU) (hwidth D hD)
      (show E ≤ Real.exp (-(e * z)) from le_rfl) (fun t ht ↦ larsen_sieve_lift_mem hc (hI ht))
      (fun p hmem t ht ↦
        ⟨larsen_sieve_log_bound hc (hp p hmem).2.2.1 (hI ht),
          larsen_sieve_log_bound hc ((hp p hmem).2.1.le.trans (hp p hmem).2.2.1) (hI ht)⟩)
      (heq.symm ▸ hsup')
  dsimp only at h
  rw [heq] at h
  exact larsen_form_clean_convert I pairs D R c d b W ε h

/-- The losses from residue selection, resonance removal and integer
rounding are absorbed by the excess exponential rate of the divisor
blocks. A single residue and sieve index then serve at least four times
the nominal pair budget. -/
theorem larsen_common_sieve_eventually {ι : Type*} {α β ξ : ℝ} (hα : 0 < α) (hβ : α < β)
    (hξ : 0 < ξ) (d : ℕ) (sieve : ℝ → ℕ)
    (hlen₀ : ∀ᶠ y : ℝ in Filter.atTop, Real.exp (β * (y / Real.log y)) ≤ (sieve y : ℝ)) :
    ∀ᶠ y : ℝ in Filter.atTop,
      let z := y / Real.log y
      let U := sieve y
      let T := Real.exp (α * z)
      ∀ (I : Finset ι) (G : ι → Finset ℕ) (F : ι → ℕ → Finset ℕ) (D : ℕ),
        4 ≤ D →
          Real.exp (β * z) ≤ I.card →
          (∀ i ∈ I, G i ⊆ Finset.range (2 * D) ∧ (D : ℝ) / 2 ≤ (G i).card) →
          (∀ i ∈ I, ∀ c ∈ G i, F i c ⊆ Finset.Ico U (2 * U) ∧ ξ * U / (2 * y ^ d) ≤ (F i c).card) →
          ∃ c < 2 * D,
            ∃ t ∈ Finset.Ico U (2 * U),
              ∃ J ⊆ I, 4 * ⌊T⌋₊ ≤ J.card ∧ ∀ i ∈ J, c ∈ G i ∧ t ∈ F i c := by
  have hβ₀ := hα.trans hβ
  filter_upwards [hlen₀, larsen_pow_le_exp d hβ₀ (δ := ξ / 4) (div_pos hξ (by norm_num only)),
    larsen_pow_le_exp d (sub_pos.mpr hβ) (δ := ξ / 128) (div_pos hξ (by norm_num only)),
    Filter.eventually_ge_atTop (2 : ℝ)] with y hlen hpoly hgap hy
  intro z U T I G F D hD hcount hG hF
  let r : ℕ := ⌊(D : ℝ) / 2⌋₊
  let q : ℝ := ξ * U / (2 * y ^ d)
  let n : ℕ := ⌊q⌋₊
  have hY : 0 < y ^ d := pow_pos (zero_lt_two.trans_le hy) _
  have hU₀ : (0 : ℝ) < U := (Real.exp_pos _).trans_le hlen
  have hU : 0 < U := Nat.cast_pos.mp hU₀
  have hD₀ : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  have hq : 2 ≤ q := by
    change (2 : ℝ) ≤ ξ * U / (2 * y ^ d)
    apply (le_div_iff₀ (mul_pos zero_lt_two hY)).mpr
    have h := hpoly.trans (mul_le_mul_of_nonneg_left hlen (div_nonneg hξ.le (by norm_num only)))
    linarith only [h]
  have hr : (D : ℝ) / 4 ≤ r := by
    have h := Nat.lt_floor_add_one ((D : ℝ) / 2)
    have hD' : (4 : ℝ) ≤ D := by exact_mod_cast hD
    change (D : ℝ) / 4 ≤ (⌊(D : ℝ) / 2⌋₊ : ℝ)
    linarith only [h, hD']
  have hn : q / 2 ≤ n := by
    have h := Nat.lt_floor_add_one q
    change q / 2 ≤ (⌊q⌋₊ : ℝ)
    linarith only [h, hq]
  have hcoef : (128 * y ^ d) * T ≤ ξ * Real.exp (β * z) := by
    calc
      _ ≤ (128 * ((ξ / 128) * Real.exp ((β - α) * z))) * T :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgap (by norm_num only))
          (Real.exp_pos _).le
      _ = _ := by
        rw [← mul_assoc 128, mul_div_cancel₀ _ (by norm_num only : (128 : ℝ) ≠ 0)]
        change (ξ * Real.exp ((β - α) * z)) * Real.exp (α * z) = _
        rw [mul_assoc, ← Real.exp_add, ← add_mul, sub_add_cancel]
  have hDq : 0 ≤ (D : ℝ) / 4 := div_nonneg hD₀ (by norm_num only)
  have hsize :
    (Finset.range (2 * D)).card * (Finset.Ico U (2 * U)).card * (4 * ⌊T⌋₊) ≤ I.card * (r * n) := by
    rw [Finset.card_range, Nat.card_Ico, two_mul U, Nat.add_sub_cancel]
    have hc : (⌊T⌋₊ : ℝ) ≤ T := Nat.floor_le (Real.exp_pos _).le
    have hm₀ : 0 ≤ (2 * (D : ℝ)) * U := mul_nonneg (mul_nonneg zero_le_two hD₀) hU₀.le
    have hreal : (2 * (D : ℝ)) * U * (4 * (⌊T⌋₊ : ℝ)) ≤ (I.card : ℝ) * ((r : ℝ) * n) := by
      calc
        _ ≤ (2 * (D : ℝ)) * U * (4 * T) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc (by norm_num only)) hm₀
        _ ≤ Real.exp (β * z) * ((D : ℝ) / 4 * (q / 2)) := by
          change _ ≤ Real.exp (β * z) * ((D : ℝ) / 4 * ((ξ * U / (2 * y ^ d)) / 2))
          rw [div_div, ← mul_div_assoc _ (ξ * U), ← mul_div_assoc,
            le_div_iff₀ (mul_pos (mul_pos zero_lt_two hY) zero_lt_two)]
          have ht := mul_le_mul_of_nonneg_right hcoef (mul_nonneg hD₀ hU₀.le)
          linarith only [ht]
        _ ≤ _ :=
          mul_le_mul hcount
            (mul_le_mul hr hn (half_pos (zero_lt_two.trans_le hq)).le (Nat.cast_nonneg r))
            (mul_nonneg hDq (half_pos (zero_lt_two.trans_le hq)).le) (Nat.cast_nonneg _)
    exact_mod_cast hreal
  have hC : (Finset.range (2 * D)).Nonempty :=
    ⟨0, Finset.mem_range.mpr (Nat.mul_pos (by decide) ((by decide : 0 < 4).trans_le hD))⟩
  have hI : (Finset.Ico U (2 * U)).Nonempty :=
    ⟨U,
      Finset.mem_Ico.mpr
        ⟨le_rfl, by
          rw [two_mul]; exact Nat.lt_add_of_pos_right hU⟩⟩
  obtain ⟨c, hc, t, ht, J, hJI, hJ, hj⟩ :=
    AnalyticNumberTheory.AGP.larsen_common_sieve_parameter I _ _ G F hC hI
      (fun i hi ↦ ⟨(hG i hi).1, Nat.floor_le_of_le (hG i hi).2⟩)
      (fun i hi c hc ↦ ⟨(hF i hi c hc).1, Nat.floor_le_of_le (hF i hi c hc).2⟩) hsize
  exact ⟨c, Finset.mem_range.mp hc, t, ht, J, hJI, hJ, hj⟩

/-- Take both auxiliary factors directly as products of primes up to `y`.
The common logarithm bound used in the windowed supply theorem can then
be chosen to be `y^(m+1)`. -/
theorem larsen_prime_product_nonresonant {ι : Type*} (N w q M m : ℕ) {s α γ : ℝ} (hs : 2 ≤ s)
    (hm : s + 1 ≤ (m : ℝ)) (hα : 0 < α) (hγ : 0 < γ) :
    ∀ᶠ y : ℝ in Filter.atTop,
      let U := larsenSieveLength s y
      ∀ (I : Finset ℕ) (pairs : Finset ι) (P S : Finset ℕ) (c : ℕ) (d e : ι → ℕ) {W L Q : ℝ},
        let D := ∏ p ∈ P, p
        let R := ∏ p ∈ S, p
        pairs.card = N →
          (∀ p ∈ P, p.Prime ∧ (p : ℝ) ≤ y) →
            (∀ p ∈ S, p.Prime ∧ (p : ℝ) ≤ y) →
              c ≤ 2 * D →
                (∀ p ∈ pairs, 0 < e p ∧ e p < d p ∧ d p ≤ D) →
                  0 ≤ W →
                    W ≤ y ^ w →
                      0 ≤ L →
                        L ≤ y ^ q →
                          Real.exp (6 * (α * (y / Real.log y))) ≤ Q →
                            (∀ p ∈ pairs, (Real.log ((d p : ℝ) / e p))⁻¹ ≤ y ^ (w + (m + 1) + 1)) →
                              I ⊆ Finset.Ico U (2 * U) →
                                γ * U / Real.log U ^ M ≤ I.card →
                                  let ε := 8 * Real.sqrt (L / Q)
                                  let clean (t : ℕ) :=
                                    ∀ p ∈ pairs, ¬LarsenFormResonant D R c (d p) (e p) W ε t
                                  letI : DecidablePred clean := Classical.decPred _
                                  γ * U / (2 * y ^ (m * M)) ≤ ((I.filter clean).card : ℝ) := by
  filter_upwards [larsen_windowed_sieve_nonresonant (ι := ι) N w (m + 1) q M m hs hm hα hγ,
    larsen_log_affine_eventually hs m hm] with y H Hlog
  dsimp only at H ⊢
  intro I pairs P S c d e W L Q hN hP hS hc hp hW₀ hW hL₀ hL hQ hgap hI hsup
  have hD : 0 < ∏ p ∈ P, p := Finset.prod_pos (fun p hp ↦ (hP p hp).1.pos)
  have hR : 0 < ∏ p ∈ S, p := Finset.prod_pos (fun p hp ↦ (hS p hp).1.pos)
  have hlog := Hlog P S hP hS
  rw [← Nat.cast_prod, ← Nat.cast_prod] at hlog
  exact H I pairs _ _ c d e hN hD hR hc hp hW₀ hW hL₀ hL hQ hlog le_rfl hgap hI hsup

/-- The maximum affine slope `4 * R * D^2` is eventually below any fixed
positive power of the rounded sieve length when both auxiliary factors
are products of primes at most `y`. -/
theorem larsen_max_slope_subpower {s η : ℝ} (hs : 2 ≤ s) (hη : 0 < η) :
    ∀ᶠ y : ℝ in Filter.atTop,
      ∀ (P S : Finset ℕ),
        (∀ p ∈ P, p.Prime ∧ (p : ℝ) ≤ y) →
          (∀ p ∈ S, p.Prime ∧ (p : ℝ) ≤ y) →
          4 * (∏ p ∈ S, (p : ℝ)) * (∏ p ∈ P, (p : ℝ)) ^ 2 ≤ (larsenSieveLength s y : ℝ) ^ η := by
  filter_upwards [Filter.eventually_ge_atTop (max 1 (12 / η))] with y hy
  intro P S hP hS
  have hy₁ := (le_max_left _ _).trans hy
  have hy₀ := zero_le_one.trans hy₁
  have hyη := (div_le_iff₀ hη).mp ((le_max_right _ _).trans hy)
  have hU : Real.exp (y ^ s) ≤ (larsenSieveLength s y : ℝ) := Nat.le_ceil _
  have hU₀ := (Real.exp_pos _).trans_le hU
  have hlogU : y ^ s ≤ Real.log (larsenSieveLength s y : ℝ) := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hU
  have hD' : 0 < ∏ p ∈ P, (p : ℝ) := Finset.prod_pos (fun p hp ↦ Nat.cast_pos.mpr (hP p hp).1.pos)
  have hR' : 0 < ∏ p ∈ S, (p : ℝ) := Finset.prod_pos (fun p hp ↦ Nat.cast_pos.mpr (hS p hp).1.pos)
  have h4 : (0 : ℝ) < 4 := by norm_num only
  apply
    (Real.log_le_log_iff (mul_pos (mul_pos h4 hR') (pow_pos hD' 2)) (Real.rpow_pos_of_pos hU₀ _)).mp
  rw [Real.log_mul (mul_ne_zero h4.ne' hR'.ne') (pow_ne_zero _ hD'.ne'),
    Real.log_mul h4.ne' hR'.ne', Real.log_pow, Nat.cast_ofNat, Real.log_rpow hU₀]
  have hlog4 := Real.log_le_sub_one_of_pos h4
  have hlog4y := mul_le_mul_of_nonneg_right hlog4 hy₀
  have hD := larsen_log_prime_product P hy₀ hP
  have hR := larsen_log_prime_product S hy₀ hS
  have hpow : y ^ (2 : ℕ) ≤ y ^ s := by
    rw [← Real.rpow_natCast, Nat.cast_ofNat]
    exact Real.rpow_le_rpow_of_exponent_le hy₁ hs
  have hscale := mul_le_mul_of_nonneg_left (hpow.trans hlogU) hη.le
  have hlin := mul_le_mul_of_nonneg_left hyη hy₀
  nlinarith only [hlog4, hlog4y, hD, hR, hscale, hlin, hy₁]

/-- A pair free of unit-lattice resonance also avoids simultaneous
resonance at a nonzero lattice spacing. Divide the frequency and the
window by that spacing, accounting for its sign with absolute values. -/
theorem larsen_form_pair_separated {D R c d e t : ℕ} {ω β W ε δ : ℝ} (hβ : β ≠ 0)
    (hW : |ω| ≤ W * |β|) (hε : ε ≤ δ * |β|) (hclean : ¬LarsenFormResonant D R c d e W δ t) (j k : ℤ)
    (hj : j ≠ 0) (hk : k ≠ 0) :
    ε ≤ |ω * Real.log (AnalyticNumberTheory.AGP.larsenForm D R c d t) - (j : ℝ) * β| ∨
      ε ≤ |ω * Real.log (AnalyticNumberTheory.AGP.larsenForm D R c e t) - (k : ℝ) * β| := by
  have hβ₀ := abs_pos.mpr hβ
  have hω' : |ω / β| ≤ W := by
    rw [abs_div]; exact (div_le_iff₀ hβ₀).mpr hW
  have hwindow {x : ℝ} {i : ℤ} (hx : |ω * x - (i : ℝ) * β| < ε) : |ω / β * x - (i : ℝ)| ≤ δ := by
    rw [show ω / β * x - (i : ℝ) = (ω * x - (i : ℝ) * β) / β by
        rw [sub_div, mul_div_cancel_right₀ _ hβ, div_mul_eq_mul_div]]
    rw [abs_div]
    exact (div_le_iff₀ hβ₀).mpr (hx.le.trans hε)
  by_contra! hboth
  exact hclean ⟨ω / β, j, k, hω', hj, hk, hwindow hboth.1, hwindow hboth.2⟩

/-- On a finite collection of selected sieve pairs, control the proportion
of resonant endpoints throughout Larsen's lower frequency band. The two
ends of each pair use the same residue and sieve index. -/
theorem larsen_sieve_resonant_half {ι : Type*} (I : Finset ι) (D R : ℕ) (c d e t : ι → ℕ) {q₀ : ℕ}
    {ω β W δ lam N Φ : ℝ} (h₀ : 1 < q₀) (hβ : β ≠ 0) (hlam : 0 < lam) (hN : 0 < N)
    (hband : 2 / (lam * Real.log q₀) ≤ |ω|) (hW : |ω| ≤ W * |β|)
    (hbound : 64 * lam ^ 2 * Real.log Φ ≤ N) (hδ : 8 * Real.sqrt (Real.log Φ / N) ≤ δ * |β|)
    (hclean : ∀ i ∈ I, ¬LarsenFormResonant D R (c i) (d i) (e i) W δ (t i)) :
    let endpoint (ib : ι × Bool) :=
      AnalyticNumberTheory.AGP.larsenForm D R (c ib.1) (if ib.2 then e ib.1 else d ib.1) (t ib.1)
    ((I ×ˢ (Finset.univ : Finset Bool) : Finset _) : Set _).InjOn endpoint →
      (∀ i ∈ I, ∀ b, 0 < endpoint (i, b) ∧ q₀ ≤ endpoint (i, b) ^ 2) →
        let ε := 8 * Real.sqrt (Real.log Φ / N)
        letI : DecidablePred (fun q : ℕ ↦ ∃ j : ℤ, |ω * Real.log q - (j : ℝ) * β| < ε) :=
          Classical.decPred _
        let Q := (I ×ˢ (Finset.univ : Finset Bool)).image endpoint
        2 * (Q.filter (fun q : ℕ ↦ ∃ j : ℤ, |ω * Real.log q - (j : ℝ) * β| < ε)).card ≤ Q.card := by
  dsimp only
  intro hinj hsize
  refine
    larsen_resonant_endpoints_half I _ h₀ (larsen_radius_le_band h₀ hlam hN hbound hband) hinj hsize
      ?_
  intro i hi j k hj hk
  simpa only [ite_true, Bool.false_eq_true, ite_false] using
    larsen_form_pair_separated hβ hW hδ (hclean i hi) j k hj hk

/-- An injective endpoint map produces two distinct values per index. -/
private theorem larsen_pair_endpoints_card {ι : Type*} (I : Finset ι) (endpoint : ι × Bool → ℕ)
    (hinj : (↑(I ×ˢ (Finset.univ : Finset Bool)) : Set (ι × Bool)).InjOn endpoint) :
    ((I ×ˢ (Finset.univ : Finset Bool)).image endpoint).card = 2 * I.card := by
  rw [Finset.card_image_of_injOn hinj, Finset.card_product, Finset.card_univ, Fintype.card_bool,
    Nat.mul_comm]

/-- An injective selection of endpoint divisors gives exactly two distinct
affine values per selected sieve pair. This supplies the cardinality needed
when applying the resonance half-count to the image of the pairs. -/
theorem larsen_sieve_endpoints_card {ι : Type*} (I : Finset ι) {D R : ℕ} (c d t : ι × Bool → ℕ)
    (hR : (2 * R).Coprime D) (hd : ∀ i ∈ I ×ˢ (Finset.univ : Finset Bool), d i ∣ D)
    (hc : ∀ i ∈ I ×ˢ (Finset.univ : Finset Bool), (c i).Coprime D)
    (hi : ((I ×ˢ (Finset.univ : Finset Bool) : Finset _) : Set _).InjOn d) :
    let pairs := I ×ˢ (Finset.univ : Finset Bool)
    let endpoint := fun i ↦ AnalyticNumberTheory.AGP.larsenForm D R (c i) (d i) (t i)
    (pairs.image endpoint).card = 2 * I.card := by
  dsimp only
  have h := AnalyticNumberTheory.AGP.larsen_forms_injOn c d t hR hd hc hi
  exact larsen_pair_endpoints_card I _ h

/-- A frequency band `Ω` and a positive lower bound `B` for the lattice
spacing give one normalized exclusion test for the entire band. Each
frequency and spacing in the band then satisfies the half-count. -/
theorem larsen_sieve_band_half {ι : Type*} (I : Finset ι) (D R : ℕ) (c d e t : ι → ℕ) {q₀ : ℕ}
    {ω β Ω B lam N Φ : ℝ} (h₀ : 1 < q₀) (hB : 0 < B) (hβ : B ≤ |β|) (hlam : 0 < lam) (hN : 0 < N)
    (hband : 2 / (lam * Real.log q₀) ≤ |ω|) (hΩ : |ω| ≤ Ω) (hbound : 64 * lam ^ 2 * Real.log Φ ≤ N)
    (hclean :
      ∀ i ∈ I,
        ¬LarsenFormResonant D R (c i) (d i) (e i) (Ω / B) ((8 * Real.sqrt (Real.log Φ / N)) / B)
            (t i)) :
    let endpoint (ib : ι × Bool) :=
      AnalyticNumberTheory.AGP.larsenForm D R (c ib.1) (if ib.2 then e ib.1 else d ib.1) (t ib.1)
    ((I ×ˢ (Finset.univ : Finset Bool) : Finset _) : Set _).InjOn endpoint →
      (∀ i ∈ I, ∀ b, 0 < endpoint (i, b) ∧ q₀ ≤ endpoint (i, b) ^ 2) →
        let ε := 8 * Real.sqrt (Real.log Φ / N)
        letI : DecidablePred (fun q : ℕ ↦ ∃ j : ℤ, |ω * Real.log q - (j : ℝ) * β| < ε) :=
          Classical.decPred _
        let Q := (I ×ˢ (Finset.univ : Finset Bool)).image endpoint
        2 * (Q.filter (fun q : ℕ ↦ ∃ j : ℤ, |ω * Real.log q - (j : ℝ) * β| < ε)).card ≤ Q.card := by
  have hβ' := abs_pos.mp (hB.trans_le hβ)
  have hΩ₀ := (abs_nonneg ω).trans hΩ
  have hε₀ := mul_nonneg (by norm_num only : (0 : ℝ) ≤ 8) (Real.sqrt_nonneg (Real.log Φ / N))
  have hscale {x : ℝ} (hx : 0 ≤ x) : x ≤ x / B * |β| := by
    calc
      _ = x / B * B := (div_mul_cancel₀ _ hB.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hβ (div_nonneg hx hB.le)
  exact
    larsen_sieve_resonant_half I D R c d e t h₀ hβ' hlam hN hband (hΩ.trans (hscale hΩ₀)) hbound
      (hscale hε₀) hclean

/-- Comparable positive endpoint logs give a maximum whose log bounds
all the others and whose value is at most the square of each endpoint. -/
private theorem larsen_log_max_compare (Q : Finset ℕ) (hQ : Q.Nonempty) {L W : ℝ} (hL : 0 < L)
    (hW : W ≤ (5 / 4) * L) (hw : ∀ q ∈ Q, L ≤ Real.log q ∧ Real.log q ≤ W) :
    let q₀ := Q.max' hQ
    1 < q₀ ∧ Real.log q₀ ≤ W ∧ ∀ q ∈ Q, Real.log q ≤ Real.log q₀ ∧ 0 < q ∧ q₀ ≤ q ^ 2 := by
  intro q₀
  have hq₀ : q₀ ∈ Q := Q.max'_mem hQ
  have hgt (q : ℕ) (hq : q ∈ Q) : 1 < (q : ℝ) :=
    (Real.log_pos_iff (Nat.cast_nonneg q)).mp (hL.trans_le (hw q hq).1)
  have hp₀ : 0 < (q₀ : ℝ) := zero_lt_one.trans (hgt q₀ hq₀)
  refine ⟨Nat.one_lt_cast.mp (hgt q₀ hq₀), (hw q₀ hq₀).2, fun q hq ↦ ?_⟩
  have hp : 0 < (q : ℝ) := zero_lt_one.trans (hgt q hq)
  refine ⟨Real.log_le_log hp (Nat.cast_le.mpr (Q.le_max' q hq)), Nat.cast_pos.mp hp, ?_⟩
  have hlog : Real.log q₀ ≤ Real.log ((q : ℝ) ^ 2) := by
    rw [Real.log_pow, Nat.cast_ofNat]
    linarith only [(hw q₀ hq₀).2, (hw q hq).1, hL, hW]
  have hle := (Real.log_le_log_iff hp₀ (pow_pos hp 2)).mp hlog
  exact_mod_cast hle

/-- A real log cutoff at most twice the minimum log excludes the zero resonance
for every endpoint above the corresponding low frequency edge. -/
private theorem larsen_real_band_gap {L W u ε l x : ℝ} (hW : 0 < W) (hl : 0 < l) (hL : 0 < L)
    (hWx : W ≤ 2 * L) (hx : L ≤ x) (hε : ε ≤ 1 / l) (hu : 2 / (l * W) ≤ |u|) : ε ≤ |u * x| := by
  have hg := (div_le_iff₀ (mul_pos hl hW)).mp hu
  have hmul :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hWx.trans (mul_le_mul_of_nonneg_left hx (by norm_num only)))
        hl.le)
      (abs_nonneg u)
  rw [abs_mul, abs_of_nonneg (hL.le.trans hx)]
  apply hε.trans ((div_le_iff₀ hl).mpr ?_)
  nlinarith only [hg, hmul]

/-- Count at most one resonant endpoint per sieve pair when the lower frequency
edge uses a real log bound and the separation condition handles nonzero multiples. -/
private theorem larsen_sieve_half_real_cutoff {ι : Type*} (I : Finset ι) (D R : ℕ) (c d e t : ι → ℕ)
    {L W u ε l β Ω δ : ℝ} (hL : 0 < L) (hW : 0 < W) (hWL : W ≤ 2 * L) (hl : 0 < l) (hβ : β ≠ 0)
    (hΩ : |u| ≤ Ω * |β|) (hδ : ε ≤ δ * |β|) (hε : ε ≤ 1 / l) (hu : 2 / (l * W) ≤ |u|)
    (hclean : ∀ i ∈ I, ¬LarsenFormResonant D R (c i) (d i) (e i) Ω δ (t i)) :
    let endpoint (ib : ι × Bool) :=
      AnalyticNumberTheory.AGP.larsenForm D R (c ib.1) (if ib.2 then e ib.1 else d ib.1) (t ib.1)
    ((I ×ˢ (Finset.univ : Finset Bool) : Finset _) : Set _).InjOn endpoint →
      (∀ i ∈ I, ∀ b, L ≤ Real.log (endpoint (i, b))) →
        letI : DecidablePred (fun q : ℕ ↦ ∃ j : ℤ, |u * Real.log q - (j : ℝ) * β| < ε) :=
          Classical.decPred _
        let Q := (I ×ˢ (Finset.univ : Finset Bool)).image endpoint
        2 * (Q.filter (fun q : ℕ ↦ ∃ j : ℤ, |u * Real.log q - (j : ℝ) * β| < ε)).card ≤ Q.card := by
  intro endpoint hinj hlog
  let : DecidablePred (fun q : ℕ ↦ ∃ j : ℤ, |u * Real.log q - (j : ℝ) * β| < ε) :=
    Classical.decPred _
  apply bad_endpoints_at_most_half I endpoint _ hinj
  rintro i hi ⟨⟨j, hj⟩, ⟨k, hk⟩⟩
  have hn (b : Bool) (z : ℤ) (hz : |u * Real.log (endpoint (i, b)) - (z : ℝ) * β| < ε) : z ≠ 0 := by
    rintro rfl
    rw [Int.cast_zero, zero_mul, sub_zero] at hz
    exact (larsen_real_band_gap hW hl hL hWL (hlog i hi b) hε hu).not_gt hz
  have ho := larsen_form_pair_separated hβ hΩ hδ (hclean i hi) j k (hn false j hj) (hn true k hk)
  have hsep :
    ε ≤ |u * Real.log (endpoint (i, false)) - (j : ℝ) * β| ∨
      ε ≤ |u * Real.log (endpoint (i, true)) - (k : ℝ) * β| := by
    simpa only [endpoint, ite_true, Bool.false_eq_true, ite_false] using ho
  exact hsep.elim (fun h ↦ h.not_gt hj) (fun h ↦ h.not_gt hk)

/-- The squared Gaussian size condition bounds the resonance radius by the reciprocal
of the exponent. -/
private theorem larsen_radius_le_inv {l N Φ : ℝ} (hl : 0 < l) (hN : 0 < N)
    (h : 64 * l ^ 2 * Real.log Φ ≤ N) : 8 * Real.sqrt (Real.log Φ / N) ≤ 1 / l := by
  have hc : 0 < 8 * l := mul_pos (by norm_num only) hl
  have hs : Real.sqrt (Real.log Φ / N) ≤ (8 * l)⁻¹ := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨inv_nonneg.mpr hc.le, (div_le_iff₀ hN).2 ?_⟩
    rw [inv_pow, inv_mul_eq_div]
    apply (le_div_iff₀ (sq_pos_of_pos hc)).2
    calc
      _ = 64 * l ^ 2 * Real.log Φ := by ring
      _ ≤ _ := h
  calc
    _ ≤ 8 * (8 * l)⁻¹ := mul_le_mul_of_nonneg_left hs (by norm_num only)
    _ = _ := by
      rw [mul_inv_rev]; norm_num only; ring

/-- For selected sieve pairs with logs at least `L`, the middle-band half-count holds
from the lower edge defined by any positive `W ≤ 2 * L`. This lets every selected prefix
use the same log cutoff in the Gaussian estimate and the product interval. -/
theorem larsen_sieve_uniform_band {ι : Type*} (I : Finset ι) (D R : ℕ) (c d e t : ι → ℕ) {l : ℕ}
    (hl : 0 < l) {L W Ω Φ : ℝ} (hL : 0 < L) (hW : 0 < W) (hWL : W ≤ 2 * L) (hI : I.Nonempty)
    (hclean :
      ∀ i ∈ I,
        ¬LarsenFormResonant D R (c i) (d i) (e i) (Ω / (2 * Real.pi / l))
            ((8 * Real.sqrt (Real.log Φ / ↑(2 * I.card))) / (2 * Real.pi / l)) (t i)) :
    let pairs := I ×ˢ (Finset.univ : Finset Bool)
    let endpoint (ib : ι × Bool) :=
      AnalyticNumberTheory.AGP.larsenForm D R (c ib.1) (if ib.2 then e ib.1 else d ib.1) (t ib.1)
    let Q := pairs.image endpoint
    (↑pairs : Set (ι × Bool)).InjOn endpoint →
      (∀ q ∈ Q, L ≤ Real.log q) →
        64 * (l : ℝ) ^ 2 * Real.log Φ ≤ Q.card →
          let low := 2 / ((l : ℝ) * W)
          ∀ u ∈ Set.Icc (-Ω) Ω \ Set.Icc (-low) low,
            let ε := 8 * Real.sqrt (Real.log Φ / Q.card)
            let bad (p : ℕ) := ∃ j : ℤ, |u * Real.log p - (j : ℝ) * (2 * Real.pi / l)| < ε
            let : DecidablePred bad := Classical.decPred _
            2 * (Q.filter bad).card ≤ Q.card := by
  intro pairs endpoint Q hinj hw hbound low u hu
  have hcard : Q.card = 2 * I.card := larsen_pair_endpoints_card I endpoint hinj
  have hN : (0 : ℝ) < Q.card := by
    rw [hcard]
    exact Nat.cast_pos.mpr (Nat.mul_pos (by decide) (Finset.card_pos.mpr hI))
  have hl' : (0 : ℝ) < l := Nat.cast_pos.mpr hl
  have hβ : 0 < (2 * Real.pi / l : ℝ) := div_pos (mul_pos (by norm_num only) Real.pi_pos) hl'
  have hgap : low ≤ |u| := (lt_of_not_ge fun h ↦ hu.2 (abs_le.mp h)).le
  have hw' : |u| ≤ Ω / (2 * Real.pi / l) * |2 * Real.pi / l| := by
    rw [abs_of_pos hβ, div_mul_cancel₀ _ hβ.ne']
    exact abs_le.mpr hu.1
  have hδ :
    8 * Real.sqrt (Real.log Φ / Q.card) ≤
      (8 * Real.sqrt (Real.log Φ / Q.card)) / (2 * Real.pi / l) * |2 * Real.pi / l| := by
    rw [abs_of_pos hβ, div_mul_cancel₀ _ hβ.ne']
  exact
    larsen_sieve_half_real_cutoff I D R c d e t hL hW hWL hl' hβ.ne' hw' hδ
      (larsen_radius_le_inv hl' hN hbound) hgap
      (by
        rw [hcard]; exact hclean)
      hinj
      (fun i hi b ↦
        hw _ (Finset.mem_image_of_mem _ (Finset.mem_product.mpr ⟨hi, Finset.mem_univ _⟩)))

/-- For nonresonant sieve pairs with comparable endpoint logs, choose the
largest endpoint. The half-count holds from the low-band edge at its log
through the given upper frequency, with the same log bound used in the
Gaussian scale. -/
theorem larsen_sieve_middle_band {ι : Type*} (I : Finset ι) (D R : ℕ) (c d e t : ι → ℕ) {l : ℕ}
    (hl : 0 < l) {L Ω Φ : ℝ} (hL : 0 < L) (hI : I.Nonempty)
    (hclean :
      ∀ i ∈ I,
        ¬LarsenFormResonant D R (c i) (d i) (e i) (Ω / (2 * Real.pi / l))
            ((8 * Real.sqrt (Real.log Φ / ↑(2 * I.card))) / (2 * Real.pi / l)) (t i)) :
    let pairs := I ×ˢ (Finset.univ : Finset Bool)
    let endpoint (ib : ι × Bool) :=
      AnalyticNumberTheory.AGP.larsenForm D R (c ib.1) (if ib.2 then e ib.1 else d ib.1) (t ib.1)
    let Q := pairs.image endpoint
    (↑pairs : Set (ι × Bool)).InjOn endpoint →
      (∀ q ∈ Q, L ≤ Real.log q ∧ Real.log q ≤ (5 / 4) * L) →
        64 * (l : ℝ) ^ 2 * Real.log Φ ≤ Q.card →
          ∃ q₀ ∈ Q,
            1 < q₀ ∧
              Real.log q₀ ≤ (5 / 4) * L ∧
                (∀ q ∈ Q, Real.log q ≤ Real.log q₀) ∧
                  let low := 2 / ((l : ℝ) * Real.log q₀)
                  ∀ u ∈ Set.Icc (-Ω) Ω \ Set.Icc (-low) low,
                    let ε := 8 * Real.sqrt (Real.log Φ / Q.card)
                    let bad (p : ℕ) := ∃ j : ℤ, |u * Real.log p - (j : ℝ) * (2 * Real.pi / l)| < ε
                    let : DecidablePred bad := Classical.decPred _
                    2 * (Q.filter bad).card ≤ Q.card := by
  intro pairs endpoint Q hinj hw hbound
  obtain ⟨i, hi⟩ := hI
  have hQ : Q.Nonempty :=
    ⟨endpoint (i, false),
      Finset.mem_image_of_mem _ (Finset.mem_product.mpr ⟨hi, Finset.mem_univ _⟩)⟩
  let q₀ := Q.max' hQ
  have hq₀ : q₀ ∈ Q := Q.max'_mem hQ
  obtain ⟨hq, hW, hlog⟩ := larsen_log_max_compare Q hQ hL le_rfl hw
  have hcard : Q.card = 2 * I.card := larsen_pair_endpoints_card I endpoint hinj
  have hN : (0 : ℝ) < Q.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hQ)
  refine ⟨q₀, hq₀, hq, hW, fun q hq' ↦ (hlog q hq').1, ?_⟩
  dsimp only
  intro u hu
  have hβ : 0 < 2 * Real.pi / (l : ℝ) :=
    div_pos (mul_pos zero_lt_two Real.pi_pos) (Nat.cast_pos.mpr hl)
  have hband : 2 / ((l : ℝ) * Real.log q₀) ≤ |u| := (lt_of_not_ge (fun h ↦ hu.2 (abs_le.mp h))).le
  have hΩ : |u| ≤ Ω := abs_le.mpr hu.1
  have hs (j : ι) (hj : j ∈ I) (v : Bool) : 0 < endpoint (j, v) ∧ q₀ ≤ endpoint (j, v) ^ 2 :=
    (hlog _ (Finset.mem_image_of_mem _ (Finset.mem_product.mpr ⟨hj, Finset.mem_univ _⟩))).2
  exact
    larsen_sieve_band_half I D R c d e t hq hβ (le_abs_self _) (Nat.cast_pos.mpr hl) hN hband hΩ
      hbound
      (by
        rw [hcard]; exact hclean)
      hinj hs

/-- The selected sieve pairs give exponential decay for the normalized
Fourier product throughout the band, uniformly in all integer twists at
spacing `2π / l`. -/
theorem larsen_sieve_fourier_decay {ι : Type*} (I : Finset ι) (D R : ℕ) (c d e t : ι → ℕ)
    (phase : ℕ → ℤ) {q₀ l : ℕ} {ω Ω N Φ : ℝ} (h₀ : 1 < q₀) (hl : 0 < l) (hN : 0 < N)
    (hband : 2 / ((l : ℝ) * Real.log q₀) ≤ |ω|) (hΩ : |ω| ≤ Ω)
    (hbound : 64 * (l : ℝ) ^ 2 * Real.log Φ ≤ N)
    (hclean :
      ∀ i ∈ I,
        ¬LarsenFormResonant D R (c i) (d i) (e i) (Ω / (2 * Real.pi / l))
            ((8 * Real.sqrt (Real.log Φ / N)) / (2 * Real.pi / l)) (t i)) :
    let endpoint (ib : ι × Bool) :=
      AnalyticNumberTheory.AGP.larsenForm D R (c ib.1) (if ib.2 then e ib.1 else d ib.1) (t ib.1)
    ((I ×ˢ (Finset.univ : Finset Bool) : Finset _) : Set _).InjOn endpoint →
      (∀ i ∈ I, ∀ b, 0 < endpoint (i, b) ∧ q₀ ≤ endpoint (i, b) ^ 2) →
        let ε := 8 * Real.sqrt (Real.log Φ / N)
        let Q := (I ×ˢ (Finset.univ : Finset Bool)).image endpoint
        ‖∏ q ∈ Q,
              (1 +
                  Complex.exp
                    ((↑(ω * Real.log q + (phase q : ℝ) * (2 * Real.pi / l)) : ℂ) * Complex.I)) /
                2‖ ≤
          Real.exp (-((Q.card : ℝ) * ε ^ 2 / (4 * Real.pi ^ 2))) := by
  dsimp only
  intro hinj hsize
  have hl' : (0 : ℝ) < l := Nat.cast_pos.mpr hl
  have hB := div_pos (mul_pos zero_lt_two Real.pi_pos) hl'
  have hβ : 2 * Real.pi / l ≤ |2 * Real.pi / l| := le_abs_self _
  have hhalf :=
    larsen_sieve_band_half I D R c d e t h₀ hB hβ hl' hN hband hΩ hbound hclean hinj hsize
  exact
    larsen_fourier_prod_decay _ phase hl (mul_nonneg (by norm_num only) (Real.sqrt_nonneg _)) hhalf

/-- Distinct endpoint divisors of `D` give Fourier decay in terms of the number
of selected pairs. The same coprimality condition that preserves the divisors
ensures that their affine values still give two endpoints per pair. -/
theorem larsen_pair_fourier_decay {ι : Type*} (I : Finset ι) {D R H : ℕ} (c d e t : ι → ℕ)
    (phase : ℕ → ℤ) {q₀ l : ℕ} {ω Ω N Φ : ℝ} (h₀ : 1 < q₀) (hl : 0 < l) (hN : 0 < N)
    (hband : 2 / ((l : ℝ) * Real.log q₀) ≤ |ω|) (hΩ : |ω| ≤ Ω)
    (hbound : 64 * (l : ℝ) ^ 2 * Real.log Φ ≤ N)
    (hclean :
      ∀ i ∈ I,
        ¬LarsenFormResonant D R (c i) (d i) (e i) (Ω / (2 * Real.pi / l))
            ((8 * Real.sqrt (Real.log Φ / N)) / (2 * Real.pi / l)) (t i))
    (hR : (2 * R).Coprime D) :
    let pairs := I ×ˢ (Finset.univ : Finset Bool)
    let divisor (ib : ι × Bool) := if ib.2 then e ib.1 else d ib.1
    let endpoint (ib : ι × Bool) :=
      AnalyticNumberTheory.AGP.larsenForm D R (c ib.1) (divisor ib) (t ib.1)
    (∀ i ∈ pairs, divisor i ∣ D) →
      (∀ i ∈ pairs, (c i.1).Coprime D) →
        (↑pairs : Set (ι × Bool)).InjOn divisor →
          (∀ i ∈ pairs, 1 ≤ divisor i ∧ divisor i ≤ R * H) →
            (∀ i ∈ I, H ≤ 2 * D * t i + c i ∧ 2 * D * t i + c i ≤ 2 * H) →
              q₀ ∈ pairs.image endpoint →
                let ε := 8 * Real.sqrt (Real.log Φ / N)
                ‖∏ q ∈ pairs.image endpoint,
                      (1 +
                          Complex.exp
                            ((↑(ω * Real.log q + (phase q : ℝ) * (2 * Real.pi / l)) : ℂ) *
                              Complex.I)) /
                        2‖ ≤
                  Real.exp (-((↑(2 * I.card) : ℝ) * ε ^ 2 / (4 * Real.pi ^ 2))) := by
  dsimp only
  intro hd hc hinj hdsize hparam hq₀
  obtain ⟨ib, hib, rfl⟩ := Finset.mem_image.mp hq₀
  have hi := (Finset.mem_product.mp hib).1
  have size (i : ι) (hi' : i ∈ I) (b : Bool) :
    0 < AnalyticNumberTheory.AGP.larsenForm D R (c i) (if b then e i else d i) (t i) ∧
      AnalyticNumberTheory.AGP.larsenForm D R (c ib.1) (if ib.2 then e ib.1 else d ib.1) (t ib.1) ≤
        AnalyticNumberTheory.AGP.larsenForm D R (c i) (if b then e i else d i) (t i) ^ 2 := by
    have hb : (i, b) ∈ I ×ˢ (Finset.univ : Finset Bool) :=
      Finset.mem_product.mpr ⟨hi', Finset.mem_univ b⟩
    exact
      ⟨Nat.succ_pos _,
        AnalyticNumberTheory.AGP.larsen_form_le_other_sq (hdsize ib hib).2 (hdsize (i, b) hb).1
          (hparam ib.1 hi).2 (hparam i hi').1⟩
  have h :=
    AnalyticNumberTheory.AGP.larsen_forms_injOn (ι := ι × Bool) (fun ib ↦ c ib.1)
      (fun ib ↦ if ib.2 then e ib.1 else d ib.1) (fun ib ↦ t ib.1) hR hd hc hinj
  have hc' :=
    larsen_sieve_endpoints_card I (fun ib ↦ c ib.1) (fun ib ↦ if ib.2 then e ib.1 else d ib.1)
      (fun ib ↦ t ib.1) hR hd hc hinj
  have hdecay :=
    larsen_sieve_fourier_decay I D R c d e t phase h₀ hl hN hband hΩ hbound hclean h size
  dsimp only at hc' hdecay
  rw [hc'] at hdecay
  exact hdecay

/-- Advancing the Larsen parameter by one increases the exponential scale
by at most a factor of `exp 1` when the logarithm is at least one. -/
theorem larsen_exp_step_le {α y : ℝ} (hα : 0 ≤ α) (hα₁ : α ≤ 1) (hy : 0 < y)
    (hlog : 1 ≤ Real.log y) :
    Real.exp (α * ((y + 1) / Real.log (y + 1))) ≤ Real.exp 1 * Real.exp (α * (y / Real.log y)) := by
  have hp : 0 < Real.log y := zero_lt_one.trans_le hlog
  have hd :=
    div_le_div_of_nonneg_left (add_nonneg hy.le zero_le_one) hp
      (Real.log_le_log hy (le_add_of_nonneg_right zero_le_one))
  have hi : 1 / Real.log y ≤ 1 := (div_le_one hp).mpr hlog
  have hstep : (y + 1) / Real.log (y + 1) ≤ y / Real.log y + 1 := by
    calc
      _ ≤ (y + 1) / Real.log y := hd
      _ ≤ _ := by
        rw [add_div]; exact add_le_add le_rfl hi
  rw [← Real.exp_add]
  apply Real.exp_monotone
  calc
    _ ≤ α * (y / Real.log y + 1) := mul_le_mul_of_nonneg_left hstep hα
    _ ≤ _ := by
      rw [mul_add, mul_one, add_comm 1]; exact add_le_add le_rfl hα₁

/-- The concrete Larsen logarithmic endpoints overlap across a unit step
once the logarithm of the rounded sieve length grows by at most `101 / 100`.
The factor `exp 1` is absorbed by the endpoint constants. -/
theorem larsen_log_windows_overlap {α y U V : ℝ} (hα : 0 ≤ α) (hα₁ : α ≤ 1) (hy : 0 < y)
    (hlog : 1 ≤ Real.log y) (hU : 1 ≤ U) (hratio : Real.log V ≤ (101 / 100) * Real.log U) :
    Real.log V / 3 * Real.exp (α * ((y + 1) / Real.log (y + 1))) ≤
      (11 / 12) * Real.log U * Real.exp (α * (y / Real.log y)) := by
  have hs := larsen_exp_step_le hα hα₁ hy hlog
  have hu := Real.log_nonneg hU
  have h₃ : (0 : ℝ) ≤ 3 := by norm_num only
  have h₁₀₁ : (0 : ℝ) ≤ 101 / 100 := by norm_num only
  have hdiv : Real.log V / 3 ≤ (101 / 100) * Real.log U / 3 := div_le_div_of_nonneg_right hratio h₃
  have hc : (101 / 100) * Real.exp 1 / 3 ≤ (11 / 12 : ℝ) := by linarith only [Real.exp_one_lt_d9]
  calc
    _ ≤ ((101 / 100) * Real.log U / 3) * (Real.exp 1 * Real.exp (α * (y / Real.log y))) :=
      mul_le_mul hdiv hs (Real.exp_nonneg _) (div_nonneg (mul_nonneg h₁₀₁ hu) h₃)
    _ = ((101 / 100) * Real.exp 1 / 3) * (Real.log U * Real.exp (α * (y / Real.log y))) := by ring
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right hc (mul_nonneg hu (Real.exp_nonneg _))

/-- For each fixed exponent at least two, consecutive rounded sieve lengths
eventually have logarithms in ratio at most `101 / 100`. -/
theorem larsen_sieve_log_ratio_eventually {s : ℝ} (hs : 2 ≤ s) :
    ∀ᶠ y : ℝ in Filter.atTop,
      Real.log (larsenSieveLength s (y + 1)) ≤ (101 / 100) * Real.log (larsenSieveLength s y) := by
  have hbase : Filter.Tendsto (fun y : ℝ ↦ 1 + y⁻¹) Filter.atTop (nhds 1) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_inv_atTop_zero
  have hpow : Filter.Tendsto (fun y : ℝ ↦ (1 + y⁻¹) ^ s) Filter.atTop (nhds 1) := by
    have h := (Real.continuousAt_rpow_const 1 s (Or.inl one_ne_zero)).tendsto.comp hbase
    simpa only [Function.comp_def, Real.one_rpow] using h
  have hstep := hpow.eventually (gt_mem_nhds (by norm_num only : (1 : ℝ) < 201 / 200))
  filter_upwards [hstep, Filter.eventually_ge_atTop (15 : ℝ)] with y hyStep hy
  have hy₁ : 1 ≤ y := (by norm_num only : (1 : ℝ) ≤ 15).trans hy
  have hy₀ : 0 < y := zero_lt_one.trans_le hy₁
  have hsq : (15 : ℝ) ^ (2 : ℕ) ≤ y ^ (2 : ℕ) := pow_le_pow_left₀ (by norm_num only) hy _
  have hpow₂ : y ^ (2 : ℕ) ≤ y ^ s := by
    rw [← Real.rpow_natCast, Nat.cast_ofNat]
    exact Real.rpow_le_rpow_of_exponent_le hy₁ hs
  have hlarge : (200 : ℝ) ≤ y ^ s :=
    (by norm_num only : (200 : ℝ) ≤ 15 ^ (2 : ℕ)).trans (hsq.trans hpow₂)
  have hmul : (1 + y⁻¹) * y = y + 1 := by rw [add_mul, one_mul, inv_mul_cancel₀ hy₀.ne']
  have hrpow : (y + 1) ^ s ≤ (201 / 200) * y ^ s := by
    rw [← hmul, Real.mul_rpow (add_nonneg zero_le_one (inv_nonneg.mpr hy₀.le)) hy₀.le]
    exact mul_le_mul_of_nonneg_right hyStep.le (Real.rpow_nonneg hy₀.le _)
  have hlog₂ := Real.log_le_sub_one_of_pos (by norm_num only : (0 : ℝ) < 2)
  calc
    _ ≤ Real.log 2 + (y + 1) ^ s := (larsen_sieve_log_bounds (add_nonneg hy₀.le zero_le_one)).2
    _ ≤ (101 / 100) * y ^ s := by linarith only [hrpow, hlog₂, hlarge]
    _ ≤ _ := mul_le_mul_of_nonneg_left (larsen_sieve_log_bounds hy₀.le).1 (by norm_num only)

/-- The concrete logarithmic windows of the rounded sieve eventually
overlap at every unit step. This verifies the adjacent-window hypothesis
of the all-target covering argument. -/
theorem larsen_rounded_windows_overlap {s α : ℝ} (hs : 2 ≤ s) (hα : 0 ≤ α) (hα₁ : α ≤ 1) :
    ∀ᶠ y : ℝ in Filter.atTop,
      Real.log (larsenSieveLength s (y + 1)) / 3 * Real.exp (α * ((y + 1) / Real.log (y + 1))) ≤
        (11 / 12) * Real.log (larsenSieveLength s y) * Real.exp (α * (y / Real.log y)) := by
  filter_upwards [larsen_sieve_log_ratio_eventually hs,
    Filter.eventually_ge_atTop (Real.exp 1)] with y hratio hy
  have hy₀ : 0 < y := (Real.exp_pos _).trans_le hy
  have hlog : 1 ≤ Real.log y := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hy
  have hU : (1 : ℝ) ≤ larsenSieveLength s y := by
    rw [← Real.exp_zero]
    exact (Real.exp_monotone (Real.rpow_nonneg hy₀.le s)).trans (Nat.le_ceil _)
  exact larsen_log_windows_overlap hα hα₁ hy₀ hlog hU hratio

/-- Along any sequence of unit steps starting at `Y ≥ 1`, the right
endpoints on the logarithmic scale exceed every real target. The rounded
sieve length already supplies a linear lower bound on its logarithm. -/
theorem larsen_log_windows_cofinal {s α Y : ℝ} (hs : 2 ≤ s) (hα : 0 ≤ α) (hY : 1 ≤ Y) :
    ∀ x : ℝ,
      ∃ n : ℕ,
        x ≤
          (11 / 12) * Real.log (larsenSieveLength s (Y + n)) *
            Real.exp (α * ((Y + n) / Real.log (Y + n))) := by
  intro x
  obtain ⟨n, hn⟩ := exists_nat_ge ((12 / 11 : ℝ) * x)
  let y : ℝ := Y + n
  have hy : 1 ≤ y := hY.trans (le_add_of_nonneg_right (Nat.cast_nonneg n))
  have hy₀ : 0 ≤ y := zero_le_one.trans hy
  have hx : x ≤ (11 / 12 : ℝ) * y := by
    have hny : (n : ℝ) ≤ y := le_add_of_nonneg_left (zero_le_one.trans hY)
    linarith only [hn, hny]
  have hylog : y ≤ Real.log (larsenSieveLength s y) :=
    ((Real.rpow_one y).symm.trans_le
          (Real.rpow_le_rpow_of_exponent_le hy (le_trans (by norm_num only) hs))).trans
      (larsen_sieve_log_bounds hy₀).1
  have he : 1 ≤ Real.exp (α * (y / Real.log y)) := by
    rw [← Real.exp_zero]
    exact Real.exp_monotone (mul_nonneg hα (div_nonneg hy₀ (Real.log_nonneg hy)))
  refine ⟨n, hx.trans ?_⟩
  calc
    _ ≤ (11 / 12) * Real.log (larsenSieveLength s y) :=
      mul_le_mul_of_nonneg_left hylog (by norm_num only)
    _ ≤ _ := le_mul_of_one_le_right (mul_nonneg (by norm_num only) (hy₀.trans hylog)) he

/-- The lower endpoint of the Larsen target interval for sieve parameter `y`. -/
noncomputable def larsenWindowLower (s α y : ℝ) : ℝ :=
  Real.exp (Real.log (larsenSieveLength s y) / 3 * Real.exp (α * (y / Real.log y)))

/-- The upper endpoint of the Larsen target interval for sieve parameter `y`. -/
noncomputable def larsenWindowUpper (s α y : ℝ) : ℝ :=
  Real.exp ((11 / 12) * Real.log (larsenSieveLength s y) * Real.exp (α * (y / Real.log y)))

/-- The target window bounds the target log between `T` and `2 * y^s * T`
when the rounded sieve length has log at least four. -/
private theorem larsen_window_log_scale {s α y X : ℝ} (hs : 2 ≤ s) (hy : 2 ≤ y)
    (hX : X ∈ Set.Icc (larsenWindowLower s α y) (larsenWindowUpper s α y)) :
    let T := Real.exp (α * (y / Real.log y))
    T ≤ Real.log X ∧ Real.log X ≤ 2 * y ^ s * T := by
  intro T
  have hy₁ : 1 ≤ y := one_le_two.trans hy
  have hy₀ : 0 ≤ y := zero_le_one.trans hy₁
  have hp : (4 : ℝ) ≤ y ^ s := by
    have hpow := Real.rpow_le_rpow_of_exponent_le hy₁ hs
    rw [Real.rpow_ofNat] at hpow
    exact (by nlinarith only [sq_nonneg (y - 2), hy] : (4 : ℝ) ≤ y ^ (2 : ℕ)).trans hpow
  have hU := larsen_sieve_log_bounds (s := s) hy₀
  have hx : 0 < X := (show 0 < larsenWindowLower s α y from Real.exp_pos _).trans_le hX.1
  have hlo := Real.log_le_log (show 0 < larsenWindowLower s α y from Real.exp_pos _) hX.1
  have hhi := Real.log_le_log hx hX.2
  rw [larsenWindowLower, Real.log_exp] at hlo
  rw [larsenWindowUpper, Real.log_exp] at hhi
  have hT : 0 < T := Real.exp_pos _
  have hUlo : 1 ≤ Real.log (larsenSieveLength s y) / 3 := by linarith only [hp, hU.1]
  have hUhi : (11 / 12) * Real.log (larsenSieveLength s y) ≤ 2 * y ^ s := by
    have h₂ := Real.log_le_sub_one_of_pos (by norm_num only : (0 : ℝ) < 2)
    linarith only [h₂, hU.2, hp]
  exact
    ⟨(le_mul_of_one_le_left hT.le hUlo).trans hlo,
      hhi.trans (mul_le_mul_of_nonneg_right hUhi hT.le)⟩

/-- A logarithm bound on the sieve parameter gives `y^b` as a lower
bound for `log (log X)` throughout the target window. -/
private theorem larsen_window_loglog_lower {s α y X b : ℝ} (hs : 2 ≤ s) (hy : 2 ≤ y)
    (hlog : Real.log y ≤ α * y ^ (1 - b))
    (hX : X ∈ Set.Icc (larsenWindowLower s α y) (larsenWindowUpper s α y)) :
    y ^ b ≤ Real.log (Real.log X) := by
  have hy₀ : 0 < y := zero_lt_two.trans_le hy
  have hlog₀ := Real.log_pos (one_lt_two.trans_le hy)
  have hb := mul_le_mul_of_nonneg_left hlog (Real.rpow_nonneg hy₀.le b)
  have hdiv : y ^ b ≤ α * (y / Real.log y) := by
    rw [← mul_div_assoc]
    apply (le_div_iff₀ hlog₀).mpr
    refine hb.trans_eq ?_
    rw [mul_left_comm, ← Real.rpow_add hy₀, show b + (1 - b) = 1 by ring, Real.rpow_one]
  have hh := Real.log_le_log (Real.exp_pos _) (larsen_window_log_scale hs hy hX).1
  rw [Real.log_exp] at hh
  exact hdiv.trans hh

/-- When `p > s`, the rounded target count `ceil (exp (log X / (log log X)^p))`
fits the prefix budget `exp (log 2 * T / 8)` throughout every sufficiently
large rounded sieve window. The additional factor of two absorbs rounding. -/
theorem larsen_window_count_eventually {s α p : ℝ} (hs : 2 ≤ s) (hα : 0 < α) (hsp : s < p) :
    ∀ᶠ y : ℝ in Filter.atTop,
      ∀ X ∈ Set.Icc (larsenWindowLower s α y) (larsenWindowUpper s α y),
        let T := Real.exp (α * (y / Real.log y))
        let exponent := Real.log X / Real.log (Real.log X) ^ p
        0 < Real.log (Real.log X) ∧ (⌈Real.exp exponent⌉₊ : ℝ) ≤ Real.exp (Real.log 2 * T / 8) := by
  have hp : 0 < p := zero_lt_two.trans_le (hs.trans hsp.le)
  let b := (1 + s / p) / 2
  have hb₁ : b < 1 := by
    have h := (div_lt_one (zero_lt_two.trans_le (hs.trans hsp.le))).mpr hsp
    dsimp only [b]
    linarith only [h]
  have hsb : s < b * p := by
    dsimp only [b]
    rw [div_mul_eq_mul_div, add_mul, div_mul_cancel₀ _ hp.ne', one_mul]
    linarith only [hsp]
  have h₂ : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog := (isLittleO_log_rpow_atTop (sub_pos.mpr hb₁)).bound hα
  have hsmall :=
    (tendsto_rpow_neg_atTop (sub_pos.mpr hsb)).eventually_lt_const
      (div_pos h₂ (by norm_num only : (0 : ℝ) < 32))
  filter_upwards [hlog, hsmall, larsen_pair_budget_eventually hα,
    Filter.eventually_ge_atTop (2 : ℝ)] with y hylog hysmall hT hy
  intro X hX T exponent
  have hy₀ : 0 < y := zero_lt_two.trans_le hy
  have hyL : 0 ≤ Real.log y := Real.log_nonneg (one_le_two.trans hy)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hyL,
    abs_of_nonneg (Real.rpow_nonneg hy₀.le _)] at hylog
  rw [neg_sub] at hysmall
  obtain ⟨hXlo, hXhi⟩ := larsen_window_log_scale hs hy hX
  have hbX := larsen_window_loglog_lower hs hy hylog hX
  have hXL : 0 < Real.log (Real.log X) := (Real.rpow_pos_of_pos hy₀ _).trans_le hbX
  have hT₀ : 0 < T := Real.exp_pos _
  have hden : y ^ (b * p) ≤ Real.log (Real.log X) ^ p := by
    rw [Real.rpow_mul hy₀.le]
    exact Real.rpow_le_rpow (Real.rpow_nonneg hy₀.le _) hbX hp.le
  have hratio : exponent ≤ Real.log 2 * T / 16 := by
    calc
      _ ≤ (2 * y ^ s * T) / (Real.log (Real.log X) ^ p) :=
        div_le_div_of_nonneg_right hXhi (Real.rpow_nonneg hXL.le _)
      _ ≤ (2 * y ^ s * T) / y ^ (b * p) :=
        div_le_div_of_nonneg_left
          (mul_nonneg (mul_nonneg zero_le_two (Real.rpow_nonneg hy₀.le _)) hT₀.le)
          (Real.rpow_pos_of_pos hy₀ _) hden
      _ = 2 * y ^ (s - b * p) * T := by
        rw [Real.rpow_sub hy₀]; ring
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_right hysmall.le hT₀.le
        linarith only [h]
  have hround : Real.log 2 + exponent ≤ Real.log 2 * T / 8 := by
    have hT' : (16 : ℝ) ≤ T := (by norm_num only : (16 : ℝ) ≤ 60).trans hT
    have ht := mul_le_mul_of_nonneg_right hT' h₂.le
    linarith only [ht, hratio]
  have hexp₁ : 1 ≤ Real.exp exponent := by
    rw [← Real.exp_zero]
    exact Real.exp_monotone (div_nonneg (hT₀.le.trans hXlo) (Real.rpow_nonneg hXL.le _))
  refine ⟨hXL, (Nat.ceil_lt_add_one (Real.exp_pos exponent).le).le.trans ?_⟩
  calc
    _ ≤ 2 * Real.exp exponent := by linarith only [hexp₁]
    _ = Real.exp (Real.log 2 + exponent) := by rw [Real.exp_add, Real.exp_log zero_lt_two]
    _ ≤ _ := Real.exp_monotone hround

/-- The Gaussian radius `1/(2*A)` gives the required open interval width
whenever the speed of `A` exceeds `α * r`. The extra factor of two in the
logarithmic padding is absorbed by the strict exponential gap. -/
theorem larsen_window_width_eventually {s α γ r : ℝ} (hs : 2 ≤ s) (hα : 0 < α) (hr : 0 < r)
    (hγ : α * r < γ) :
    ∀ᶠ y : ℝ in Filter.atTop,
      ∀ X ∈ Set.Icc (larsenWindowLower s α y) (larsenWindowUpper s α y),
        let A := Real.exp (γ * (y / Real.log y))
        X * Real.exp (2 / A) ≤ X + X / (Real.log X) ^ r := by
  let m := ⌈s * r⌉₊
  have hm : s * r ≤ (m : ℝ) := Nat.le_ceil _
  have hγ₀ : 0 < γ := (mul_pos hα hr).trans hγ
  have hTwo : 0 < (2 : ℝ) ^ r := Real.rpow_pos_of_pos zero_lt_two _
  have hδ : 0 < 1 / (4 * (2 : ℝ) ^ r) := div_pos zero_lt_one (mul_pos (by norm_num only) hTwo)
  filter_upwards [larsen_pow_le_exp m (sub_pos.mpr hγ) hδ,
    larsen_pow_le_exp 0 hγ₀ (δ := 1 / 2) (by norm_num only),
    Filter.eventually_ge_atTop (2 : ℝ)] with y hpoly hlarge hy
  intro X hX A
  let z := y / Real.log y
  let T := Real.exp (α * z)
  have hy₁ : 1 ≤ y := one_le_two.trans hy
  have hy₀ : 0 ≤ y := zero_le_one.trans hy₁
  have hT : 0 < T := Real.exp_pos _
  have hA : 0 < A := Real.exp_pos _
  have hA₂ : 2 ≤ A := by
    rw [pow_zero] at hlarge
    linarith only [hlarge]
  obtain ⟨hxlo, hxhi⟩ := larsen_window_log_scale hs hy hX
  have hlogX : 0 < Real.log X := hT.trans_le hxlo
  have hx : 0 < X := (show 0 < larsenWindowLower s α y from Real.exp_pos _).trans_le hX.1
  have hpm : y ^ (s * r) ≤ y ^ m := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hy₁ hm
  have hcoeff : (2 : ℝ) ^ r * y ^ (s * r) ≤ Real.exp ((γ - α * r) * z) / 4 := by
    calc
      _ ≤ (2 : ℝ) ^ r * (1 / (4 * (2 : ℝ) ^ r) * Real.exp ((γ - α * r) * z)) :=
        mul_le_mul_of_nonneg_left (hpm.trans hpoly) hTwo.le
      _ = _ := by
        have hc : (2 : ℝ) ^ r / ((2 : ℝ) ^ r * 4) = (1 : ℝ) / 4 := by
          simpa only [mul_one] using mul_div_mul_left (1 : ℝ) 4 hTwo.ne'
        rw [mul_comm (4 : ℝ) ((2 : ℝ) ^ r), ← mul_assoc, ← mul_div_assoc, mul_one, hc]
        ring
  have hpow : (Real.log X) ^ r ≤ A / 4 := by
    calc
      _ ≤ (2 * y ^ s * T) ^ r := Real.rpow_le_rpow hlogX.le hxhi hr.le
      _ = (2 : ℝ) ^ r * y ^ (s * r) * Real.exp (α * r * z) := by
        rw [Real.mul_rpow (mul_nonneg zero_le_two (Real.rpow_nonneg hy₀ _)) hT.le,
          Real.mul_rpow zero_le_two (Real.rpow_nonneg hy₀ _), ← Real.rpow_mul hy₀]
        dsimp only [T]
        rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, show α * z * r = α * r * z by ring]
      _ ≤ (Real.exp ((γ - α * r) * z) / 4) * Real.exp (α * r * z) :=
        mul_le_mul_of_nonneg_right hcoeff (Real.exp_nonneg _)
      _ = _ := by
        rw [div_mul_eq_mul_div, ← Real.exp_add, show (γ - α * r) * z + α * r * z = γ * z by ring]
  have h₂A : 2 / A ≤ 1 := (div_le_one hA).mpr hA₂
  have hsmall :=
    Real.abs_exp_sub_one_le (x := 2 / A)
      (by simpa only [abs_of_nonneg (div_nonneg zero_le_two hA.le)] using h₂A)
  rw [abs_of_nonneg (div_nonneg zero_le_two hA.le)] at hsmall
  have hDelta : Real.exp (2 / A) ≤ 1 + 4 / A := by
    have h := (le_abs_self _).trans hsmall
    rw [← mul_div_assoc (2 : ℝ) 2 A, show (2 : ℝ) * 2 = 4 by norm_num only] at h
    linarith only [h]
  have hRec : 4 / A ≤ ((Real.log X) ^ r)⁻¹ := by
    rw [← one_div]
    apply (div_le_div_iff₀ hA (Real.rpow_pos_of_pos hlogX _)).mpr
    linarith only [hpow]
  calc
    _ ≤ X * (1 + ((Real.log X) ^ r)⁻¹) :=
      mul_le_mul_of_nonneg_left (hDelta.trans (add_le_add le_rfl hRec)) hx.le
    _ = _ := by rw [mul_add, mul_one, div_eq_mul_inv]

/-- Every possible product in the target interval has a double logarithm
between one and the sieve scale plus its logarithmic correction. -/
private theorem larsen_cutoff_loglog_bounds {s α r y X x : ℝ} (hs : 2 ≤ s) (hr : 0 < r) (hy : 2 ≤ y)
    (hT : 60 ≤ Real.exp (α * (y / Real.log y)))
    (hX : X ∈ Set.Icc (larsenWindowLower s α y) (larsenWindowUpper s α y))
    (hx : x ∈ Set.Icc X (X + X / (Real.log X) ^ r)) :
    1 ≤ Real.log (Real.log x) ∧
      Real.log (Real.log x) ≤ α * (y / Real.log y) + s * Real.log y + Real.log 3 := by
  let T := Real.exp (α * (y / Real.log y))
  have hy₁ : 1 ≤ y := one_le_two.trans hy
  have hy₀ := zero_lt_one.trans_le hy₁
  have hT₁ : 1 ≤ T := (by norm_num only : (1 : ℝ) ≤ 60).trans hT
  have hys : 1 ≤ y ^ s := Real.one_le_rpow hy₁ (zero_le_two.trans hs)
  have hyT := one_le_mul_of_one_le_of_one_le hys hT₁
  have hX₀ : 0 < X := (show 0 < larsenWindowLower s α y from Real.exp_pos _).trans_le hX.1
  obtain ⟨hXlo, hXhi⟩ := larsen_window_log_scale hs hy hX
  have hf : 1 ≤ (Real.log X) ^ r := Real.one_le_rpow (hT₁.trans hXlo) hr.le
  have hx₂ : x ≤ 2 * X := hx.2.trans (by linarith only [div_le_self hX₀.le hf])
  have hlo := hXlo.trans (Real.log_le_log hX₀ hx.1)
  have hexp₁ : Real.exp 1 ≤ T := by linarith only [Real.exp_one_lt_d9, hT]
  have hlow := Real.log_le_log (Real.exp_pos 1) (hexp₁.trans hlo)
  have hhi := Real.log_le_log (hX₀.trans_le hx.1) hx₂
  rw [Real.log_mul zero_lt_two.ne' hX₀.ne'] at hhi
  have h₂ := Real.log_le_sub_one_of_pos (by norm_num only : (0 : ℝ) < 2)
  have hu : Real.log x ≤ 3 * y ^ s * T := by linarith only [hhi, hXhi, h₂, hyT]
  refine ⟨by simpa only [Real.log_exp] using hlow, ?_⟩
  have hlog₀ : 0 < Real.log x := (Real.exp_pos _).trans_le hlo
  have hlog := Real.log_le_log hlog₀ hu
  rw [Real.log_mul (mul_pos (by norm_num only) (Real.rpow_pos_of_pos hy₀ _)).ne'
      (Real.exp_pos _).ne',
    Real.log_mul (by norm_num only) (Real.rpow_pos_of_pos hy₀ _).ne', Real.log_rpow hy₀] at hlog
  rw [Real.log_exp] at hlog
  linarith only [hlog]

/-- The logarithmic correction is eventually absorbed by any positive
multiple of the scale `y / log y`, since `(log y)^2 = o(y)`. -/
private theorem larsen_log_budget_eventually {s c : ℝ} (hs : 0 ≤ s) (hc : 0 < c) :
    ∀ᶠ y : ℝ in Filter.atTop, s * Real.log y + Real.log 3 ≤ c * (y / Real.log y) := by
  let δ := c / (s + 2)
  have hδ : 0 < δ := div_pos hc (add_pos_of_nonneg_of_pos hs zero_lt_two)
  have hbound :=
    (isLittleO_log_rpow_atTop (by norm_num only : (0 : ℝ) < 1 / 2)).bound (Real.sqrt_pos.mpr hδ)
  filter_upwards [hbound, Filter.eventually_ge_atTop (max (Real.exp 1) 2)] with y hy hY
  have hy₀ : 0 ≤ y := zero_le_two.trans ((le_max_right _ _).trans hY)
  have hlog : 1 ≤ Real.log y := by
    have h := Real.log_le_log (Real.exp_pos 1) ((le_max_left _ _).trans hY)
    rwa [Real.log_exp] at h
  have hl₀ := zero_le_one.trans hlog
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hl₀, ← Real.sqrt_eq_rpow,
    abs_of_nonneg (Real.sqrt_nonneg y)] at hy
  have hsq := pow_le_pow_left₀ hl₀ hy 2
  rw [mul_pow, Real.sq_sqrt hδ.le, Real.sq_sqrt hy₀] at hsq
  have hlog₀ : 0 < Real.log y := zero_lt_one.trans_le hlog
  rw [← mul_div_assoc]
  apply (le_div_iff₀ hlog₀).mpr
  have h₃ := Real.log_le_sub_one_of_pos (by norm_num only : (0 : ℝ) < 3)
  calc
    _ ≤ (s + 2) * (Real.log y) ^ 2 := by
      have h := mul_le_mul_of_nonneg_right h₃ hl₀
      have h' := mul_le_mul_of_nonneg_right hlog hl₀
      nlinarith only [h, h']
    _ ≤ (s + 2) * (δ * y) := mul_le_mul_of_nonneg_left hsq (add_nonneg hs zero_le_two)
    _ = _ := by
      rw [← mul_assoc, mul_comm (s + 2),
        div_mul_cancel₀ _ (add_pos_of_nonneg_of_pos hs zero_lt_two).ne']

/-- The moving base cutoff fits below the integer budget `floor (κ * y)`
for every number in each sufficiently large target window, provided
`K * α < κ`. The strict margin also absorbs the rounding loss. -/
theorem larsen_window_cutoff_eventually {s α r K κ : ℝ} (hs : 2 ≤ s) (hα : 0 < α) (hr : 0 < r)
    (hK : 0 < K) (hcut : K * α < κ) :
    ∀ᶠ y : ℝ in Filter.atTop,
      ∀ X ∈ Set.Icc (larsenWindowLower s α y) (larsenWindowUpper s α y),
        ∀ x ∈ Set.Icc X (X + X / (Real.log X) ^ r),
          K * Real.log (Real.log x) * Real.log (Real.log (Real.log x)) ≤ (⌊κ * y⌋₊ : ℝ) := by
  let c := (α + κ / K) / 2
  have hdiv : α < κ / K := (lt_div_iff₀ hK).mpr (by simpa only [mul_comm] using hcut)
  have hαc : α < c := by
    dsimp only [c]; linarith only [hdiv]
  have hgap : 0 < κ - K * c := by
    have hc : c < κ / K := by
      dsimp only [c]; linarith only [hdiv]
    exact sub_pos.mpr (by simpa only [mul_comm] using (lt_div_iff₀ hK).mp hc)
  filter_upwards [larsen_log_budget_eventually (zero_le_two.trans hs) (sub_pos.mpr hαc),
    larsen_pair_budget_eventually hα, Filter.eventually_ge_atTop (max 2 (Real.exp c)),
    Filter.eventually_ge_atTop (1 / (κ - K * c))] with y hbudget hT hy hygap
  intro X hX x hx
  let z := y / Real.log y
  have hy₂ := (le_max_left _ _).trans hy
  have hy₀ : 0 ≤ y := zero_le_two.trans hy₂
  have hlog₀ := Real.log_pos (one_lt_two.trans_le hy₂)
  have hc : c ≤ Real.log y := by
    have h := Real.log_le_log (Real.exp_pos c) ((le_max_right _ _).trans hy)
    rwa [Real.log_exp] at h
  obtain ⟨hlo, hhi⟩ := larsen_cutoff_loglog_bounds hs hr hy₂ hT hX hx
  have hxx : Real.log (Real.log x) ≤ c * z := by
    dsimp only [z]
    nlinarith only [hhi, hbudget]
  have hcy : c * z ≤ y := by
    dsimp only [z]
    rw [← mul_div_assoc]
    exact (div_le_iff₀ hlog₀).mpr ((mul_le_mul_of_nonneg_right hc hy₀).trans_eq (mul_comm _ _))
  have hxxx := Real.log_le_log (zero_lt_one.trans_le hlo) (hxx.trans hcy)
  have hycut : K * Real.log (Real.log x) * Real.log (Real.log (Real.log x)) ≤ K * c * y := by
    calc
      _ ≤ K * Real.log (Real.log x) * Real.log y :=
        mul_le_mul_of_nonneg_left hxxx (mul_nonneg hK.le (zero_le_one.trans hlo))
      _ ≤ K * (c * z) * Real.log y :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hxx hK.le) hlog₀.le
      _ = _ := by
        rw [show K * (c * z) * Real.log y = K * c * (z * Real.log y) by ring]
        dsimp only [z]
        rw [div_mul_cancel₀ _ hlog₀.ne']
  have hmargin := (div_le_iff₀ hgap).mp hygap
  exact hycut.trans (by nlinarith only [hmargin, Nat.lt_floor_add_one (κ * y)])

/-- An endpoint whose log is at least the log sieve length exceeds the
integer base cutoff when the sieve parameter exceeds `κ`. -/
theorem larsen_sieve_prime_gt_cutoff {s y κ : ℝ} (hs : 2 ≤ s) (hy : 2 ≤ y) (hκ : 0 ≤ κ)
    (hyκ : κ < y) {p : ℕ} (hp : 0 < p) (hlog : Real.log (larsenSieveLength s y) ≤ Real.log p) :
    ⌊κ * y⌋₊ < p := by
  have hy₁ : 1 ≤ y := one_le_two.trans hy
  have hy₀ := zero_lt_one.trans_le hy₁
  have hsquare : y ^ (2 : ℕ) ≤ y ^ s := by
    rw [← Real.rpow_natCast, Nat.cast_ofNat]
    exact Real.rpow_le_rpow_of_exponent_le hy₁ hs
  have hsmall : κ * y < y ^ (2 : ℕ) := by
    rw [pow_two]
    exact mul_lt_mul_of_pos_right hyκ hy₀
  apply (Nat.floor_lt (mul_nonneg hκ hy₀.le)).mpr
  exact
    hsmall.trans_le
      (hsquare.trans
        ((larsen_sieve_log_bounds hy₀.le).1.trans
          (hlog.trans
            ((Real.log_le_sub_one_of_pos (Nat.cast_pos.mpr hp)).trans
              (sub_le_self _ zero_le_one)))))

/-- A product over a prime set omitting two is odd. -/
private theorem larsen_odd_prime_product (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) (h₂ : 2 ∉ P) :
    Odd (∏ p ∈ P, p) := by
  apply Nat.coprime_two_left.mp
  apply Nat.coprime_prod_right_iff.mpr
  intro p hm
  exact (Nat.coprime_primes Nat.prime_two (hp p hm)).mpr (fun he ↦ h₂ (he.symm ▸ hm))

/-- Products over disjoint prime sets are coprime, by coprimality of all
pairs of prime factors. -/
private theorem larsen_coprime_prime_products (P S : Finset ℕ) (hPS : Disjoint P S)
    (hp : ∀ p ∈ P, p.Prime) (hq : ∀ q ∈ S, q.Prime) : (∏ q ∈ S, q).Coprime (∏ p ∈ P, p) := by
  apply Nat.coprime_prod_right_iff.mpr
  intro p hpP
  apply Nat.coprime_prod_left_iff.mpr
  intro q hqS
  exact
    (Nat.coprime_primes (hq q hqS) (hp p hpP)).mpr
      (fun he ↦ Finset.disjoint_left.mp hPS hpP (he ▸ hqS))

/-- Prime outputs of the common sieve block have the log bounds, units,
and at most four Legendre sign classes needed by the local count. The
cutoff-prime product omits two and the possible exceptional prime `e`.
Any monochromatic subset with at least two primes and product one modulo
the auxiliary modulus then gives a short product certificate. -/
theorem larsen_sieve_cert_data {s y κ : ℝ} (hs : 2 ≤ s) (hy : 64 ≤ y) (hκ : 0 ≤ κ) (hκ₁ : κ ≤ 1)
    (P F : Finset ℕ) (e c t : ℕ) (hP : ∀ p ∈ P, p.Prime ∧ (p : ℝ) ≤ y) :
    let B := ⌊κ * y⌋₊
    let S := ((Nat.primesLE B).erase 2).erase e
    let D := ∏ p ∈ P, p
    let R := ∏ q ∈ S, q
    let U := larsenSieveLength s y
    let k := 2 * R * (2 * D * t + c)
    let Q := F.image (fun d ↦ AnalyticNumberTheory.AGP.larsenForm D R c d t)
    2 ≤ B →
      (∀ p ∈ P, B < p) →
      Odd c →
      c.Coprime D →
      c ≤ 2 * D →
      t ∈ Finset.Ico U (2 * U) →
      (∀ d ∈ F, d ∣ D) →
      (∀ d ∈ F, (AnalyticNumberTheory.AGP.larsenForm D R c d t).Prime) →
      ∃ (color : ℕ → Fin 4) (g : ℕ → (ZMod D)ˣ),
        (2 * R).Coprime D ∧
          k.Coprime D ∧
          (∀ q ∈ Q, (g q : ZMod D) = q) ∧
          (∀ q ∈ Q, Real.log U ≤ Real.log q ∧ Real.log q ≤ (5 / 4) * Real.log U) ∧
          ∀ V : Finset ℕ,
            V ⊆ Q →
              (∀ p ∈ V, ∀ q ∈ V, color p = color q) →
              2 ≤ V.card → (∏ q ∈ V, (q : ZMod D)) = 1 → ShortProductCert D k B V := by
  intro B S D R U k Q hB₀ hPB hoc hcop hc ht hdiv hprime
  have hy₂ : (2 : ℝ) ≤ y := (by norm_num only : (2 : ℝ) ≤ 64).trans hy
  have hy₀ : 0 ≤ y := zero_le_two.trans hy₂
  have hSle (q : ℕ) (hq : q ∈ S) : q ≤ B :=
    (Nat.mem_primesLE.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hq).2).2).1
  have hS (q : ℕ) (hq : q ∈ S) : q.Prime ∧ (q : ℝ) ≤ y := by
    have hqS := (Finset.mem_erase.mp (Finset.mem_erase.mp hq).2).2
    exact
      ⟨(Nat.mem_primesLE.mp hqS).2,
        (Nat.cast_le.mpr (hSle q hq)).trans
          ((Nat.floor_le (mul_nonneg hκ hy₀)).trans (mul_le_of_le_one_left hy₀ hκ₁))⟩
  have hp (p : ℕ) (hp : p ∈ P) := (hP p hp).1
  have hP₂ : 2 ∉ P := fun hm ↦ (hPB 2 hm).not_ge hB₀
  have hS₂ : 2 ∉ S := fun hm ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1 rfl
  have hdisj : Disjoint P S :=
    Finset.disjoint_left.mpr (fun p hpP hpS ↦ (hPB p hpP).not_ge (hSle p hpS))
  have hoD := larsen_odd_prime_product P hp hP₂
  have hoR := larsen_odd_prime_product S (fun q hq ↦ (hS q hq).1) hS₂
  have hcR : (2 * R).Coprime D :=
    hoD.coprime_two_left.mul_left
      (larsen_coprime_prime_products P S hdisj hp (fun q hq ↦ (hS q hq).1))
  obtain ⟨hk, hform⟩ := AnalyticNumberTheory.AGP.larsen_form_shared_quotient (t := t) hcop hcR
  have hD : 0 < D := Finset.prod_pos (fun p hm ↦ (hp p hm).pos)
  have hQ (q : ℕ) (hq : q ∈ Q) :
    q.Prime ∧
      q % 4 = 3 ∧
      (Real.log U ≤ Real.log q ∧ Real.log q ≤ (5 / 4) * Real.log U) ∧
      ∃ d, d ∣ D ∧ q = d * k + 1 := by
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hq
    have hdD := hdiv d hd
    exact
      ⟨hprime d hd, AnalyticNumberTheory.AGP.larsen_form_mod_four hoR (hoD.of_dvd_nat hdD) hoc,
        larsen_sieve_form_log_range hs hy P S hP hS hc (Nat.pos_of_dvd_of_pos hdD hD)
          (Nat.le_of_dvd hD hdD) ht,
        d, hdD, hform d⟩
  have hprimeQ (q : ℕ) (hq : q ∈ Q) := (hQ q hq).1
  have hsize (q : ℕ) (hq : q ∈ Q) : B < q :=
    larsen_sieve_prime_gt_cutoff hs hy₂ hκ (hκ₁.trans_lt (one_lt_two.trans_le hy₂))
      (hprimeQ q hq).pos (hQ q hq).2.2.1.1
  have hqD (q : ℕ) (hq : q ∈ Q) : q.Coprime D := by
    apply (hprimeQ q hq).coprime_iff_not_dvd.mpr
    intro hd
    obtain ⟨p, hpP, hdqp⟩ := ((hprimeQ q hq).prime.dvd_finsetProd_iff id).mp hd
    have he := (Nat.prime_dvd_prime_iff_eq (hprimeQ q hq) (hp p hpP)).mp hdqp
    have hqY : y < (q : ℝ) :=
      Nat.lt_of_floor_lt
        (by
          simpa only [one_mul] using
            (larsen_sieve_prime_gt_cutoff hs hy₂ zero_le_one (one_lt_two.trans_le hy₂)
              (hprimeQ q hq).pos (hQ q hq).2.2.1.1))
    exact hqY.not_ge (he.symm ▸ (hP p hpP).2)
  have hsmall (ℓ : ℕ) (hℓ : ℓ ∈ Nat.primesLE B) (h₂ : ℓ ≠ 2) (he : ℓ ≠ e) : ℓ ∣ k :=
    (Finset.dvd_prod_of_mem id (Finset.mem_erase.mpr ⟨he, Finset.mem_erase.mpr ⟨h₂, hℓ⟩⟩)).trans
      ((dvd_mul_left R 2).trans (dvd_mul_right _ _))
  obtain ⟨color, hcolor⟩ :=
    exists_larsen_prime_color (e := e) Q hprimeQ hsize (fun q hq ↦ (hQ q hq).2.1)
      (fun q hq ↦
        let ⟨d, _, he⟩ := (hQ q hq).2.2.2;
        ⟨d, he⟩)
      hsmall
  let g (q : ℕ) : (ZMod D)ˣ := if h : q.Coprime D then ZMod.unitOfCoprime q h else 1
  refine ⟨color, g, hcR, hk, ?_, fun q hq ↦ (hQ q hq).2.2.1, ?_⟩
  · intro q hq
    dsimp only [g]
    rw [dite_eq_left (hqD q hq), ZMod.coe_unitOfCoprime]
  · intro V hV hmono hcard hprod
    exact
      ⟨fun q hq ↦ hprimeQ q (hV hq), hcard, fun q hq ↦ (hQ q (hV hq)).2.2.2, hprod, fun q hq ↦
        (hQ q (hV hq)).2.1, fun q hq ↦ hsize q (hV hq), fun p hpV q hqV ℓ hℓ _ _ ↦
        hcolor p (hV hpV) q (hV hqV) (hmono p hpV q hqV) ℓ hℓ⟩

/-- Enumerate the selected monochromatic pairs up to any requested count
whose fourfold value is within the supply. The enumeration preserves
endpoint injectivity, membership in the original blocks, and the pair test. -/
private theorem larsen_select_indexed_pairs {ι α : Type*} (I : Finset ι) (block : ι → Finset α)
    (color : α → Fin 4) (good : α → α → Prop) (fallback : α) {n : ℕ} (hn : 4 * n ≤ I.card)
    (hsize : ∀ i ∈ I, 5 ≤ (block i).card) (hdisj : (↑I : Set ι).PairwiseDisjoint block)
    (hgood : ∀ i ∈ I, ∀ a ∈ block i, ∀ b ∈ block i, a ≠ b → good a b) :
    ∃ (endpoint : ℕ × Bool → α) (hue : Fin 4),
      (↑(Finset.range n ×ˢ (Finset.univ : Finset Bool)) : Set (ℕ × Bool)).InjOn endpoint ∧
        ∀ i < n,
          ∃ j ∈ I,
            (∀ b, endpoint (i, b) ∈ block j ∧ color (endpoint (i, b)) = hue) ∧
              good (endpoint (i, false)) (endpoint (i, true)) := by
  obtain ⟨J, f, hue, hJ, hinj, hblock, hpair⟩ :=
    select_monochromatic_pairs I block color good hsize hdisj hgood
  have hnJ := Nat.le_of_mul_le_mul_left (hn.trans hJ) (by decide : 0 < 4)
  let e : J ≃ Fin J.card := Fintype.equivFinOfCardEq (Fintype.card_coe J)
  let index := (Fin.castLEEmb hnJ).trans e.symm.toEmbedding
  let endpoint (ib : ℕ × Bool) : α :=
    if hi : ib.1 < n then f ((index ⟨ib.1, hi⟩).val, ib.2) else fallback
  have hval (i : ℕ) (hi : i < n) (b : Bool) : endpoint (i, b) = f ((index ⟨i, hi⟩).val, b) := by
    dsimp only [endpoint]
    rw [dite_eq_left hi]
  refine ⟨endpoint, hue, ?_, fun i hi ↦ ?_⟩
  · rintro ⟨i, b⟩ hi ⟨j, b'⟩ hj he
    have hi' := Finset.mem_range.mp (Finset.mem_product.mp hi).1
    have hj' := Finset.mem_range.mp (Finset.mem_product.mp hj).1
    rw [hval i hi' b, hval j hj' b'] at he
    have hf :=
      hinj (Finset.mem_product.mpr ⟨(index ⟨i, hi'⟩).property, Finset.mem_univ _⟩)
        (Finset.mem_product.mpr ⟨(index ⟨j, hj'⟩).property, Finset.mem_univ _⟩) he
    have hb : b = b' := congrArg (fun z : { j // j ∈ I } × Bool ↦ z.2) hf
    exact Prod.ext (congrArg Fin.val (index.injective (Subtype.ext (congrArg Prod.fst hf)))) hb
  · let j := index ⟨i, hi⟩
    refine ⟨j.val.val, j.val.property, fun b ↦ ?_, ?_⟩
    · rw [hval i hi b]
      exact hblock j.val j.property b
    · rw [hval i hi false, hval i hi true]
      exact hpair j.val j.property

/-- From disjoint blocks of at least five prime outputs, form indexed
monochromatic pairs and keep the supplied pairwise test. Every subset of
the resulting prime endpoints with at least two elements and product one
has the local arithmetic certificate, including the moving base cutoff. -/
theorem larsen_sieve_cert_pairs {ι : Type*} {s y κ : ℝ} (hs : 2 ≤ s) (hy : 64 ≤ y) (hκ : 0 ≤ κ)
    (hκ₁ : κ ≤ 1) (P : Finset ℕ) (I : Finset ι) (block : ι → Finset ℕ) (good : ℕ → ℕ → Prop)
    (e c t n : ℕ) (hP : ∀ p ∈ P, p.Prime ∧ (p : ℝ) ≤ y) (hn : 4 * n ≤ I.card)
    (hsize : ∀ i ∈ I, 5 ≤ (block i).card) (hdisj : (↑I : Set ι).PairwiseDisjoint block)
    (hgood : ∀ i ∈ I, ∀ a ∈ block i, ∀ b ∈ block i, a ≠ b → good a b) :
    let B := ⌊κ * y⌋₊
    let S := ((Nat.primesLE B).erase 2).erase e
    let D := ∏ p ∈ P, p
    let R := ∏ q ∈ S, q
    let U := larsenSieveLength s y
    let k := 2 * R * (2 * D * t + c)
    let q := fun d ↦ AnalyticNumberTheory.AGP.larsenForm D R c d t
    let F := I.biUnion block
    let J := Finset.range n ×ˢ (Finset.univ : Finset Bool)
    2 ≤ B →
      (∀ p ∈ P, B < p) →
        Odd c →
          c.Coprime D →
            c ≤ 2 * D →
              t ∈ Finset.Ico U (2 * U) →
                (∀ d ∈ F, d ∣ D) →
                  (∀ d ∈ F, (q d).Prime) →
                    ∃ (d : ℕ × Bool → ℕ) (g : ℕ → (ZMod D)ˣ),
                      let Q := J.image (fun ib ↦ q (d ib))
                      (2 * R).Coprime D ∧
                        k.Coprime D ∧
                        (↑J : Set (ℕ × Bool)).InjOn d ∧
                        (∀ ib ∈ J, 0 < d ib ∧ d ib ∣ D) ∧
                        (∀ i < n, good (d (i, false)) (d (i, true))) ∧
                        (∀ p ∈ Q, (g p : ZMod D) = p) ∧
                        (∀ p ∈ Q, Real.log U ≤ Real.log p ∧ Real.log p ≤ (5 / 4) * Real.log U) ∧
                        ∀ V : Finset ℕ,
                          V ⊆ Q →
                            2 ≤ V.card →
                            (∏ p ∈ V, (p : ZMod D)) = 1 → ShortProductCert D k B V := by
  intro B S D R U k q F J hB hPB hoc hcop hc ht hdiv hprime
  obtain ⟨color, g, hcR, hk, hg, hlogs, hcert⟩ :=
    larsen_sieve_cert_data hs hy hκ hκ₁ P F e c t hP hB hPB hoc hcop hc ht hdiv hprime
  obtain ⟨d, hue, hd, hpairs⟩ :=
    larsen_select_indexed_pairs I block (fun d ↦ color (q d)) good 0 hn hsize hdisj hgood
  have hddata (ib : ℕ × Bool) (hib : ib ∈ J) : d ib ∈ F ∧ color (q (d ib)) = hue := by
    obtain ⟨i, b⟩ := ib
    have hi := Finset.mem_range.mp (Finset.mem_product.mp hib).1
    obtain ⟨j, hj, hm, _⟩ := hpairs i hi
    exact ⟨Finset.mem_biUnion.mpr ⟨j, hj, (hm b).1⟩, (hm b).2⟩
  let Q := J.image (fun ib ↦ q (d ib))
  have hQ (p : ℕ) (hp : p ∈ Q) : p ∈ F.image q ∧ color p = hue := by
    obtain ⟨ib, hib, rfl⟩ := Finset.mem_image.mp hp
    exact ⟨Finset.mem_image_of_mem _ (hddata ib hib).1, (hddata ib hib).2⟩
  have hD : 0 < D := Finset.prod_pos (fun p hp ↦ (hP p hp).1.pos)
  have hpair (i : ℕ) (hi : i < n) : good (d (i, false)) (d (i, true)) := by
    obtain ⟨_, _, _, h⟩ := hpairs i hi
    exact h
  refine
    ⟨d, g, hcR, hk, hd, ?_, hpair, fun p hp ↦ hg p (hQ p hp).1, fun p hp ↦ hlogs p (hQ p hp).1, ?_⟩
  · intro ib hib
    have hf := hdiv (d ib) (hddata ib hib).1
    exact ⟨Nat.pos_of_dvd_of_pos hf hD, hf⟩
  · intro V hV hcard hprod
    exact
      hcert V (fun p hp ↦ (hQ p (hV hp)).1)
        (fun a ha b hb ↦ (hQ a (hV ha)).2.trans (hQ b (hV hb)).2.symm) hcard hprod

/-- The chosen prefix contains exactly twice as many endpoints as pairs.
Rounding `T/4` upward preserves the lower bound `T/2` on its endpoint count. -/
theorem larsen_prefix_pair_count (q : ℕ × Bool → ℕ) {T : ℝ} {n hi : ℕ} (hlo : ⌈T / 4⌉₊ ≤ n)
    (hn : n ≤ hi)
    (hinj : (↑(Finset.range hi ×ˢ (Finset.univ : Finset Bool)) : Set (ℕ × Bool)).InjOn q) :
    let Q := (Finset.range n ×ˢ (Finset.univ : Finset Bool)).image q
    Q.card = 2 * n ∧ T / 2 ≤ (Q.card : ℝ) := by
  intro Q
  have hsub :=
    Finset.product_subset_product (Finset.range_mono hn)
      (Finset.Subset.refl (Finset.univ : Finset Bool))
  have hcard : Q.card = 2 * n := by
    simpa only [Finset.card_range] using
      larsen_pair_endpoints_card (Finset.range n) q (hinj.mono hsub)
  have hceil : T / 4 ≤ (n : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hlo)
  refine ⟨hcard, ?_⟩
  rw [hcard, Nat.cast_mul, Nat.cast_ofNat]
  linarith only [hceil]

/-- Bound the normalization log by a polynomial in the sieve parameter
using the individual upper bounds on the four positive factors. -/
private theorem larsen_log_normalization {y A G N W : ℝ} (m : ℕ) (hy : 1 ≤ y) (hA : 0 < A)
    (hG : 0 < G) (hN : 0 < N) (hW : 0 < W) (hlogA : Real.log A ≤ y) (hlogG : Real.log G ≤ 3 * y)
    (hlogN : Real.log N ≤ 1 + y) (hWmax : W ≤ y ^ (m + 1)) :
    Real.log ((A * (G * (N * W))) ^ 2) ≤ 14 * y ^ (m + 1) := by
  have hyPow : y ≤ y ^ (m + 1) := by
    simpa only [pow_one] using (pow_le_pow_right₀ hy (Nat.succ_le_succ (Nat.zero_le m)))
  have hlogW := (Real.log_le_sub_one_of_pos hW).trans (sub_le_self W zero_le_one)
  rw [Real.log_pow, Real.log_mul hA.ne' (mul_ne_zero hG.ne' (mul_ne_zero hN.ne' hW.ne')),
    Real.log_mul hG.ne' (mul_ne_zero hN.ne' hW.ne'), Real.log_mul hN.ne' hW.ne', Nat.cast_ofNat]
  linarith only [hlogA, hlogG, hlogN, hlogW, hWmax, hyPow, hy]

/-- A positive normalization base of at least two has square log at least one. -/
private theorem larsen_normalization_log_one {P : ℝ} (hP : 2 ≤ P) : 1 ≤ Real.log (P ^ 2) := by
  have h₂ : (1 / 2 : ℝ) ≤ Real.log 2 :=
    (by norm_num only : (1 / 2 : ℝ) ≤ 0.6931471803).trans Real.log_two_gt_d9.le
  have hlog := h₂.trans (Real.log_le_log zero_lt_two hP)
  rw [Real.log_pow, Nat.cast_ofNat]
  linarith only [hlog]

/-- The rounded prefix lengths bound the real count of both endpoints per pair. -/
private theorem larsen_pair_prefix_real_bounds {T : ℝ} {n : ℕ} (hT : 0 ≤ T) (hlo : ⌈T / 4⌉₊ ≤ n)
    (hhi : n ≤ ⌊T⌋₊) : T / 2 ≤ (2 : ℝ) * n ∧ (2 : ℝ) * n ≤ 2 * T := by
  have hlo' : T / 4 ≤ (n : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hlo)
  have hhi' : (n : ℝ) ≤ T := (Nat.cast_le.mpr hhi).trans (Nat.floor_le hT)
  exact ⟨by linarith only [hlo'], mul_le_mul_of_nonneg_left hhi' zero_le_two⟩

/-- The fifth and second powers of a nonnegative exponent bounded at rate
`α / 10` are both bounded by the exponential at rate `α / 2`. -/
private theorem larsen_exponent_pow_le {α z l : ℝ} (hα : 0 < α) (hz : 0 ≤ z) (hl₀ : 0 ≤ l)
    (hl : l ≤ Real.exp ((α / 10) * z)) {k : ℕ} (hk : k ≤ 5) : l ^ k ≤ Real.exp ((α / 2) * z) := by
  refine (pow_le_pow_left₀ hl₀ hl k).trans ?_
  rw [← Real.exp_natCast_mul]
  apply Real.exp_le_exp.mpr
  have hk' : (k : ℝ) ≤ 5 := Nat.cast_le.mpr hk
  calc
    _ ≤ 5 * ((α / 10) * z) :=
      mul_le_mul_of_nonneg_right hk' (mul_nonneg (div_nonneg hα.le (by norm_num only)) hz)
    _ = _ := by ring

/-- On the sieve scale `z = y / log y`, an exponent bounded by
`exp ((α / 10) * z)` meets both Gaussian size conditions for any endpoint set
of size at least `exp (α * z) / 2`. The group and normalization logs
must be nonnegative and bounded by `3 * y` and `14 * y ^ d`. -/
private theorem larsen_exponent_budget_eventually {α : ℝ} (hα : 0 < α) (d : ℕ) :
    ∀ᶠ y : ℝ in Filter.atTop,
      let z := y / Real.log y
      ∀ {l G Φ N : ℝ},
        0 ≤ l →
          l ≤ Real.exp ((α / 10) * z) →
          0 ≤ Real.log G →
          Real.log G ≤ 3 * y →
          0 ≤ Real.log Φ →
          Real.log Φ ≤ 14 * y ^ d →
          Real.exp (α * z) / 2 ≤ N → (l * Real.log G) ^ 5 ≤ N ∧ 64 * l ^ 2 * Real.log Φ ≤ N := by
  filter_upwards [Filter.eventually_ge_atTop (2 : ℝ),
    larsen_pow_le_exp 5 (half_pos hα) (δ := 1 / 486) (by norm_num only),
    larsen_pow_le_exp d (half_pos hα) (δ := 1 / 1792) (by norm_num only)] with y hy h₅ hd
  intro z l G Φ N hl₀ hl hG₀ hG hΦ₀ hΦ hN
  have hy₀ := (zero_lt_two.trans_le hy).le
  have hz : 0 ≤ z := div_nonneg hy₀ (Real.log_nonneg (one_le_two.trans hy))
  have hE : 0 ≤ Real.exp ((α / 2) * z) := (Real.exp_pos _).le
  have hprod : Real.exp ((α / 2) * z) * (Real.exp ((α / 2) * z) / 2) ≤ N := by
    have he : (α / 2) * z + (α / 2) * z = α * z := by ring
    rw [← mul_div_assoc, ← Real.exp_add, he]
    exact hN
  constructor
  · rw [mul_pow]
    refine
      (mul_le_mul (larsen_exponent_pow_le hα hz hl₀ hl (k := 5) le_rfl) (pow_le_pow_left₀ hG₀ hG 5)
            (pow_nonneg hG₀ _) hE).trans
        ?_
    refine (mul_le_mul_of_nonneg_left ?_ hE).trans hprod
    rw [mul_pow]
    norm_num only at h₅ ⊢
    linarith only [h₅]
  · calc
      _ ≤ 64 * Real.exp ((α / 2) * z) * (14 * y ^ d) :=
        mul_le_mul
          (mul_le_mul_of_nonneg_left
            (larsen_exponent_pow_le hα hz hl₀ hl (k := 2) (by norm_num only)) (by norm_num only))
          hΦ hΦ₀ (mul_nonneg (by norm_num only) hE)
      _ = Real.exp ((α / 2) * z) * (896 * y ^ d) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left (by linarith only [hd]) hE).trans hprod

/-- The normalization and displacement estimates, with the polynomial log bounds
used to absorb powers of the Carmichael exponent. -/
theorem larsen_prefix_gaussian_bounds {s α γ : ℝ} (hs : 2 ≤ s) (hα : 0 < α) (hα₁ : α ≤ 1)
    (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (m : ℕ) (hm : s + 1 ≤ (m : ℝ)) :
    ∀ᶠ y : ℝ in Filter.atTop,
      let T := Real.exp (α * (y / Real.log y))
      let A := Real.exp (γ * (y / Real.log y))
      ∀ (P : Finset ℕ) (n : ℕ) (G W : ℝ),
        (∀ p ∈ P, p.Prime ∧ (p : ℝ) ≤ y) →
          1 ≤ G →
            G ≤ ∏ p ∈ P, (p : ℝ) →
              ⌈T / 4⌉₊ ≤ n →
                n ≤ ⌊T⌋₊ →
                  1 ≤ W →
                    W ≤ (5 / 4) * Real.log (larsenSieveLength s y) →
                      let N : ℝ := 2 * n
                      let Φ := (A * (G * (N * W))) ^ 2
                      (1960000 ≤ N ∧
                          1 ≤ A * W ∧
                          1 ≤ Real.log Φ ∧
                          Real.log Φ ≤ Real.log 2 * N / 4 ∧
                          (∀ r β : ℝ, r ≤ W → β ≤ W + 2 * r → β ≤ Real.sqrt N * W / 36)) ∧
                        Real.log G ≤ 3 * y ∧ Real.log Φ ≤ 14 * y ^ (m + 1) := by
  have hlog₂ : 0 < Real.log 2 := Real.log_pos (by norm_num only)
  filter_upwards [Filter.eventually_ge_atTop (max 2 (Real.exp 1)),
    larsen_sieve_length_bounds (α := 0) hs m hm,
    larsen_pow_le_exp 0 hα (δ := 1 / 3920000) (by norm_num only),
    larsen_pow_le_exp (m + 1) hα (δ := Real.log 2 / 112) (div_pos hlog₂ (by norm_num only))] with y
    hy hU hbig hpoly
  intro T A P n G W hP hG hGD hlo hhi hW hWmax N Φ
  have hy₂ := (le_max_left _ _).trans hy
  have hy₁ := (by norm_num only : (1 : ℝ) ≤ 2).trans hy₂
  have hy₀ := zero_lt_one.trans_le hy₁
  have hylog : 1 ≤ Real.log y := by
    have h := Real.log_le_log (Real.exp_pos 1) ((le_max_right _ _).trans hy)
    rwa [Real.log_exp] at h
  have hz₀ : 0 ≤ y / Real.log y := div_nonneg hy₀.le (zero_le_one.trans hylog)
  have hz : y / Real.log y ≤ y := by
    apply (div_le_iff₀ (zero_lt_one.trans_le hylog)).mpr
    exact le_mul_of_one_le_right hy₀.le hylog
  have hT : 0 < T := Real.exp_pos _
  obtain ⟨hNlo, hNhi⟩ := larsen_pair_prefix_real_bounds hT.le hlo hhi
  have hN : 1960000 ≤ N := by
    rw [pow_zero] at hbig
    linarith only [hbig, hNlo]
  have hN₀ : 0 < N := (by norm_num only : (0 : ℝ) < 1960000).trans_le hN
  have hA : 1 ≤ A := by
    dsimp only [A]
    rw [← Real.exp_zero]
    exact Real.exp_monotone (mul_nonneg hγ hz₀)
  have hlogA : Real.log A ≤ y := by
    dsimp only [A]
    rw [Real.log_exp]
    exact (mul_le_of_le_one_left hz₀ hγ₁).trans hz
  have hG₀ := zero_lt_one.trans_le hG
  have hlogG : Real.log G ≤ 3 * y := by
    have h₄ := Real.log_le_sub_one_of_pos (by norm_num only : (0 : ℝ) < 4)
    exact
      ((Real.log_le_log hG₀ hGD).trans (larsen_log_prime_product P hy₀.le hP)).trans
        (by linarith only [mul_le_mul_of_nonneg_right h₄ hy₀.le])
  have hlogN : Real.log N ≤ 1 + y := by
    have h := Real.log_le_log hN₀ hNhi
    have h₂ := Real.log_le_sub_one_of_pos (by norm_num only : (0 : ℝ) < 2)
    dsimp only [T] at h
    rw [Real.log_mul zero_lt_two.ne' (Real.exp_pos _).ne', Real.log_exp] at h
    linarith only [h, h₂, (mul_le_of_le_one_left hz₀ hα₁).trans hz]
  have hWpow : W ≤ y ^ (m + 1) := by
    rw [pow_succ]
    refine hWmax.trans ((mul_le_mul_of_nonneg_left hU.2.2 (by norm_num only)).trans ?_)
    rw [mul_comm (5 / 4 : ℝ)]
    exact
      mul_le_mul_of_nonneg_left ((by norm_num only : (5 / 4 : ℝ) ≤ 2).trans hy₂)
        (pow_nonneg hy₀.le _)
  have hΦpoly : Real.log Φ ≤ 14 * y ^ (m + 1) :=
    larsen_log_normalization m hy₁ (zero_lt_one.trans_le hA) hG₀ hN₀ (zero_lt_one.trans_le hW) hlogA
      hlogG hlogN hWpow
  have hΦhi : Real.log Φ ≤ Real.log 2 * N / 4 := by
    calc
      _ ≤ 14 * y ^ (m + 1) := hΦpoly
      _ ≤ 14 * (Real.log 2 / 112 * T) := mul_le_mul_of_nonneg_left hpoly (by norm_num only)
      _ = Real.log 2 * (T / 2) / 4 := by ring
      _ ≤ _ :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hNlo hlog₂.le) (by norm_num only)
  have hΦlo : 1 ≤ Real.log Φ := by
    apply larsen_normalization_log_one
    refine ((by norm_num only : (2 : ℝ) ≤ 1960000).trans hN).trans ?_
    exact
      (le_mul_of_one_le_right hN₀.le hW).trans
        ((le_mul_of_one_le_left (mul_nonneg hN₀.le (zero_le_one.trans hW)) hG).trans
          (le_mul_of_one_le_left (mul_nonneg hG₀.le (mul_nonneg hN₀.le (zero_le_one.trans hW))) hA))
  refine ⟨⟨hN, one_le_mul_of_one_le_of_one_le hA hW, hΦlo, hΦhi, ?_⟩, hlogG, hΦpoly⟩
  intro r β hr hβ
  have hrN : 108 ≤ Real.sqrt N :=
    (Real.le_sqrt (by norm_num only) hN₀.le).mpr
      (by
        norm_num only [pow_two]; linarith only [hN])
  have hmul := mul_le_mul_of_nonneg_right hrN (zero_le_one.trans hW)
  linarith only [hr, hβ, hmul]

/-- Every rounded prefix in a sufficiently large sieve parameter has
large endpoint count and a controlled Gaussian normalization log. The
auxiliary group order is bounded by a product of primes up to `y`, and
a target displacement of at most `W + 2 * r` fits the pruning budget. -/
theorem larsen_prefix_gaussian_size {s α γ : ℝ} (hs : 2 ≤ s) (hα : 0 < α) (hα₁ : α ≤ 1) (hγ : 0 ≤ γ)
    (hγ₁ : γ ≤ 1) (m : ℕ) (hm : s + 1 ≤ (m : ℝ)) :
    ∀ᶠ y : ℝ in Filter.atTop,
      let T := Real.exp (α * (y / Real.log y))
      let A := Real.exp (γ * (y / Real.log y))
      ∀ (P : Finset ℕ) (n : ℕ) (G W : ℝ),
        (∀ p ∈ P, p.Prime ∧ (p : ℝ) ≤ y) →
          1 ≤ G →
            G ≤ ∏ p ∈ P, (p : ℝ) →
              ⌈T / 4⌉₊ ≤ n →
                n ≤ ⌊T⌋₊ →
                  1 ≤ W →
                    W ≤ (5 / 4) * Real.log (larsenSieveLength s y) →
                      let N : ℝ := 2 * n
                      let Φ := (A * (G * (N * W))) ^ 2
                      1960000 ≤ N ∧
                        1 ≤ A * W ∧
                        1 ≤ Real.log Φ ∧
                        Real.log Φ ≤ Real.log 2 * N / 4 ∧
                        (∀ r β : ℝ, r ≤ W → β ≤ W + 2 * r → β ≤ Real.sqrt N * W / 36) := by
  filter_upwards [larsen_prefix_gaussian_bounds hs hα hα₁ hγ hγ₁ m hm] with y H
  intro T A P n G W hP hG hGD hlo hhi hW hWmax
  exact (H P n G W hP hG hGD hlo hhi hW hWmax).1

/-- For a prefix formed using auxiliary primes up to `y` with `y ^ a`-smooth
predecessors, the Carmichael exponent meets both size conditions for Gaussian
subset counting. The group order is at most the auxiliary prime product. -/
theorem larsen_smooth_prefix_exponent {s α γ a : ℝ} (hs : 2 ≤ s) (hα : 0 < α) (hα₁ : α ≤ 1)
    (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (ha : 0 ≤ a) (ha₁ : a < 1) (m : ℕ) (hm : s + 1 ≤ (m : ℝ)) :
    ∀ᶠ y : ℝ in Filter.atTop,
      let T := Real.exp (α * (y / Real.log y))
      let A := Real.exp (γ * (y / Real.log y))
      ∀ (P : Finset ℕ) (n : ℕ) (G W : ℝ),
        (∀ p ∈ P, p.Prime ∧ (p : ℝ) ≤ y) →
          (∀ p ∈ P, ∀ q ∈ (p - 1).primeFactors, (q : ℝ) ≤ y ^ a) →
            1 ≤ G →
              G ≤ ∏ p ∈ P, (p : ℝ) →
                ⌈T / 4⌉₊ ≤ n →
                  n ≤ ⌊T⌋₊ →
                    1 ≤ W →
                      W ≤ (5 / 4) * Real.log (larsenSieveLength s y) →
                        let N : ℝ := 2 * n
                        let Φ := (A * (G * (N * W))) ^ 2
                        let l := (ArithmeticFunction.carmichael (P.prod id) : ℝ)
                        (l * Real.log G) ^ 5 ≤ N ∧ 64 * l ^ 2 * Real.log Φ ≤ N := by
  have hε : 0 < α / 10 := div_pos hα (by norm_num only)
  filter_upwards [larsen_prefix_gaussian_bounds hs hα hα₁ hγ hγ₁ m hm,
    larsen_exponent_budget_eventually hα (m + 1),
    AnalyticNumberTheory.AGP.carmichael_smooth_prod_eventually ha ha₁ hε] with y H B C
  intro T A P n G W hP hsmooth hG hGD hlo hhi hW hWmax N Φ l
  obtain ⟨⟨_, _, hΦ₀, _, _⟩, hlogG, hΦ⟩ := H P n G W hP hG hGD hlo hhi hW hWmax
  have hN := (larsen_pair_prefix_real_bounds (Real.exp_pos _).le hlo hhi).1
  exact
    B (Nat.cast_nonneg _) (C P hP hsmooth) (Real.log_nonneg hG) hlogG (zero_le_one.trans hΦ₀) hΦ hN

/-- A bounded step gives a prefix below the target within one step, by
induction on the upper prefix length. -/
private theorem exists_prefix_below (center : ℕ → ℝ) {lo hi : ℕ} {x step : ℝ} (hlo : lo ≤ hi)
    (hxlo : center lo ≤ x) (hxhi : x ≤ center hi) (hstep₀ : 0 ≤ step)
    (hstep : ∀ n, lo ≤ n → n < hi → center (n + 1) ≤ center n + step) :
    ∃ n, lo ≤ n ∧ n ≤ hi ∧ center n ≤ x ∧ x ≤ center n + step := by
  induction hi, hlo using Nat.le_induction with
  | base => exact ⟨lo, le_rfl, le_rfl, hxlo, hxhi.trans (le_add_of_nonneg_right hstep₀)⟩
  | succ hi hli ih =>
    by_cases hx : x ≤ center hi
    · obtain ⟨n, hn, hni, hleft, hright⟩ :=
        ih hx (fun j hj hji ↦ hstep j hj (hji.trans (Nat.lt_succ_self hi)))
      exact ⟨n, hn, hni.trans (Nat.le_succ hi), hleft, hright⟩
    · exact
        ⟨hi, hli, Nat.le_succ hi, le_of_not_ge hx, hxhi.trans (hstep hi hli (Nat.lt_succ_self hi))⟩

/-- Endpoint log bounds and injectivity give a prefix whose half log sum
admits a nonnegative displacement to the padded target. -/
private theorem larsen_pair_center (q : ℕ × Bool → ℕ) {lo hi : ℕ} {x L W r : ℝ} (hlo : lo ≤ hi)
    (hW : 0 ≤ W) (hr : 0 < r)
    (hinj : (↑(Finset.range hi ×ˢ (Finset.univ : Finset Bool)) : Set (ℕ × Bool)).InjOn q)
    (hlog : ∀ i < hi, ∀ b, L ≤ Real.log (q (i, b)) ∧ Real.log (q (i, b)) ≤ W)
    (hxlo : (lo : ℝ) * W ≤ x) (hxhi : x ≤ (hi : ℝ) * L) :
    ∃ n,
      lo ≤ n ∧
        n ≤ hi ∧
        ∃ β : ℝ,
          0 ≤ β ∧
            β ≤ W + 2 * r ∧
            (∑ p ∈ (Finset.range n ×ˢ (Finset.univ : Finset Bool)).image q, Real.log p) / 2 + β =
              x + 2 * r := by
  let weight (i : ℕ) := (Real.log (q (i, true)) + Real.log (q (i, false))) / 2
  let center (n : ℕ) := ∑ i ∈ Finset.range n, weight i
  have hw (i : ℕ) (hi : i < hi) : L ≤ weight i ∧ weight i ≤ W := by
    dsimp only [weight]
    have ht := hlog i hi true
    have hf := hlog i hi false
    constructor
    · linarith only [ht.1, hf.1]
    · linarith only [ht.2, hf.2]
  have hl : center lo ≤ (lo : ℝ) * W := by
    simpa only [center, Finset.sum_const, Finset.card_range, nsmul_eq_mul] using
      (Finset.sum_le_sum (s := Finset.range lo) (f := weight) (g := fun _ ↦ W) fun i hi ↦
        (hw i ((Finset.mem_range.mp hi).trans_le hlo)).2)
  have hh : (hi : ℝ) * L ≤ center hi := by
    simpa only [center, Finset.sum_const, Finset.card_range, nsmul_eq_mul] using
      (Finset.sum_le_sum (s := Finset.range hi) (f := fun _ ↦ L) (g := weight) fun i hi ↦
        (hw i (Finset.mem_range.mp hi)).1)
  have hstep (n : ℕ) (_ : lo ≤ n) (hn : n < hi) : center (n + 1) ≤ center n + W := by
    dsimp only [center]
    rw [Finset.sum_range_succ]
    exact add_le_add le_rfl (hw n hn).2
  obtain ⟨n, hnlo, hnhi, hleft, hright⟩ :=
    exists_prefix_below center hlo (hl.trans hxlo) (hxhi.trans hh) hW hstep
  have heq :
    (∑ p ∈ (Finset.range n ×ˢ (Finset.univ : Finset Bool)).image q, Real.log p) / 2 = center n := by
    have hinj' :=
      hinj.mono
        (Finset.product_subset_product (Finset.range_mono hnhi)
          (Finset.Subset.refl (Finset.univ : Finset Bool)))
    rw [Finset.sum_image hinj', Finset.sum_product, Finset.sum_div]
    simp only [center, weight, Fintype.sum_bool]
  refine ⟨n, hnlo, hnhi, x - center n + 2 * r, ?_, ?_, ?_⟩
  · linarith only [hleft, hr]
  · linarith only [hright]
  · rw [heq]
    ring

/-- Rounding a quarter of the pair budget up and the full budget down
still brackets the target window when the endpoint logs differ by at most
a factor of `5/4`. The `60` threshold absorbs the two unit rounding errors. -/
private theorem larsen_window_pair_count_bounds {s α y W : ℝ}
    (hL : 0 ≤ Real.log (larsenSieveLength s y))
    (hW : W ≤ (5 / 4) * Real.log (larsenSieveLength s y))
    (hT : 60 ≤ Real.exp (α * (y / Real.log y))) :
    let L := Real.log (larsenSieveLength s y)
    let T := Real.exp (α * (y / Real.log y))
    let lo := ⌈T / 4⌉₊
    let hi := ⌊T⌋₊
    lo ≤ hi ∧
      (lo : ℝ) * W ≤ Real.log (larsenWindowLower s α y) ∧
      Real.log (larsenWindowUpper s α y) ≤ (hi : ℝ) * L := by
  intro L T lo hi
  have ht : 0 ≤ T := (Real.exp_pos _).le
  have hlo : (lo : ℝ) < T / 4 + 1 := Nat.ceil_lt_add_one (div_nonneg ht (by norm_num only))
  have hhi : T < (hi : ℝ) + 1 := Nat.lt_floor_add_one T
  have h₁ : (lo : ℝ) * (5 / 4) ≤ T / 3 := by linarith only [hlo, hT]
  have h₂ : (11 / 12) * T ≤ (hi : ℝ) := by linarith only [hhi, hT]
  refine ⟨Nat.cast_le.mp (show (lo : ℝ) ≤ hi by linarith only [hlo, hhi, hT]), ?_, ?_⟩
  · rw [larsenWindowLower, Real.log_exp]
    calc
      (lo : ℝ) * W ≤ (lo : ℝ) * ((5 / 4) * L) := mul_le_mul_of_nonneg_left hW (Nat.cast_nonneg lo)
      _ = ((lo : ℝ) * (5 / 4)) * L := by rw [mul_assoc]
      _ ≤ T / 3 * L := mul_le_mul_of_nonneg_right h₁ hL
      _ = L / 3 * T := by ring
  · rw [larsenWindowUpper, Real.log_exp]
    calc
      (11 / 12 : ℝ) * L * T = ((11 / 12) * T) * L := mul_right_comm _ _ _
      _ ≤ (hi : ℝ) * L := mul_le_mul_of_nonneg_right h₂ hL

/-- Choose a prefix for `X` in the rounded Larsen window. A supplier of
centered certificates for the allowed prefixes gives at least `m` products
in the open interval `(X, X * exp (4 * r))`. Padding by `2 * r` places the
entire closed log window of radius `r` strictly inside the open interval. -/
theorem larsen_window_pair_products {s α y X W r : ℝ} {D k B m : ℕ} (q : ℕ × Bool → ℕ)
    (hL : 0 ≤ Real.log (larsenSieveLength s y)) (hW₀ : 0 ≤ W)
    (hW : W ≤ (5 / 4) * Real.log (larsenSieveLength s y))
    (hT : 60 ≤ Real.exp (α * (y / Real.log y))) (hr : 0 < r)
    (hX : X ∈ Set.Icc (larsenWindowLower s α y) (larsenWindowUpper s α y)) :
    let L := Real.log (larsenSieveLength s y)
    let T := Real.exp (α * (y / Real.log y))
    let lo := ⌈T / 4⌉₊
    let hi := ⌊T⌋₊
    (↑(Finset.range hi ×ˢ (Finset.univ : Finset Bool)) : Set (ℕ × Bool)).InjOn q →
      (∀ i < hi, ∀ b, L ≤ Real.log (q (i, b)) ∧ Real.log (q (i, b)) ≤ W) →
      (∀ n,
        lo ≤ n →
          n ≤ hi →
          ∀ β : ℝ,
            0 ≤ β →
              β ≤ W + 2 * r →
              ∃ F : Finset (Finset ℕ),
                m ≤ F.card ∧
                  (∀ S ∈ F, ShortProductCert D k B S) ∧
                  ∀ S ∈ F,
                    |Real.log (↑(∏ p ∈ S, p : ℕ) : ℝ) -
                          (∑ p ∈ (Finset.range n ×ˢ (Finset.univ : Finset Bool)).image q,
                              Real.log p) /
                            2 -
                          β| ≤
                      r) →
      ∃ F : Finset (Finset ℕ),
        m ≤ F.card ∧
          (∀ S ∈ F, ShortProductCert D k B S) ∧
          ∀ S ∈ F, X < ((∏ p ∈ S, p : ℕ) : ℝ) ∧ ((∏ p ∈ S, p : ℕ) : ℝ) < X * Real.exp (4 * r) := by
  intro L T lo hi hinj hlog hsupply
  obtain ⟨hlo, hloScale, hhiScale⟩ := larsen_window_pair_count_bounds hL hW hT
  have hLower : 0 < larsenWindowLower s α y := Real.exp_pos _
  have hx : 0 < X := hLower.trans_le hX.1
  have hleft := hloScale.trans (Real.log_le_log hLower hX.1)
  have hright := (Real.log_le_log hx hX.2).trans hhiScale
  obtain ⟨n, hnlo, hnhi, β, hb, hbW, hcenter⟩ :=
    larsen_pair_center q hlo hW₀ hr hinj hlog hleft hright
  obtain ⟨F, hF, hcert, hwin⟩ := hsupply n hnlo hnhi β hb hbW
  refine ⟨F, hF, hcert, fun S hS ↦ ?_⟩
  have hP : 0 < ((∏ p ∈ S, p : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Finset.prod_pos (fun p hp ↦ ((hcert S hS).prime p hp).pos))
  obtain ⟨hl', hh'⟩ := abs_le.mp (hwin S hS)
  constructor
  · have h : Real.log X < Real.log (↑(∏ p ∈ S, p : ℕ) : ℝ) := by linarith only [hr, hcenter, hl']
    simpa only [Real.exp_log hx, Real.exp_log hP] using Real.exp_lt_exp.mpr h
  · have h : Real.log (↑(∏ p ∈ S, p : ℕ) : ℝ) < Real.log X + 4 * r := by
      linarith only [hr, hcenter, hh']
    simpa only [Real.exp_add, Real.exp_log hx, Real.exp_log hP] using Real.exp_lt_exp.mpr h

/-- An ordered family of distinct divisors in one sieve block supplies the
endpoint data for target selection. For each sufficiently large parameter,
a centered certificate supplier gives the stated number of products in the
open target interval, with the block's common quotient coprime to the modulus. -/
theorem larsen_window_sieve_products {s α : ℝ} (hs : 2 ≤ s) (hα : 0 < α) :
    ∀ᶠ y : ℝ in Filter.atTop,
      ∀ {X r : ℝ} {B m : ℕ} (P S : Finset ℕ) (c t : ℕ) (d : ℕ × Bool → ℕ),
        (∀ p ∈ P, p.Prime ∧ (p : ℝ) ≤ y) →
          (∀ p ∈ S, p.Prime ∧ (p : ℝ) ≤ y) →
            0 < r →
              X ∈ Set.Icc (larsenWindowLower s α y) (larsenWindowUpper s α y) →
                let D : ℕ := ∏ p ∈ P, p
                let R : ℕ := ∏ p ∈ S, p
                let U := larsenSieveLength s y
                let k := 2 * R * (2 * D * t + c)
                let W : ℝ := (5 / 4) * Real.log U
                let T := Real.exp (α * (y / Real.log y))
                let lo := ⌈T / 4⌉₊
                let hi := ⌊T⌋₊
                let J := Finset.range hi ×ˢ (Finset.univ : Finset Bool)
                let q (i : ℕ × Bool) := AnalyticNumberTheory.AGP.larsenForm D R c (d i) t
                c ≤ 2 * D →
                  c.Coprime D →
                  (2 * R).Coprime D →
                  t ∈ Finset.Ico U (2 * U) →
                  (↑J : Set (ℕ × Bool)).InjOn d →
                  (∀ i ∈ J, 0 < d i ∧ d i ∣ D) →
                  (∀ n,
                    lo ≤ n →
                      n ≤ hi →
                      ∀ β : ℝ,
                        0 ≤ β →
                          β ≤ W + 2 * r →
                          ∃ F : Finset (Finset ℕ),
                            m ≤ F.card ∧
                              (∀ A ∈ F, ShortProductCert D k B A) ∧
                              ∀ A ∈ F,
                                |Real.log (↑(∏ p ∈ A, p : ℕ) : ℝ) -
                                      (∑
                                          p ∈
                                            (Finset.range n ×ˢ (Finset.univ : Finset Bool)).image q,
                                          Real.log p) /
                                        2 -
                                      β| ≤
                                  r) →
                  k.Coprime D ∧
                    ∃ F : Finset (Finset ℕ),
                      m ≤ F.card ∧
                        (∀ A ∈ F, ShortProductCert D k B A) ∧
                        ∀ A ∈ F,
                          X < ((∏ p ∈ A, p : ℕ) : ℝ) ∧
                            ((∏ p ∈ A, p : ℕ) : ℝ) < X * Real.exp (4 * r) := by
  filter_upwards [Filter.eventually_ge_atTop (64 : ℝ), larsen_pair_budget_eventually hα] with y hy
    hT
  intro X r B m P S c t d hP hS hr hX D R U k W T lo hi J q hc hcop hR ht hinj hdata hsupply
  have hD : 0 < D := Finset.prod_pos (fun p hp ↦ (hP p hp).1.pos)
  have hy₀ := (by norm_num only : (0 : ℝ) ≤ 64).trans hy
  have hL : 0 ≤ Real.log U := (Real.rpow_nonneg hy₀ s).trans (larsen_sieve_log_bounds hy₀).1
  have hW : 0 ≤ W := mul_nonneg (by norm_num only) hL
  have hq : (↑J : Set (ℕ × Bool)).InjOn q :=
    AnalyticNumberTheory.AGP.larsen_forms_injOn (fun _ ↦ c) d (fun _ ↦ t) hR
      (fun i hi ↦ (hdata i hi).2) (fun _ _ ↦ hcop) hinj
  have hlogs (i : ℕ) (hi' : i < hi) (b : Bool) :
    Real.log U ≤ Real.log (q (i, b)) ∧ Real.log (q (i, b)) ≤ W := by
    have hmem : (i, b) ∈ J := Finset.mem_product.mpr ⟨Finset.mem_range.mpr hi', Finset.mem_univ _⟩
    obtain ⟨hd, hdD⟩ := hdata (i, b) hmem
    exact larsen_sieve_form_log_range hs hy P S hP hS hc hd (Nat.le_of_dvd hD hdD) ht
  exact
    ⟨(AnalyticNumberTheory.AGP.larsen_form_shared_quotient (t := t) hcop hR).1,
      larsen_window_pair_products q hL hW le_rfl hT hr hX hq hlogs hsupply⟩

/-- A conclusion available in every sufficiently late rounded window holds
for every sufficiently large real target by overlap and cofinality. -/
private theorem larsen_eventually_of_windows {s α : ℝ} (hs : 2 ≤ s) (hα : 0 ≤ α) (hα₁ : α ≤ 1)
    (P : ℝ → Prop)
    (hlocal :
      ∀ᶠ y : ℝ in Filter.atTop,
        ∀ X ∈ Set.Icc (larsenWindowLower s α y) (larsenWindowUpper s α y), P X) :
    ∀ᶠ X : ℝ in Filter.atTop, P X := by
  obtain ⟨A, hA⟩ := Filter.eventually_atTop.mp (larsen_rounded_windows_overlap hs hα hα₁)
  obtain ⟨B, hB⟩ := Filter.eventually_atTop.mp hlocal
  let Y := max 1 (max A B)
  let lower (n : ℕ) := larsenWindowLower s α (Y + n)
  let upper (n : ℕ) := larsenWindowUpper s α (Y + n)
  have hY : 1 ≤ Y := le_max_left _ _
  have hle (n : ℕ) : Y ≤ Y + (n : ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg n)
  have hoverlap (n : ℕ) : lower (n + 1) ≤ upper n := by
    have hn : A ≤ Y + (n : ℝ) := ((le_max_left A B).trans (le_max_right 1 _)).trans (hle n)
    simpa only [lower, upper, larsenWindowLower, larsenWindowUpper, Nat.cast_succ,
      ← add_assoc] using Real.exp_monotone (hA _ hn)
  have hcofinal (x : ℝ) : ∃ n, x ≤ upper n := by
    obtain ⟨n, hn⟩ := larsen_log_windows_cofinal hs hα hY (Real.log (max x 1))
    have he := Real.exp_monotone hn
    rw [Real.exp_log (zero_lt_one.trans_le (le_max_right x 1))] at he
    exact ⟨n, (le_max_left x 1).trans he⟩
  refine Filter.eventually_atTop.mpr ⟨lower 0, fun X hX ↦ ?_⟩
  obtain ⟨n, hX⟩ := mem_overlapping_windows lower upper hX hoverlap hcofinal
  have hn : B ≤ Y + (n : ℝ) := ((le_max_right A B).trans (le_max_right 1 _)).trans (hle n)
  exact hB _ hn X hX

/-- If the sieve supplies the local prime-product certificates in each
sufficiently large Larsen window, then their Carmichael count and passing-base
cutoff hold for every sufficiently large real target. The proof chooses the
window after the target is given, using adjacent overlap and cofinality. -/
theorem larsen_products_eventually {s α : ℝ} (hs : 2 ≤ s) (hα : 0 ≤ α) (hα₁ : α ≤ 1) (right : ℝ → ℝ)
    (count cutoff : ℝ → ℕ)
    (hlocal :
      ∀ᶠ y : ℝ in Filter.atTop,
        ∀ X ∈ Set.Icc (larsenWindowLower s α y) (larsenWindowUpper s α y),
          ∃ D k : ℕ,
            Nat.Coprime k D ∧
              ∃ F : Finset (Finset ℕ),
                count X ≤ F.card ∧
                  (∀ S ∈ F, ShortProductCert D k (cutoff X) S) ∧
                  ∀ S ∈ F, X < ((∏ p ∈ S, p : ℕ) : ℝ) ∧ ((∏ p ∈ S, p : ℕ) : ℝ) < right X) :
    ∀ᶠ X : ℝ in Filter.atTop,
      ∃ R : Finset ℕ,
        count X ≤ R.card ∧
          ∀ n ∈ R,
            X < (n : ℝ) ∧
              (n : ℝ) < right X ∧
              Nat.IsCarmichael n ∧
              ∀ a : ℕ, 0 < a → a ≤ cutoff X → StrongMillerRabinPass n (a : ZMod n) := by
  apply larsen_eventually_of_windows hs hα hα₁
  filter_upwards [hlocal] with y hy
  intro X hX
  obtain ⟨D, k, hcop, F, hcard, hcert, hwindow⟩ := hy X hX
  obtain ⟨R, hR, hvalues⟩ := short_interval_products hcop F hcert hwindow
  exact ⟨R, hR.symm ▸ hcard, hvalues⟩

/-- Local prime-product certificates imply the asymptotic Miller–Rabin
count with width `X / (log X)^(1/p)` and the cutoff
`K * log (log n) * log (log (log n))` on each generated product. The
local input uses the integer sieve cutoff and Gaussian window width.
The covering argument supplies the result for every sufficiently large target. -/
theorem larsen_mr_bounds_of_local {s α γ p K κ : ℝ} (hs : 2 ≤ s) (hsp : s < p) (hα : 0 < α)
    (hα₁ : α ≤ 1) (hγ : α * p⁻¹ < γ) (hK : 0 < K) (hKα : K * α < κ)
    (hlocal :
      ∀ᶠ y : ℝ in Filter.atTop,
        let T := Real.exp (α * (y / Real.log y))
        let A := Real.exp (γ * (y / Real.log y))
        ∀ X ∈ Set.Icc (larsenWindowLower s α y) (larsenWindowUpper s α y),
          ∃ D k : ℕ,
            k.Coprime D ∧
              ∃ F : Finset (Finset ℕ),
                ⌊Real.exp (Real.log 2 * T / 8)⌋₊ ≤ F.card ∧
                  (∀ S ∈ F, ShortProductCert D k ⌊κ * y⌋₊ S) ∧
                  ∀ S ∈ F,
                    X < ((∏ q ∈ S, q : ℕ) : ℝ) ∧ ((∏ q ∈ S, q : ℕ) : ℝ) < X * Real.exp (2 / A)) :
    ∀ᶠ X : ℝ in Filter.atTop,
      ∃ R : Finset ℕ,
        Real.exp (Real.log X / Real.log (Real.log X) ^ p) ≤ (R.card : ℝ) ∧
          ∀ n ∈ R,
            X < (n : ℝ) ∧
              (n : ℝ) < X + X / (Real.log X) ^ p⁻¹ ∧
              Nat.IsCarmichael n ∧
              ∀ a : ℕ,
                0 < a →
                  (a : ℝ) ≤ K * Real.log (Real.log n) * Real.log (Real.log (Real.log n)) →
                  StrongMillerRabinPass n (a : ZMod n) := by
  have hp := zero_lt_two.trans_le (hs.trans hsp.le)
  have hr : 0 < p⁻¹ := inv_pos.mpr hp
  apply larsen_eventually_of_windows hs hα.le hα₁
  filter_upwards [hlocal, larsen_window_count_eventually hs hα hsp,
    larsen_window_width_eventually hs hα hr hγ,
    larsen_window_cutoff_eventually hs hα hr hK hKα] with y hy hcount hwidth hcut
  intro X hX
  obtain ⟨D, k, hcop, F, hF, hcert, hinterval⟩ := hy X hX
  obtain ⟨R, hR, hproducts⟩ := short_interval_products hcop F hcert hinterval
  have hceil : ⌈Real.exp (Real.log X / Real.log (Real.log X) ^ p)⌉₊ ≤ R.card :=
    (Nat.le_floor (hcount X hX).2).trans (hF.trans_eq hR.symm)
  refine ⟨R, (Nat.le_ceil _).trans (Nat.cast_le.mpr hceil), fun n hn ↦ ?_⟩
  obtain ⟨hlo, hhi, hcarm, hpasses⟩ := hproducts n hn
  have hu := hhi.trans_le (hwidth X hX)
  exact
    ⟨hlo, hu, hcarm, fun a ha h ↦
      hpasses a ha (Nat.cast_le.mp (h.trans (hcut X hX n ⟨hlo.le, hu.le⟩)))⟩

/-- Interchanging the endpoints and their integer modes preserves simultaneous resonance. -/
private theorem larsen_form_resonant_swap {D R c b b' t : ℕ} {W ε : ℝ} :
    LarsenFormResonant D R c b b' W ε t → LarsenFormResonant D R c b' b W ε t := by
  rintro ⟨ω, j, k, hω, hj, hk, h₁, h₂⟩
  exact ⟨ω, k, j, hω, hk, hj, h₂, h₁⟩

/-- Given a lower bound for the sieve indices giving five prime values in a divisor block,
discard those resonant on any distinct pair. At least the stated polynomial fraction remains,
and every retained index still gives at least five prime values. -/
theorem larsen_filter_five_eventually (M m : ℕ) {s α γ δ ν e u ξ : ℝ} (hs : 2 ≤ s) (hγ : 0 ≤ γ)
    (hδ : 0 ≤ δ) (hν : γ + δ < ν) (he : ν < e) (hdecay : e + δ < α / 2) (hmesh : ν + e < u)
    (hξ : 0 < ξ) (hm : s + 1 ≤ (m : ℝ)) :
    ∀ᶠ y : ℝ in Filter.atTop,
      let U := larsenSieveLength s y
      let z := y / Real.log y
      let mode := Real.exp (((ν + γ + δ) / 2) * z)
      let error := Real.exp (-(e * z)) / 4
      ∀ (P S block I : Finset ℕ) (c : ℕ),
        let D := P.prod id
        let R := S.prod id
        (∀ p ∈ P, p.Prime ∧ (p : ℝ) ≤ y) →
          (∀ p ∈ S, p.Prime ∧ (p : ℝ) ≤ y) →
          c ≤ 2 * D →
          block.card = M →
          (∀ b ∈ block, b ∣ D) →
          (∀ b ∈ block, ∀ b' ∈ block, b < b' → 1 ≤ Real.log ((b' : ℝ) / b)) →
          I ⊆ Finset.Ico U (2 * U) →
          ξ * U / Real.log U ^ M ≤ I.card →
          (∀ t ∈ I,
            5 ≤
              (block.filter (fun b ↦ (AnalyticNumberTheory.AGP.larsenForm D R c b t).Prime)).card) →
          ∃ F ⊆ Finset.Ico U (2 * U),
            ξ * U / (2 * y ^ (m * M)) ≤ (F.card : ℝ) ∧
              ∀ t ∈ F,
                (5 ≤
                    (block.filter
                        (fun b ↦ (AnalyticNumberTheory.AGP.larsenForm D R c b t).Prime)).card) ∧
                  ∀ b ∈ block,
                    ∀ b' ∈ block, b ≠ b' → ¬LarsenFormResonant D R c b b' mode error t := by
  classical
  filter_upwards [larsen_exp_sieve_supply (ι := ℕ × ℕ) (M.choose 2) M m hs hγ hδ hν he hdecay hmesh
      hξ hm] with
    y H
  intro U z mode error P S block I c D R hP hS hc hM hdiv hgap hI hcount hfive
  let pairs := (block ×ˢ block).filter (fun p : ℕ × ℕ ↦ p.1 < p.2)
  have hcard : pairs.card = M.choose 2 :=
    Finset.card_product_filter_lt.trans (congrArg (·.choose 2) hM)
  have hD : 0 < D := Finset.prod_pos (fun p hp ↦ (hP p hp).1.pos)
  have hpair (p : ℕ × ℕ) (hp : p ∈ pairs) :
    0 < p.1 ∧ p.1 < p.2 ∧ p.2 ≤ D ∧ 1 ≤ Real.log ((p.2 : ℝ) / p.1) := by
    have ⟨hm, hlt⟩ := Finset.mem_filter.mp hp
    have ⟨h₁, h₂⟩ := Finset.mem_product.mp hm
    exact
      ⟨Nat.pos_of_dvd_of_pos (hdiv _ h₁) hD, hlt, Nat.le_of_dvd hD (hdiv _ h₂), hgap _ h₁ _ h₂ hlt⟩
  let clean (t : ℕ) := ∀ p ∈ pairs, ¬LarsenFormResonant D R c p.2 p.1 mode error t
  let : DecidablePred clean := Classical.decPred _
  let F := I.filter clean
  have hF : ξ * U / (2 * y ^ (m * M)) ≤ (F.card : ℝ) :=
    H I pairs P S c Prod.snd Prod.fst hcard hP hS hc hpair hI hcount
  refine ⟨F, (Finset.filter_subset _ _).trans hI, hF, fun t ht ↦ ?_⟩
  obtain ⟨htI, htclean⟩ := Finset.mem_filter.mp ht
  refine ⟨hfive t htI, fun b hb b' hb' hne hr ↦ ?_⟩
  rcases lt_or_gt_of_ne hne with h | h
  · exact
      htclean (b, b') (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb, hb'⟩, h⟩)
        (larsen_form_resonant_swap hr)
  · exact htclean (b', b) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb', hb⟩, h⟩) hr

/-- A coefficient bound formed from products of primes up to `y` has log-power
at most the sieve log for every fixed exponent below the sieve exponent. This gives
the uniform size comparison for the prime sieve across all trimmed prime sets. -/
theorem larsen_sieve_coefficient_scale {s r : ℝ} (hr : 0 ≤ r) (hrs : r < s) :
    ∀ᶠ y : ℝ in Filter.atTop,
      ∀ (P S : Finset ℕ),
        (∀ p ∈ P, p.Prime ∧ (p : ℝ) ≤ y) →
          (∀ p ∈ S, p.Prime ∧ (p : ℝ) ≤ y) →
            let D := ∏ p ∈ P, (p : ℝ)
            let R := ∏ p ∈ S, (p : ℝ)
            Real.log (4 * R * D ^ 2) ^ r ≤ Real.log (larsenSieveLength s y) := by
  have hpow := (tendsto_rpow_atTop (sub_pos.mpr hrs)).eventually_ge_atTop ((12 : ℝ) ^ r)
  filter_upwards [hpow, Filter.eventually_ge_atTop (1 : ℝ)] with y hyPow hy
  intro P S hP hS D R
  have hy₀ := zero_lt_one.trans_le hy
  have hD : 1 ≤ D := by
    dsimp only [D]
    rw [← Nat.cast_prod]
    exact Nat.one_le_cast.mpr (Finset.one_le_prod (fun p hp ↦ (hP p hp).1.one_le))
  have hR : 1 ≤ R := by
    dsimp only [R]
    rw [← Nat.cast_prod]
    exact Nat.one_le_cast.mpr (Finset.one_le_prod (fun p hp ↦ (hS p hp).1.one_le))
  have h4 : (0 : ℝ) < 4 := by norm_num only
  have hD₀ := zero_lt_one.trans_le hD
  have hR₀ := zero_lt_one.trans_le hR
  have hg : (1 : ℝ) ≤ 4 * R * D ^ 2 :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num only) hR)
      (one_le_pow₀ hD)
  have hlog4 : Real.log 4 ≤ 3 := (Real.log_le_sub_one_of_pos h4).trans_eq (by norm_num only)
  have hlog : Real.log (4 * R * D ^ 2) ≤ 12 * y := by
    rw [Real.log_mul (mul_ne_zero h4.ne' hR₀.ne') (pow_ne_zero _ hD₀.ne'),
      Real.log_mul h4.ne' hR₀.ne', Real.log_pow, Nat.cast_ofNat]
    have hD' :=
      (larsen_log_prime_product P hy₀.le hP).trans (mul_le_mul_of_nonneg_right hlog4 hy₀.le)
    have hR' :=
      (larsen_log_prime_product S hy₀.le hS).trans (mul_le_mul_of_nonneg_right hlog4 hy₀.le)
    change Real.log D ≤ 3 * y at hD'
    change Real.log R ≤ 3 * y at hR'
    linarith only [hD', hR', hlog4, hy]
  calc
    _ ≤ (12 * y) ^ r := Real.rpow_le_rpow (Real.log_nonneg hg) hlog hr
    _ = 12 ^ r * y ^ r := Real.mul_rpow (by norm_num only) hy₀.le
    _ ≤ y ^ (s - r) * y ^ r := mul_le_mul_of_nonneg_right hyPow (Real.rpow_nonneg hy₀.le _)
    _ = y ^ s := by rw [← Real.rpow_add hy₀, sub_add_cancel]
    _ ≤ _ := (larsen_sieve_log_bounds hy₀.le).1

end PseudoPrime.PrimeTest.MillerRabin.AGP
