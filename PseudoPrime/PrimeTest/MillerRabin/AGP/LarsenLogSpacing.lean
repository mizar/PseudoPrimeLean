/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Order.Interval.Finset.Nat
public import PseudoPrime.PrimeTest.MillerRabin.AGP.LarsenResonance
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.NumberTheory.Harmonic.Bounds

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

end PseudoPrime.PrimeTest.MillerRabin.AGP
