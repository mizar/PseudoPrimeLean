/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.AGP.ProgressionTheta
public import PseudoPrime.Analysis.LogarithmicPowerAbsorption
public import PseudoPrime.AnalyticNumberTheory.Arithmetic.CharacterLogIntegral
public import PseudoPrime.AnalyticNumberTheory.DirichletLFunction.FamilyScalarHalfScaleBudget
import PseudoPrime.AnalyticNumberTheory.AGP.LogDifferenceThetaSupply
import PseudoPrime.AnalyticNumberTheory.Arithmetic.CharacterProgressionSums
import PseudoPrime.AnalyticNumberTheory.Arithmetic.PrimitiveComparison

/-! # From a uniform progression error to a distribution-scale lower bound -/

public section

namespace PseudoPrime.AnalyticNumberTheory.AGP

/-- At cutoffs x at least R, a real zero below the conductor exclusion strip
contributes at most twice exp(-c) to the relative progression error. -/
theorem real_zero_term_le {R x β c : ℝ} (hR : 1 < R) (hx : R ≤ x) (hc : 0 ≤ c) (hb : 1 / 2 ≤ β)
    (hstrip : β ≤ 1 - c / Real.log R) : x ^ (β - 1) / β ≤ 2 * Real.exp (-c) := by
  have hlog := Real.log_pos hR
  have hgap : β - 1 ≤ 0 := sub_nonpos.mpr (hstrip.trans (sub_le_self _ (div_nonneg hc hlog.le)))
  have he : Real.log x * (β - 1) ≤ -c := by
    have h := mul_le_mul_of_nonpos_right (Real.log_le_log (zero_lt_one.trans hR) hx) hgap
    have hs := (le_sub_comm.mp hstrip)
    have hd := (div_le_iff₀ hlog).mp hs
    linarith only [h, hd]
  rw [Real.rpow_def_of_pos ((zero_lt_one.trans hR).trans_le hx)]
  apply (div_le_iff₀ (lt_of_lt_of_le (by norm_num only : (0 : ℝ) < 1 / 2) hb)).mpr
  nlinarith only [Real.exp_le_exp.mpr he, mul_le_mul_of_nonneg_left hb (Real.exp_pos (-c)).le]

/-- Outside the height-zero exceptional conductors, any primitive real zero
with real part at least one half satisfies the relative error bound at every x ≥ R. -/
theorem real_zero_term_le_of_avoid {R : ℕ} {q : Fin R} {χ : DirichletCharacter ℂ (q.val + 1)}
    (hp : χ.IsPrimitive) (hne : χ ≠ 1) {β x c : ℝ} (hR : 1 < (R : ℝ)) (hx : (R : ℝ) ≤ x)
    (hc : 0 ≤ c) (hb : 1 / 2 ≤ β) (hz : χ.completedLFunction (β : ℂ) = 0)
    (hav :
      q.val + 1 ∉
        DirichletLFunction.LogFreeDensity.exceptionalConductorsAtHeight R 0 (1 - c / Real.log R)) :
    x ^ (β - 1) / β ≤ 2 * Real.exp (-c) := by
  apply real_zero_term_le hR hx hc hb
  apply le_of_lt
  apply lt_of_not_ge
  intro h
  exact
    hav
      (DirichletLFunction.LogFreeDensity.mem_exceptional_at_height hp hne hz h
        (by simp only [Complex.ofReal_im, abs_zero, Nat.cast_zero, le_refl]))

/-- Bound the smooth-modulus strip error uniformly over a window. The largest prime factor P
is at most P₀, the modulus is at least Q, and the progression cutoff is at least X. -/
theorem smooth_strip_error_le {P P₀ q Q x X c η : ℝ} (hP : 1 < P) (hPP : P ≤ P₀) (hQ : 1 < Q)
    (hQq : Q ≤ q) (hqx : q ≤ x) (hX : 1 ≤ X) (hXx : X ≤ x) (hlog : 0 ≤ Real.log (Real.log q))
    (hc : 0 ≤ c) (hη : c * min (1 / Real.log P) (Real.log (Real.log q) / Real.log q) ≤ η) :
    x ^ (-η) ≤ Real.exp (-c * min (Real.log X / Real.log P₀) (Real.log (Real.log Q))) := by
  have hp := Real.log_pos hP
  have hq := Real.log_pos (hQ.trans_le hQq)
  have hx := Real.log_le_log (zero_lt_one.trans (hQ.trans_le hQq)) hqx
  have h₁ : Real.log X / Real.log P₀ ≤ Real.log x / Real.log P :=
    div_le_div₀ (hq.le.trans hx) (Real.log_le_log (zero_lt_one.trans_le hX) hXx) hp
      (Real.log_le_log (zero_lt_one.trans hP) hPP)
  have h₂ : Real.log (Real.log Q) ≤ Real.log x * (Real.log (Real.log q) / Real.log q) := by
    apply (Real.log_le_log (Real.log_pos hQ) (Real.log_le_log (zero_lt_one.trans hQ) hQq)).trans
    have h := mul_le_mul_of_nonneg_right hx (div_nonneg hlog hq.le)
    rwa [mul_div_assoc', mul_comm (Real.log q), mul_div_cancel_right₀ _ hq.ne'] at h
  have h := min_le_min h₁ h₂
  rw [div_eq_mul_one_div (Real.log x), ← mul_min_of_nonneg _ _ (hq.le.trans hx)] at h
  have hbound :=
    (mul_le_mul_of_nonneg_left h hc).trans
      ((mul_left_comm c (Real.log x) _).le.trans (mul_le_mul_of_nonneg_left hη (hq.le.trans hx)))
  rw [Real.rpow_def_of_pos ((zero_lt_one.trans (hQ.trans_le hQq)).trans_le hqx)]
  exact Real.exp_le_exp.mpr (by linarith only [hbound])

/-- Once both lower endpoints in the strip comparison diverge, its common
upper bound tends to zero for every fixed positive strip constant. -/
theorem smooth_strip_bound_tends_zero {ι : Type*} {l : Filter ι} {X P Q : ι → ℝ} {c : ℝ}
    (hc : 0 < c) (hP : Filter.Tendsto (fun i ↦ Real.log (X i) / Real.log (P i)) l Filter.atTop)
    (hQ : Filter.Tendsto Q l Filter.atTop) :
    Filter.Tendsto
      (fun i ↦ Real.exp (-c * min (Real.log (X i) / Real.log (P i)) (Real.log (Real.log (Q i))))) l
      (nhds 0) := by
  have hm :
    Filter.Tendsto (fun i ↦ min (Real.log (X i) / Real.log (P i)) (Real.log (Real.log (Q i)))) l
      Filter.atTop := by
    apply Filter.tendsto_atTop.mpr
    intro a
    filter_upwards [hP.eventually_ge_atTop a,
      (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp hQ)).eventually_ge_atTop a] with i
      hi hj
    exact le_min hi hj
  exact Real.tendsto_exp_atBot.comp (hm.const_mul_atTop_of_neg (neg_lt_zero.mpr hc))

/-- Below exponent one half, the square-root error with two logarithms
is eventually at most half of the progression main term. The comparison
uses the upper bound on the modulus and Euler's totient. -/
theorem eventually_half_main_absorbs {A α : ℝ} (hA : 0 ≤ A) (hα : α < 1 / 2) :
    ∀ᶠ y : ℝ in Filter.atTop,
      ∀ q : ℕ,
        0 < q →
          (q : ℝ) ≤ y ^ α → A * Real.sqrt y * (1 + Real.log y) ^ 2 ≤ y / (2 * (q.totient : ℝ)) := by
  have ha : 0 ≤ 2 * A := mul_nonneg (by norm_num only) hA
  have hs : 0 < 1 / 2 - α := sub_pos.mpr hα
  filter_upwards [Analysis.eventually_mul_one_add_log_pow_lt_rpow ha hs 2,
    Filter.eventually_ge_atTop (1 : ℝ)] with y h hy
  intro q hq hqy
  have hypos := zero_lt_one.trans_le hy
  have hφ : 0 < (q.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
  have hφy : (q.totient : ℝ) ≤ y ^ α := (Nat.cast_le.mpr (Nat.totient_le q)).trans hqy
  have hmul := mul_le_mul_of_nonneg_right h.le (Real.sqrt_nonneg y)
  rw [Real.sqrt_eq_rpow, ← Real.rpow_add hypos, show (1 / 2 - α) + 1 / 2 = 1 - α by ring,
    Real.rpow_sub hypos, Real.rpow_one] at hmul
  have hdiv := div_le_div_of_nonneg_left hypos.le hφ hφy
  have hsum := hmul.trans hdiv
  apply (le_div_iff₀ (mul_pos (by norm_num only) hφ)).mpr
  rw [Real.sqrt_eq_rpow]
  nlinarith only [(le_div_iff₀ hφ).mp hsum]

/-- An eventual uniform square-root bound for the Mangoldt progression
error gives half of the expected theta main term at any distribution
exponent strictly below one half. The passage to primes costs at most
`18 * sqrt y`, which is absorbed with the analytic error. -/
theorem eventually_theta_of_psi_error {A α : ℝ} (hA : 0 ≤ A) (hα : α < 1 / 2)
    (hψ :
      ∀ᶠ y : ℝ in Filter.atTop,
        ∀ q a : ℕ,
          0 < q →
            (q : ℝ) ≤ y ^ α →
            a.Coprime q →
            |psiInProgression y q a - y / (q.totient : ℝ)| ≤
              A * Real.sqrt y * (1 + Real.log y) ^ 2) :
    ∀ᶠ y : ℝ in Filter.atTop,
      ∀ q a : ℕ,
        0 < q →
          (q : ℝ) ≤ y ^ α →
          a.Coprime q → y / (2 * (q.totient : ℝ)) ≤ thetaInProgressionReal y q a := by
  have hA' : 0 ≤ A + 18 := add_nonneg hA (by norm_num only)
  filter_upwards [hψ, eventually_half_main_absorbs hA' hα, Filter.eventually_ge_atTop (1 : ℝ)] with
    y hψ hmain hy
  intro q a hq hqy ha
  have hprime := (psi_sub_thetaInProgression_bounds y q a hy).2
  have herr := (abs_le.mp (hψ q a hq hqy ha)).1
  have hpow : (1 : ℝ) ≤ (1 + Real.log y) ^ 2 :=
    one_le_pow₀ (le_add_of_nonneg_right (Real.log_nonneg hy))
  have hcost :=
    mul_le_mul_of_nonneg_left hpow
      (mul_nonneg (by norm_num only : (0 : ℝ) ≤ 18) (Real.sqrt_nonneg y))
  rw [mul_one] at hcost
  have hden : y / (2 * (q.totient : ℝ)) + y / (2 * (q.totient : ℝ)) = y / (q.totient : ℝ) := by
    rw [← add_div, show y + y = 2 * y by ring, mul_div_mul_left _ _ (by norm_num only)]
  nlinarith only [hprime, herr, hcost, hmain q hq hqy, hden]

/-- The usual uniform error with `log(q*y)^2` implies the distribution-scale
theta lower bound at every exponent below one half. On this range
the modulus is at most `y`, which bounds the logarithmic factor. -/
theorem eventually_theta_of_uniform_psi {A α : ℝ} (hA : 0 ≤ A) (hα : α < 1 / 2)
    (hψ :
      ∀ᶠ y : ℝ in Filter.atTop,
        ∀ q a : ℕ,
          0 < q →
            (q : ℝ) ≤ y ^ α →
            a.Coprime q →
            |psiInProgression y q a - y / (q.totient : ℝ)| ≤
              A * Real.sqrt y * Real.log ((q : ℝ) * y) ^ 2) :
    ∀ᶠ y : ℝ in Filter.atTop,
      ∀ q a : ℕ,
        0 < q →
          (q : ℝ) ≤ y ^ α →
          a.Coprime q → y / (2 * (q.totient : ℝ)) ≤ thetaInProgressionReal y q a := by
  apply eventually_theta_of_psi_error (A := 4 * A) (mul_nonneg (by norm_num only) hA) hα
  filter_upwards [hψ, Filter.eventually_ge_atTop (1 : ℝ)] with y hψ hy
  intro q a hq hqy ha
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (Nat.succ_le_of_lt hq : 1 ≤ q)
  have hqY : (q : ℝ) ≤ y :=
    hqy.trans
      ((Real.rpow_le_rpow_of_exponent_le hy (by linarith only [hα])).trans_eq (Real.rpow_one _))
  have hypos : 0 < y := zero_lt_one.trans_le hy
  have hlog :=
    Real.log_le_log (mul_pos (zero_lt_one.trans_le hq1) hypos)
      (mul_le_mul_of_nonneg_right hqY hypos.le)
  rw [Real.log_mul hypos.ne' hypos.ne'] at hlog
  have hnonneg : 0 ≤ Real.log ((q : ℝ) * y) :=
    Real.log_nonneg (one_le_mul_of_one_le_of_one_le hq1 hy)
  have hsq :=
    pow_le_pow_left₀ hnonneg
      (show Real.log ((q : ℝ) * y) ≤ 2 * (1 + Real.log y) by linarith only [hlog]) 2
  have hh := mul_le_mul_of_nonneg_left hsq (mul_nonneg hA (Real.sqrt_nonneg y))
  exact (hψ q a hq hqy ha).trans (by nlinarith only [hh])

/-- On natural cutoffs, the uniform Mangoldt error supplies a prime count
with half the expected main term divided by the logarithm. -/
theorem eventually_count_of_uniform_psi {A α : ℝ} (hA : 0 ≤ A) (hα : α < 1 / 2)
    (hψ :
      ∀ᶠ y : ℝ in Filter.atTop,
        ∀ q a : ℕ,
          0 < q →
            (q : ℝ) ≤ y ^ α →
            a.Coprime q →
            |psiInProgression y q a - y / (q.totient : ℝ)| ≤
              A * Real.sqrt y * Real.log ((q : ℝ) * y) ^ 2) :
    ∀ᶠ y : ℕ in Filter.atTop,
      ∀ q a : ℕ,
        0 < q →
          (q : ℝ) ≤ (y : ℝ) ^ α →
          a.Coprime q →
          ((y : ℝ) / (2 * (q.totient : ℝ))) / Real.log y ≤ primeCountInProgression y q a := by
  have h := tendsto_natCast_atTop_atTop.eventually (eventually_theta_of_uniform_psi hA hα hψ)
  filter_upwards [h, Filter.eventually_ge_atTop (2 : ℕ)] with y hy h₂
  intro q a hq hqy ha
  have ht := hy q a hq hqy ha
  rw [thetaInProgressionReal_natCast] at ht
  have hl : 0 < Real.log (y : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < y by omega))
  exact (div_le_iff₀ hl).mpr (ht.trans (thetaInProgression_le_primeCount_mul_log y q a))

/-- At the divisor-dependent first-stage scale, a modulus below `X^α`
also lies below the distribution cutoff at `d*X^(1-α)`. -/
theorem divisor_scale_modulus_le {α X : ℝ} (hα : α < 1) (hX : 1 ≤ X) {d : ℕ} (hd : 0 < d)
    (hdX : (d : ℝ) ≤ X ^ α) : (d : ℝ) ≤ ((d : ℝ) * X ^ (1 - α)) ^ α := by
  have hβ : 0 < 1 - α := sub_pos.mpr hα
  have hd₁ : (1 : ℝ) ≤ d := by exact_mod_cast Nat.succ_le_of_lt hd
  have hd₀ : (0 : ℝ) ≤ d := zero_le_one.trans hd₁
  have hX₀ : 0 ≤ X := zero_le_one.trans hX
  rw [Real.mul_rpow hd₀ (Real.rpow_nonneg hX₀ _)]
  calc
    (d : ℝ) = (d : ℝ) ^ α * (d : ℝ) ^ (1 - α) := by
      rw [← Real.rpow_add (zero_lt_one.trans_le hd₁), show α + (1 - α) = 1 by ring, Real.rpow_one]
    _ ≤ (d : ℝ) ^ α * (X ^ α) ^ (1 - α) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hd₀ hdX hβ.le) (Real.rpow_nonneg hd₀ _)
    _ = (d : ℝ) ^ α * (X ^ (1 - α)) ^ α := by
      rw [← Real.rpow_mul hX₀, ← Real.rpow_mul hX₀, mul_comm α (1 - α)]

/-- If theta has the stated lower bound above `Y` and `X^(1-α) ≥ Y`, apply it at each
scaled divisor. -/
theorem theta_at_divisor_scale {α : ℝ} (hα₁ : α < 1) {X Y : ℝ} (hX : 1 ≤ X) (hXY : Y ≤ X ^ (1 - α))
    (hY :
      ∀ y : ℝ,
        Y ≤ y →
          ∀ d a : ℕ,
            0 < d →
              (d : ℝ) ≤ y ^ α →
              a.Coprime d → y / (2 * (d.totient : ℝ)) ≤ thetaInProgressionReal y d a) :
    ∀ d a : ℕ,
      0 < d →
        (d : ℝ) ≤ X ^ α →
          a.Coprime d →
            let z := (d : ℝ) * X ^ (1 - α)
            z / (2 * (d.totient : ℝ)) ≤ thetaInProgressionReal z d a := by
  intro d a hd hdX ha
  have hd₁ : (1 : ℝ) ≤ d := by exact_mod_cast Nat.succ_le_of_lt hd
  have hX₀ : 0 ≤ X := zero_le_one.trans hX
  have hcut : Y ≤ (d : ℝ) * X ^ (1 - α) := by
    exact hXY.trans (le_mul_of_one_le_left (Real.rpow_nonneg hX₀ _) hd₁)
  exact hY _ hcut d a hd (divisor_scale_modulus_le hα₁ hX hd hdX) ha

/-- A uniform theta lower bound at exponent `α` applies at the first-stage
cutoff `d * X ^ (1 - α)` for all positive `d ≤ X ^ α` and reduced classes.
The cutoff grows uniformly in `d`, and the rescaled modulus still lies in
the admissible range at that cutoff. -/
theorem eventually_theta_at_divisor_scale {α : ℝ} (hα₁ : α < 1)
    (hθ :
      ∀ᶠ y : ℝ in Filter.atTop,
        ∀ d a : ℕ,
          0 < d →
            (d : ℝ) ≤ y ^ α →
            a.Coprime d → y / (2 * (d.totient : ℝ)) ≤ thetaInProgressionReal y d a) :
    ∀ᶠ X : ℝ in Filter.atTop,
      ∀ d a : ℕ,
        0 < d →
          (d : ℝ) ≤ X ^ α →
            a.Coprime d →
              let z := (d : ℝ) * X ^ (1 - α)
              z / (2 * (d.totient : ℝ)) ≤ thetaInProgressionReal z d a := by
  obtain ⟨Y, hY⟩ := Filter.eventually_atTop.mp hθ
  have hpow := (tendsto_rpow_atTop (sub_pos.mpr hα₁)).eventually_ge_atTop Y
  filter_upwards [hpow, Filter.eventually_ge_atTop (1 : ℝ)] with X hXY hX
  exact theta_at_divisor_scale hα₁ hX hXY hY

/-- Sum the pointwise theta lower bounds at the scaled divisors, using totient d ≤ d. -/
theorem theta_sum_at_divisor_scale {α : ℝ} (hα : α < 1) {X Y : ℝ} (hX : 1 ≤ X)
    (hXY : Y ≤ X ^ (1 - α))
    (hY :
      ∀ y : ℝ,
        Y ≤ y →
          ∀ d a : ℕ,
            0 < d →
              (d : ℝ) ≤ y ^ α →
              a.Coprime d → y / (2 * (d.totient : ℝ)) ≤ thetaInProgressionReal y d a) :
    ∀ (D : Finset ℕ) (a : ℕ → ℕ),
      (∀ d ∈ D, 0 < d ∧ (d : ℝ) ≤ X ^ α ∧ (a d).Coprime d) →
        (D.card : ℝ) * (X ^ (1 - α) / 2) ≤
          ∑ d ∈ D, thetaInProgressionReal ((d : ℝ) * X ^ (1 - α)) d (a d) := by
  have hX₀ := zero_le_one.trans hX
  have hscale := theta_at_divisor_scale hα hX hXY hY
  intro D a hD
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro d hd
  obtain ⟨hd₀, hdX, ha⟩ := hD d hd
  refine le_trans ?_ (hscale d (a d) hd₀ hdX ha)
  have hφ₀ : (0 : ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr hd₀
  have hφ : (d.totient : ℝ) ≤ d := by exact_mod_cast Nat.totient_le d
  apply (le_div_iff₀ (mul_pos (by norm_num only) hφ₀)).mpr
  calc
    X ^ (1 - α) / 2 * (2 * (d.totient : ℝ)) = (d.totient : ℝ) * X ^ (1 - α) := by ring
    _ ≤ (d : ℝ) * X ^ (1 - α) := mul_le_mul_of_nonneg_right hφ (Real.rpow_nonneg hX₀ _)

/-- Sum the first-stage theta bound over a finite set of admissible moduli.
Each modulus supplies at least half of `X ^ (1 - α)` since its totient is
at most the modulus. The reduced class may be chosen separately for each
modulus. -/
theorem eventually_theta_sum_at_divisor_scale {α : ℝ} (hα : α < 1)
    (hθ :
      ∀ᶠ y : ℝ in Filter.atTop,
        ∀ d a : ℕ,
          0 < d →
            (d : ℝ) ≤ y ^ α →
            a.Coprime d → y / (2 * (d.totient : ℝ)) ≤ thetaInProgressionReal y d a) :
    ∀ᶠ X : ℝ in Filter.atTop,
      ∀ (D : Finset ℕ) (a : ℕ → ℕ),
        (∀ d ∈ D, 0 < d ∧ (d : ℝ) ≤ X ^ α ∧ (a d).Coprime d) →
          (D.card : ℝ) * (X ^ (1 - α) / 2) ≤
            ∑ d ∈ D, thetaInProgressionReal ((d : ℝ) * X ^ (1 - α)) d (a d) := by
  obtain ⟨Y, hY⟩ := Filter.eventually_atTop.mp hθ
  have hpow := (tendsto_rpow_atTop (sub_pos.mpr hα)).eventually_ge_atTop Y
  filter_upwards [hpow, Filter.eventually_ge_atTop (1 : ℝ)] with X hXY hX
  exact theta_sum_at_divisor_scale hα hX hXY hY

/-- For a fixed divisor set, a pointwise theta lower bound at each scaled
cutoff supplies a count of prime–divisor pairs. This form allows the
divisor set to exclude moduli where the analytic estimate is unavailable. -/
theorem count_sum_of_divisor_theta {α X : ℝ} (hα : α < 1) (hX : 1 < X) (D : Finset ℕ) (a : ℕ → ℕ)
    (hD : ∀ d ∈ D, 0 < d ∧ (d : ℝ) ≤ X ^ α)
    (hθ : ∀ d ∈ D, (X ^ (1 - α) / 2) ≤ thetaInProgressionReal ((d : ℝ) * X ^ (1 - α)) d (a d)) :
    ((D.card : ℝ) * (X ^ (1 - α) / 2)) / Real.log X ≤
      ∑ d ∈ D, (primeCountInProgression ⌊(d : ℝ) * X ^ (1 - α)⌋₊ d (a d) : ℝ) := by
  have hsum :
    (D.card : ℝ) * (X ^ (1 - α) / 2) ≤
      ∑ d ∈ D, thetaInProgressionReal ((d : ℝ) * X ^ (1 - α)) d (a d) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum hθ
  apply (div_le_iff₀ (Real.log_pos hX)).mpr
  rw [Finset.sum_mul]
  refine hsum.trans (Finset.sum_le_sum ?_)
  intro d hd
  let z := (d : ℝ) * X ^ (1 - α)
  have hX₀ := zero_lt_one.trans hX
  have hz₀ : 0 ≤ z := mul_nonneg (Nat.cast_nonneg d) (Real.rpow_nonneg hX₀.le _)
  have hzX : z ≤ X :=
    calc
      z ≤ X ^ α * X ^ (1 - α) := mul_le_mul_of_nonneg_right (hD d hd).2 (Real.rpow_nonneg hX₀.le _)
      _ = X := by rw [← Real.rpow_add hX₀, show α + (1 - α) = 1 by ring, Real.rpow_one]
  have heq : thetaInProgressionReal z d (a d) = thetaInProgression ⌊z⌋₊ d (a d) := by
    rw [← thetaInProgressionReal_natCast]
    simp only [thetaInProgressionReal, Nat.floor_natCast]
  rw [heq]
  refine (thetaInProgression_le_primeCount_mul_log _ _ _).trans ?_
  have hd₁ : (1 : ℝ) ≤ d := by exact_mod_cast Nat.succ_le_of_lt (hD d hd).1
  have hz₁ : 1 ≤ z :=
    one_le_mul_of_one_le_of_one_le hd₁ (Real.one_le_rpow hX.le (sub_nonneg.mpr hα.le))
  have hfloor : (1 : ℕ) ≤ ⌊z⌋₊ := (Nat.le_floor_iff hz₀).mpr (by exact_mod_cast hz₁)
  have hpos : (0 : ℝ) < ⌊z⌋₊ := by exact_mod_cast (Nat.zero_lt_one.trans_le hfloor)
  exact
    mul_le_mul_of_nonneg_left (Real.log_le_log hpos ((Nat.floor_le hz₀).trans hzX))
      (Nat.cast_nonneg _)

/-- At X > 1, divide the weighted sum bound by log X to count prime–divisor pairs. -/
theorem count_sum_at_divisor_scale {α : ℝ} (hα : α < 1) {X Y : ℝ} (hX : 1 < X)
    (hXY : Y ≤ X ^ (1 - α))
    (hY :
      ∀ y : ℝ,
        Y ≤ y →
          ∀ d a : ℕ,
            0 < d →
              (d : ℝ) ≤ y ^ α →
              a.Coprime d → y / (2 * (d.totient : ℝ)) ≤ thetaInProgressionReal y d a) :
    ∀ (D : Finset ℕ) (a : ℕ → ℕ),
      (∀ d ∈ D, 0 < d ∧ (d : ℝ) ≤ X ^ α ∧ (a d).Coprime d) →
        ((D.card : ℝ) * (X ^ (1 - α) / 2)) / Real.log X ≤
          ∑ d ∈ D, (primeCountInProgression ⌊(d : ℝ) * X ^ (1 - α)⌋₊ d (a d) : ℝ) := by
  intro D a hD
  apply count_sum_of_divisor_theta hα hX D a (fun d hd ↦ ⟨(hD d hd).1, (hD d hd).2.1⟩)
  intro d hd
  obtain ⟨hd₀, hdX, ha⟩ := hD d hd
  refine le_trans ?_ (theta_at_divisor_scale hα hX.le hXY hY d (a d) hd₀ hdX ha)
  have hφ₀ : (0 : ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr hd₀
  have hφ : (d.totient : ℝ) ≤ d := by exact_mod_cast Nat.totient_le d
  apply (le_div_iff₀ (mul_pos (by norm_num only) hφ₀)).mpr
  calc
    X ^ (1 - α) / 2 * (2 * (d.totient : ℝ)) = (d.totient : ℝ) * X ^ (1 - α) := by ring
    _ ≤ (d : ℝ) * X ^ (1 - α) :=
      mul_le_mul_of_nonneg_right hφ (Real.rpow_nonneg (zero_lt_one.trans hX).le _)

/-- Convert the first-stage theta sum to a count of prime–modulus pairs.
For `X > 1`, each prime in the sum is at most `X`, so the uniform cost
of removing its logarithmic weight is at most `log X`. -/
theorem eventually_count_sum_at_divisor_scale {α : ℝ} (hα : α < 1)
    (hθ :
      ∀ᶠ y : ℝ in Filter.atTop,
        ∀ d a : ℕ,
          0 < d →
            (d : ℝ) ≤ y ^ α →
            a.Coprime d → y / (2 * (d.totient : ℝ)) ≤ thetaInProgressionReal y d a) :
    ∀ᶠ X : ℝ in Filter.atTop,
      ∀ (D : Finset ℕ) (a : ℕ → ℕ),
        (∀ d ∈ D, 0 < d ∧ (d : ℝ) ≤ X ^ α ∧ (a d).Coprime d) →
          ((D.card : ℝ) * (X ^ (1 - α) / 2)) / Real.log X ≤
            ∑ d ∈ D, (primeCountInProgression ⌊(d : ℝ) * X ^ (1 - α)⌋₊ d (a d) : ℝ) := by
  obtain ⟨Y, hY⟩ := Filter.eventually_atTop.mp hθ
  have hpow := (tendsto_rpow_atTop (sub_pos.mpr hα)).eventually_ge_atTop Y
  filter_upwards [hpow, Filter.eventually_gt_atTop (1 : ℝ)] with X hXY hX
  exact count_sum_at_divisor_scale hα hX hXY hY

/-- A strict total progression count above K times T gives a common positive quotient
with more than T distinct primes. Averaging the actual mass allows arbitrary divisor sets. -/
theorem seed_primes_of_strict_mass {α X : ℝ} (hX : 1 < X) (D : Finset ℕ) (K T : ℕ)
    (hD : ∀ d ∈ D, 0 < d ∧ (d : ℝ) ≤ X ^ α) (hK : X ^ (1 - α) ≤ (K : ℝ))
    (hmass : K * T < ∑ d ∈ D, primeCountInProgression ⌊(d : ℝ) * X ^ (1 - α)⌋₊ d 1) :
    ∃ k : ℕ,
      0 < k ∧
        k ≤ K ∧
        ∃ P : Finset ℕ, T < P.card ∧ ∀ p ∈ P, Nat.Prime p ∧ p ≤ ⌊X⌋₊ ∧ ∃ d ∈ D, p = d * k + 1 := by
  let x (d : ℕ) := ⌊(d : ℝ) * X ^ (1 - α)⌋₊
  have hX₀ : 0 < X := zero_lt_one.trans hX
  have hcut (d : ℕ) (_hd : d ∈ D) : x d ≤ d * K + 1 := by
    have h : (d : ℝ) * X ^ (1 - α) ≤ ((d * K : ℕ) : ℝ) := by
      rw [Nat.cast_mul]
      exact mul_le_mul_of_nonneg_left hK (Nat.cast_nonneg d)
    exact ((Nat.floor_mono h).trans_eq (Nat.floor_natCast _)).trans (Nat.le_succ _)
  have hcommon (d : ℕ) (hd : d ∈ D) : x d ≤ ⌊X⌋₊ := by
    apply Nat.floor_mono
    calc
      (d : ℝ) * X ^ (1 - α) ≤ X ^ α * X ^ (1 - α) :=
        mul_le_mul_of_nonneg_right (hD d hd).2 (Real.rpow_nonneg hX₀.le _)
      _ = X := by rw [← Real.rpow_add hX₀, show α + (1 - α) = 1 by ring, Real.rpow_one]
  have hcard : (positiveCoprimeParameters 1 K).card ≤ K := by
    exact (Finset.card_filter_le _ _).trans_eq (by rw [Nat.card_Icc, Nat.add_sub_cancel])
  have hcounts (d : ℕ) :
    primeCountInProgressionWithCoprimeQuotient (x d) d 1 1 1 =
      primeCountInProgression (x d) d 1 := by
    unfold primeCountInProgressionWithCoprimeQuotient primeCountInProgression
    congr 1
    ext p
    simp only [Finset.mem_filter, Nat.mod_one, eq_self, and_true]
    exact ⟨fun h => ⟨h.1, h.2.1, h.2.2.1⟩, fun h => ⟨h.1, h.2.1, h.2.2, Nat.coprime_one_right _⟩⟩
  let M := ∑ d ∈ D, primeCountInProgression (x d) d 1
  have hne : D.Nonempty := by
    by_contra! he
    simp only [he, Finset.sum_empty, Nat.not_lt_zero] at hmass
  have hc := div_mul_cancel₀ (M : ℝ) (Nat.cast_ne_zero.mpr hne.card_pos.ne')
  obtain ⟨k, hk, P, hP, hprimes⟩ :=
    exists_prime_set_of_variable_coprime D x ⌊X⌋₊ K 1 1 1 T ((M : ℝ) / D.card)
      (fun d hd => (hD d hd).1) hcut hcommon
      (hc.symm ▸ Nat.cast_lt.mpr ((Nat.mul_le_mul_right T hcard).trans_lt hmass))
      (by
        rw [hc]; simp only [M, hcounts, le_refl])
  obtain ⟨hk₁, hkK, _⟩ := mem_positiveCoprimeParameters.mp hk
  exact
    ⟨k, hk₁, hkK, P, hP, fun p hp => ⟨(hprimes p hp).1, (hprimes p hp).2.1, (hprimes p hp).2.2.2⟩⟩

/-- Average a lower bound for the number of prime–divisor pairs over the
positive quotient parameters. This applies to a prescribed set of divisors. -/
theorem seed_primes_of_pair_count {α X : ℝ} (hX : 1 < X) (D : Finset ℕ) (K T : ℕ)
    (hD : ∀ d ∈ D, 0 < d ∧ (d : ℝ) ≤ X ^ α) (hK : X ^ (1 - α) ≤ (K : ℝ))
    (hmargin : (↑(K * T) : ℝ) < ((D.card : ℝ) * (X ^ (1 - α) / 2)) / Real.log X)
    (htotal :
      ((D.card : ℝ) * (X ^ (1 - α) / 2)) / Real.log X ≤
        ∑ d ∈ D, (primeCountInProgression ⌊(d : ℝ) * X ^ (1 - α)⌋₊ d 1 : ℝ)) :
    ∃ k : ℕ,
      0 < k ∧
        k ≤ K ∧
        ∃ P : Finset ℕ, T < P.card ∧ ∀ p ∈ P, Nat.Prime p ∧ p ≤ ⌊X⌋₊ ∧ ∃ d ∈ D, p = d * k + 1 := by
  apply seed_primes_of_strict_mass hX D K T hD hK
  exact_mod_cast
    (show (K * T : ℕ) < (↑(∑ d ∈ D, primeCountInProgression ⌊(d : ℝ) * X ^ (1 - α)⌋₊ d 1) : ℝ) by
      simpa only [Nat.cast_sum] using hmargin.trans_le htotal)

/-- Average the pointwise count over the positive quotient parameters to obtain one prime set. -/
theorem seed_primes_at_divisor_scale {α : ℝ} (hα : α < 1) {X Y : ℝ} (hX : 1 < X)
    (hXY : Y ≤ X ^ (1 - α))
    (hY :
      ∀ y : ℝ,
        Y ≤ y →
          ∀ d a : ℕ,
            0 < d →
              (d : ℝ) ≤ y ^ α →
              a.Coprime d → y / (2 * (d.totient : ℝ)) ≤ thetaInProgressionReal y d a) :
    ∀ (D : Finset ℕ) (K T : ℕ),
      (∀ d ∈ D, 0 < d ∧ (d : ℝ) ≤ X ^ α) →
        X ^ (1 - α) ≤ (K : ℝ) →
        (↑(K * T) : ℝ) < ((D.card : ℝ) * (X ^ (1 - α) / 2)) / Real.log X →
        ∃ k : ℕ,
          0 < k ∧
            k ≤ K ∧
            ∃ P : Finset ℕ,
              T < P.card ∧ ∀ p ∈ P, Nat.Prime p ∧ p ≤ ⌊X⌋₊ ∧ ∃ d ∈ D, p = d * k + 1 := by
  have hcount := count_sum_at_divisor_scale hα hX hXY hY
  intro D K T hD hK hmargin
  have htotal :=
    hcount D (fun _ => 1) (fun d hd => ⟨(hD d hd).1, (hD d hd).2, Nat.coprime_one_left d⟩)
  exact seed_primes_of_pair_count hX D K T hD hK hmargin htotal

/-- At the first-stage divisor scale, a prime–modulus count exceeding
`K * T` yields more than `T` distinct primes with a common positive
quotient `k ≤ K`. The cutoff for each modulus is at most `X`, so all
selected primes lie below the same cutoff. -/
theorem eventually_seed_primes_at_divisor_scale {α : ℝ} (hα : α < 1)
    (hθ :
      ∀ᶠ y : ℝ in Filter.atTop,
        ∀ d a : ℕ,
          0 < d →
            (d : ℝ) ≤ y ^ α →
            a.Coprime d → y / (2 * (d.totient : ℝ)) ≤ thetaInProgressionReal y d a) :
    ∀ᶠ X : ℝ in Filter.atTop,
      ∀ (D : Finset ℕ) (K T : ℕ),
        (∀ d ∈ D, 0 < d ∧ (d : ℝ) ≤ X ^ α) →
          X ^ (1 - α) ≤ (K : ℝ) →
          (↑(K * T) : ℝ) < ((D.card : ℝ) * (X ^ (1 - α) / 2)) / Real.log X →
          ∃ k : ℕ,
            0 < k ∧
              k ≤ K ∧
              ∃ P : Finset ℕ,
                T < P.card ∧ ∀ p ∈ P, Nat.Prime p ∧ p ≤ ⌊X⌋₊ ∧ ∃ d ∈ D, p = d * k + 1 := by
  obtain ⟨Y, hY⟩ := Filter.eventually_atTop.mp hθ
  have hpow := (tendsto_rpow_atTop (sub_pos.mpr hα)).eventually_ge_atTop Y
  filter_upwards [hpow, Filter.eventually_gt_atTop (1 : ℝ)] with X hXY hX
  exact seed_primes_at_divisor_scale hα hX hXY hY

/-- The rounded quotient cutoff costs at most a factor of two in the
averaging step. A pointwise theta lower bound on the selected divisors
and more than `4*T*log X` divisors give more than `T` seed primes. -/
theorem seed_primes_of_divisor_theta {α X : ℝ} (hα : α < 1) (hX : 1 < X) (D : Finset ℕ) (T : ℕ)
    (hD : ∀ d ∈ D, 0 < d ∧ (d : ℝ) ≤ X ^ α)
    (hθ : ∀ d ∈ D, X ^ (1 - α) / 2 ≤ thetaInProgressionReal ((d : ℝ) * X ^ (1 - α)) d 1)
    (hcard : 4 * (T : ℝ) * Real.log X < D.card) :
    ∃ k : ℕ,
      0 < k ∧
        k ≤ ⌈X ^ (1 - α)⌉₊ ∧
        ∃ P : Finset ℕ, T < P.card ∧ ∀ p ∈ P, Nat.Prime p ∧ p ≤ ⌊X⌋₊ ∧ ∃ d ∈ D, p = d * k + 1 := by
  have htotal := count_sum_of_divisor_theta hα hX D (fun _ ↦ 1) hD hθ
  let u := X ^ (1 - α)
  have hu : 1 ≤ u := Real.one_le_rpow hX.le (sub_nonneg.mpr hα.le)
  have hK : (⌈u⌉₊ : ℝ) ≤ 2 * u :=
    (Nat.ceil_lt_add_one (zero_le_one.trans hu)).le.trans (by linarith only [hu])
  refine seed_primes_of_pair_count hX D ⌈u⌉₊ T hD (Nat.le_ceil u) ?_ htotal
  apply (lt_div_iff₀ (Real.log_pos hX)).mpr
  rw [Nat.cast_mul]
  have hlog := (Real.log_pos hX).le
  calc
    (⌈u⌉₊ : ℝ) * (T : ℝ) * Real.log X ≤ (2 * u) * (T : ℝ) * Real.log X :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK (Nat.cast_nonneg T)) hlog
    _ = (4 * (T : ℝ) * Real.log X) * (u / 2) := by ring
    _ < (D.card : ℝ) * (u / 2) := mul_lt_mul_of_pos_right hcard (half_pos (zero_lt_one.trans_le hu))

/-- Use the ceiling of X^(1-α) as the quotient cutoff and bound it by twice X^(1-α). -/
theorem seed_primes_of_card {α : ℝ} (hα : α < 1) {X Y : ℝ} (hX : 1 < X) (hXY : Y ≤ X ^ (1 - α))
    (hY :
      ∀ y : ℝ,
        Y ≤ y →
          ∀ d a : ℕ,
            0 < d →
              (d : ℝ) ≤ y ^ α →
              a.Coprime d → y / (2 * (d.totient : ℝ)) ≤ thetaInProgressionReal y d a) :
    ∀ (D : Finset ℕ) (T : ℕ),
      (∀ d ∈ D, 0 < d ∧ (d : ℝ) ≤ X ^ α) →
        4 * (T : ℝ) * Real.log X < D.card →
        ∃ k : ℕ,
          0 < k ∧
            k ≤ ⌈X ^ (1 - α)⌉₊ ∧
            ∃ P : Finset ℕ,
              T < P.card ∧ ∀ p ∈ P, Nat.Prime p ∧ p ≤ ⌊X⌋₊ ∧ ∃ d ∈ D, p = d * k + 1 := by
  have hseed := seed_primes_at_divisor_scale hα hX hXY hY
  intro D T hD hcard
  let u := X ^ (1 - α)
  have hu : 1 ≤ u := Real.one_le_rpow hX.le (sub_nonneg.mpr hα.le)
  have hK : (⌈u⌉₊ : ℝ) ≤ 2 * u :=
    (Nat.ceil_lt_add_one (zero_le_one.trans hu)).le.trans (by linarith only [hu])
  refine hseed D ⌈u⌉₊ T hD (Nat.le_ceil u) ?_
  apply (lt_div_iff₀ (Real.log_pos hX)).mpr
  rw [Nat.cast_mul]
  have hlog := (Real.log_pos hX).le
  calc
    (⌈u⌉₊ : ℝ) * (T : ℝ) * Real.log X ≤ (2 * u) * (T : ℝ) * Real.log X :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK (Nat.cast_nonneg T)) hlog
    _ = (4 * (T : ℝ) * Real.log X) * (u / 2) := by ring
    _ < (D.card : ℝ) * (u / 2) := mul_lt_mul_of_pos_right hcard (half_pos (zero_lt_one.trans_le hu))

/-- The ceiling of the first-stage quotient scale costs at most a factor of
two. Thus a divisor set of cardinality greater than `4 * T * log X` suffices
to select more than `T` distinct primes at a single positive quotient. -/
theorem eventually_seed_primes_of_card {α : ℝ} (hα : α < 1)
    (hθ :
      ∀ᶠ y : ℝ in Filter.atTop,
        ∀ d a : ℕ,
          0 < d →
            (d : ℝ) ≤ y ^ α →
            a.Coprime d → y / (2 * (d.totient : ℝ)) ≤ thetaInProgressionReal y d a) :
    ∀ᶠ X : ℝ in Filter.atTop,
      ∀ (D : Finset ℕ) (T : ℕ),
        (∀ d ∈ D, 0 < d ∧ (d : ℝ) ≤ X ^ α) →
          4 * (T : ℝ) * Real.log X < D.card →
          ∃ k : ℕ,
            0 < k ∧
              k ≤ ⌈X ^ (1 - α)⌉₊ ∧
              ∃ P : Finset ℕ,
                T < P.card ∧ ∀ p ∈ P, Nat.Prime p ∧ p ≤ ⌊X⌋₊ ∧ ∃ d ∈ D, p = d * k + 1 := by
  obtain ⟨Y, hY⟩ := Filter.eventually_atTop.mp hθ
  have hpow := (tendsto_rpow_atTop (sub_pos.mpr hα)).eventually_ge_atTop Y
  filter_upwards [hpow, Filter.eventually_gt_atTop (1 : ℝ)] with X hXY hX
  exact seed_primes_of_card hα hX hXY hY

/-- For `d ≤ u^2`, the surplus exponent in the fifth-power construction
absorbs the factor four in the modulus, at the scale `d*u^3`. -/
theorem four_fifth_power_modulus_le {α : ℝ} (hα : α < 1) {u d : ℕ} (hu₁ : (1 : ℝ) ≤ u)
    (hu : 4 ≤ (u : ℝ) ^ (5 * α - 2)) (hd : 0 < d) (hdu : d ≤ u ^ 2) :
    ((d * 4 : ℕ) : ℝ) ≤ ((d * u ^ 3 : ℕ) : ℝ) ^ α := by
  have hu₀ : (0 : ℝ) < u := zero_lt_one.trans_le hu₁
  have hd₁ : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd₀ : (0 : ℝ) < d := zero_lt_one.trans_le hd₁
  have hduR : (d : ℝ) ≤ (u : ℝ) ^ 2 := by exact_mod_cast hdu
  push_cast only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [Real.mul_rpow hd₀.le (pow_nonneg hu₀.le _), ← Real.rpow_natCast_mul hu₀.le]
  have hleft : 4 * (d : ℝ) ^ (1 - α) ≤ (u : ℝ) ^ ((3 : ℝ) * α) :=
    calc
      _ ≤ (u : ℝ) ^ (5 * α - 2) * ((u : ℝ) ^ 2) ^ (1 - α) :=
        mul_le_mul hu (Real.rpow_le_rpow hd₀.le hduR (sub_nonneg.mpr hα.le))
          (Real.rpow_nonneg hd₀.le _) (Real.rpow_nonneg hu₀.le _)
      _ = _ := by
        rw [← Real.rpow_natCast_mul hu₀.le, ← Real.rpow_add hu₀]
        congr 1
        push_cast only [Nat.cast_ofNat]
        ring
  calc
    _ = (d : ℝ) ^ α * (4 * (d : ℝ) ^ (1 - α)) := by
      rw [mul_left_comm, ← Real.rpow_add hd₀, show α + (1 - α) = 1 by ring, Real.rpow_one, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left hleft (Real.rpow_nonneg hd₀.le _)

/-- At a fifth-power scale satisfying the displayed cutoffs, the
distribution exponent absorbs the factor four in each modulus. Apply
the theta estimate at `d*u^3` to supply the second-stage progression. -/
theorem theta_four_fifth_power_at {α Y : ℝ} (hα₁ : α < 1) {u : ℕ} (hu : 4 ≤ (u : ℝ) ^ (5 * α - 2))
    (hU : max 1 Y ≤ (u : ℝ))
    (hY :
      ∀ y : ℝ,
        Y ≤ y →
          ∀ d a : ℕ,
            0 < d →
              (d : ℝ) ≤ y ^ α →
              a.Coprime d → y / (2 * (d.totient : ℝ)) ≤ thetaInProgressionReal y d a) :
    ∀ d a : ℕ,
      0 < d →
        d ≤ u ^ 2 →
        a.Coprime (d * 4) →
        ((d * u ^ 3 : ℕ) : ℝ) / (2 * ((d * 4).totient : ℝ)) ≤
          thetaInProgressionReal ((d * u ^ 3 : ℕ) : ℝ) (d * 4) a := by
  intro d a hd hdu ha
  have hu₁ : (1 : ℝ) ≤ u := (le_max_left 1 Y).trans hU
  have hu₀ : (0 : ℝ) < u := zero_lt_one.trans_le hu₁
  have hd₁ : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hcut : Y ≤ ((d * u ^ 3 : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_pow]
    exact
      ((le_max_right 1 Y).trans hU).trans
        ((le_self_pow₀ hu₁ (by decide : 3 ≠ 0)).trans
          (le_mul_of_one_le_left (pow_nonneg hu₀.le _) hd₁))
  exact
    hY _ hcut (d * 4) a (Nat.mul_pos hd (by decide)) (four_fifth_power_modulus_le hα₁ hu₁ hu hd hdu)
      ha

/-- A uniform theta lower bound at an exponent strictly between `2/5`
and `1` also covers the modulus-four fifth-power sieve. Its excess
exponent absorbs the fixed factor four in the modulus `4*d`. -/
theorem eventually_theta_four_fifth_power {α : ℝ} (hα : 2 / 5 < α) (hα₁ : α < 1)
    (hθ :
      ∀ᶠ y : ℝ in Filter.atTop,
        ∀ d a : ℕ,
          0 < d →
            (d : ℝ) ≤ y ^ α →
            a.Coprime d → y / (2 * (d.totient : ℝ)) ≤ thetaInProgressionReal y d a) :
    ∀ᶠ u : ℕ in Filter.atTop,
      ∀ d a : ℕ,
        0 < d →
          d ≤ u ^ 2 →
          a.Coprime (d * 4) →
          ((d * u ^ 3 : ℕ) : ℝ) / (2 * ((d * 4).totient : ℝ)) ≤
            thetaInProgressionReal ((d * u ^ 3 : ℕ) : ℝ) (d * 4) a := by
  obtain ⟨Y, hY⟩ := Filter.eventually_atTop.mp hθ
  have hγ : 0 < 5 * α - 2 := by linarith only [hα]
  have hU : Filter.Tendsto (fun u : ℕ => (u : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop
  have hlarge := ((tendsto_rpow_atTop hγ).comp hU).eventually_ge_atTop 4
  filter_upwards [hlarge, hU.eventually_ge_atTop (max 1 Y)] with u hu hU
  exact theta_four_fifth_power_at hα₁ hu hU hY

/-- The half-main-term theta lower bound on all cutoffs in
`[X^(1-α), X]`, for reduced classes outside a single exceptional set.
The coupled condition `q * X^(1-α) ≤ y` lets the cutoff vary with the divisor. -/
@[expose]
def ThetaOutsideWindow (α X : ℝ) (E : Finset ℕ) : Prop :=
  ∀ y : ℝ,
    X ^ (1 - α) ≤ y →
      y ≤ X →
      ∀ d a : ℕ,
        0 < d →
          (d : ℝ) * X ^ (1 - α) ≤ y →
          (∀ e ∈ E, ¬e ∣ d) → a.Coprime d → y / (2 * (d.totient : ℝ)) ≤ thetaInProgressionReal y d a

/-- A theta window for a larger distribution exponent also covers a smaller one,
with the same exceptional conductors and the same main term. -/
theorem theta_window_of_le {α β X : ℝ} {E : Finset ℕ} (hX : 1 ≤ X) (hab : α ≤ β)
    (h : ThetaOutsideWindow β X E) : ThetaOutsideWindow α X E := by
  have hl := Real.rpow_le_rpow_of_exponent_le hX (sub_le_sub_left hab 1)
  intro y hy hyX d a hd hdy hav hcop
  exact
    h y (hl.trans hy) hyX d a hd ((mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg d)).trans hdy) hav
      hcop

/-- A uniform relative Mangoldt lower bound on the cutoff window,
with the same exceptional moduli at every cutoff in that window. -/
def PsiOutsideWindow (α X : ℝ) (E : Finset ℕ) : Prop :=
  ∀ y : ℝ,
    X ^ (1 - α) ≤ y →
      y ≤ X →
      ∀ q a : ℕ,
        0 < q →
          (q : ℝ) * X ^ (1 - α) ≤ y →
          (∀ e ∈ E, ¬e ∣ q) → a.Coprime q → 3 * y / (4 * (q.totient : ℝ)) ≤ psiInProgression y q a

/-- For any fixed exponent below one half, higher prime powers cost at
most one quarter of the main term throughout sufficiently large windows.
A Mangoldt lower bound of three quarters then yields the theta bound. -/
theorem eventually_theta_of_psi_window {α : ℝ} (hα : α < 1 / 2) :
    ∀ᶠ X : ℝ in Filter.atTop,
      ∀ E : Finset ℕ, PsiOutsideWindow α X E → ThetaOutsideWindow α X E := by
  have hβ : 0 < 1 - α := by linarith only [hα]
  obtain ⟨Y, hY⟩ :=
    Filter.eventually_atTop.mp (eventually_half_main_absorbs (A := 36) (by norm_num only) hα)
  filter_upwards [(tendsto_rpow_atTop hβ).eventually_ge_atTop (max 1 Y)] with X hX
  intro E hψ y hy hyX q a hq hqy hE ha
  have hy₁ : 1 ≤ y := ((le_max_left 1 Y).trans hX).trans hy
  have hy₀ : 0 < y := zero_lt_one.trans_le hy₁
  have hpowYX := Real.rpow_le_rpow hy₀.le hyX hβ.le
  have hqpow : (q : ℝ) ≤ y ^ α := by
    rw [show y ^ α = y / y ^ (1 - α) by
        calc
          y ^ α = y ^ (1 - (1 - α)) := by rw [sub_sub_cancel]
          _ = _ := by rw [Real.rpow_sub hy₀, Real.rpow_one]]
    exact
      (le_div_iff₀ (Real.rpow_pos_of_pos hy₀ (1 - α))).mpr
        ((mul_le_mul_of_nonneg_left hpowYX (Nat.cast_nonneg q)).trans hqy)
  have hmain := hY y (((le_max_right 1 Y).trans hX).trans hy) q hq hqpow
  have hpow : (1 : ℝ) ≤ (1 + Real.log y) ^ 2 :=
    one_le_pow₀ (le_add_of_nonneg_right (Real.log_nonneg hy₁))
  have hsqrt :=
    mul_le_mul_of_nonneg_left hpow
      (mul_nonneg (by norm_num only : (0 : ℝ) ≤ 36) (Real.sqrt_nonneg y))
  rw [mul_one] at hsqrt
  have hprime := (psi_sub_thetaInProgression_bounds y q a hy₁).2
  have hbound := hψ y hy hyX q a hq hqy hE ha
  have hden : 3 * y / (4 * (q.totient : ℝ)) = (3 / 2) * (y / (2 * (q.totient : ℝ))) := by
    rw [show (4 : ℝ) * q.totient = 2 * (2 * q.totient) by ring, div_mul_eq_div_div_swap,
      mul_div_assoc, mul_div_assoc]
    ring
  rw [hden] at hbound
  linarith only [hbound, hprime, hsqrt, hmain]

/-- The first-stage divisor cutoffs all lie in the common theta window.
The totient bound gives the same lower bound at every eligible divisor. -/
theorem divisor_theta_of_window {α X : ℝ} (hX : 1 ≤ X) {E : Finset ℕ}
    (hθ : ThetaOutsideWindow α X E) {d : ℕ} (hd : 0 < d) (hdX : (d : ℝ) ≤ X ^ α)
    (hE : ∀ e ∈ E, ¬e ∣ d) :
    X ^ (1 - α) / 2 ≤ thetaInProgressionReal ((d : ℝ) * X ^ (1 - α)) d 1 := by
  have hX₀ := zero_lt_one.trans_le hX
  have hu := Real.rpow_nonneg hX₀.le (1 - α)
  have hd₁ : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hlow := le_mul_of_one_le_left hu hd₁
  have hhigh : (d : ℝ) * X ^ (1 - α) ≤ X :=
    calc
      _ ≤ X ^ α * X ^ (1 - α) := mul_le_mul_of_nonneg_right hdX hu
      _ = X := by rw [← Real.rpow_add hX₀, show α + (1 - α) = 1 by ring, Real.rpow_one]
  refine le_trans ?_ (hθ _ hlow hhigh d 1 hd le_rfl hE (Nat.coprime_one_left _))
  have hφ₀ : (0 : ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr hd
  have hφ : (d.totient : ℝ) ≤ d := by exact_mod_cast Nat.totient_le d
  apply (le_div_iff₀ (mul_pos (by norm_num only) hφ₀)).mpr
  calc
    _ = (d.totient : ℝ) * X ^ (1 - α) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hφ hu

/-- Under `2/5 ≤ α < 1`, each cutoff `d*u^3` lies in the common
fifth-power theta window. The modulus-four bound supplies eligible reduced classes. -/
theorem four_fifth_theta_of_window {α : ℝ} (hα : 2 / 5 ≤ α) {u : ℕ} (hu₁ : (1 : ℝ) ≤ u)
    (hu : 4 ≤ (u : ℝ) ^ (5 * α - 2)) {E : Finset ℕ} (hθ : ThetaOutsideWindow α ((u : ℝ) ^ 5) E)
    {d a : ℕ} (hd : 0 < d) (hdu : d ≤ u ^ 2) (hE : ∀ e ∈ E, ¬e ∣ d * 4) (ha : a.Coprime (d * 4)) :
    ((d * u ^ 3 : ℕ) : ℝ) / (2 * ((d * 4).totient : ℝ)) ≤
      thetaInProgressionReal ((d * u ^ 3 : ℕ) : ℝ) (d * 4) a := by
  have hu₀ := zero_le_one.trans hu₁
  have hd₁ : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hlow : ((u : ℝ) ^ 5) ^ (1 - α) ≤ ((d * u ^ 3 : ℕ) : ℝ) := by
    rw [← Real.rpow_natCast_mul hu₀, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_pow]
    refine
      (Real.rpow_le_rpow_of_exponent_le hu₁ (show 5 * (1 - α) ≤ 3 by linarith only [hα])).trans ?_
    rw [Real.rpow_ofNat]
    exact le_mul_of_one_le_left (pow_nonneg hu₀ _) hd₁
  have hhigh : ((d * u ^ 3 : ℕ) : ℝ) ≤ (u : ℝ) ^ 5 := by
    exact_mod_cast
      (calc
        d * u ^ 3 ≤ u ^ 2 * u ^ 3 := Nat.mul_le_mul_right _ hdu
        _ = u ^ 5 := (pow_add u 2 3).symm)
  have hcoupled : ((d * 4 : ℕ) : ℝ) * ((u : ℝ) ^ 5) ^ (1 - α) ≤ ((d * u ^ 3 : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_pow, mul_assoc, ←
      Real.rpow_natCast_mul hu₀, Nat.cast_ofNat]
    refine
      mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_right hu (Real.rpow_nonneg hu₀ _)).trans_eq ?_) (Nat.cast_nonneg d)
    rw [← Real.rpow_add (zero_lt_one.trans_le hu₁), show 5 * α - 2 + 5 * (1 - α) = (3 : ℝ) by ring,
      Real.rpow_ofNat]
  exact hθ _ hlow hhigh (d * 4) a (Nat.mul_pos hd (by decide)) hcoupled hE ha

open Classical in
/-- Orthogonality transfers a uniform bound on the unsmoothed character
errors to the same bound in each reduced progression. The number of
characters is exactly the totient that divides the weighted sum. -/
theorem psi_error_le_of_character_errors {q a : ℕ} (hq : 0 < q) (ha : a.Coprime q) {y R : ℝ}
    (h :
      ∀ χ : DirichletCharacter ℂ q,
        ‖Arithmetic.characterMangoldtSum y χ - (if χ = 1 then (y : ℂ) else 0)‖ ≤ R) :
    |psiInProgression y q a - y / (q.totient : ℝ)| ≤ R := by
  classical
  let : NeZero q := ⟨hq.ne'⟩
  let u := ZMod.unitOfCoprime a ha
  let w : DirichletCharacter ℂ q → ℂ := fun χ => χ (↑(u⁻¹) : ZMod q)
  have hfilter :
    (Finset.Ioc 0 ⌊y⌋₊).filter (fun n : ℕ => (u : ZMod q) = (n : ZMod q)) =
      (Finset.Ioc 0 ⌊y⌋₊).filter (fun n => n % q = a % q) := by
    ext n
    simp only [u, Finset.mem_filter, ZMod.coe_unitOfCoprime, ZMod.natCast_eq_natCast_iff']
    exact and_congr_right (fun _ => eq_comm)
  have hsum :
    (∑ χ, w χ * Arithmetic.characterMangoldtSum y χ) =
      (q.totient : ℂ) * (psiInProgression y q a : ℂ) := by
    have hs :=
      Arithmetic.sum_character_weighted_eq_progression u (Finset.Ioc 0 ⌊y⌋₊)
        (fun n => (ArithmeticFunction.vonMangoldt n : ℂ))
    rw [hfilter] at hs
    simpa only [w, Arithmetic.characterMangoldtSum, psiInProgression, Complex.ofReal_sum] using hs
  have hmain : (∑ χ, w χ * (if χ = 1 then (y : ℂ) else 0)) = (y : ℂ) := by
    rw [Finset.sum_eq_single (1 : DirichletCharacter ℂ q)]
    · simp only [w, MulChar.one_apply (Units.isUnit (u⁻¹)), one_mul, ite_true]
    · intro χ _ hχ
      simp only [ite_eq_right hχ, mul_zero]
    · exact fun hn => (hn (Finset.mem_univ _)).elim
  have herrors :
    ‖(q.totient : ℂ) * (psiInProgression y q a : ℂ) - (y : ℂ)‖ ≤ (q.totient : ℝ) * R := by
    have hpoint (χ : DirichletCharacter ℂ q) :
      ‖w χ * Arithmetic.characterMangoldtSum y χ - w χ * (if χ = 1 then (y : ℂ) else 0)‖ ≤ R := by
      rw [← mul_sub, norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (DirichletCharacter.norm_le_one χ _)).trans (h χ)
    rw [← hsum, ← hmain, ← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ χ : DirichletCharacter ℂ q, R :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum (fun χ _ => hpoint χ))
      _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card,
          DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q]
  have hφ : 0 < (q.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
  have heq :
    (q.totient : ℂ) * (psiInProgression y q a : ℂ) - (y : ℂ) =
      ((q.totient : ℝ) * (psiInProgression y q a - y / (q.totient : ℝ)) : ℝ) := by
    rw [mul_sub, mul_comm (q.totient : ℝ) (y / (q.totient : ℝ)), div_mul_cancel₀ _ hφ.ne']
    push_cast only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_natCast]
  rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hφ] at herrors
  exact le_of_mul_le_mul_left herrors hφ

/-- Error bounds for primitive character sums transfer to each reduced
progression. Add the missing Euler-factor mass at the ambient modulus
before averaging over characters, retaining the principal main term. -/
theorem psi_error_le_of_primitive_errors {q a : ℕ} (hq : 0 < q) (ha : a.Coprime q) {y R : ℝ}
    (hy : 1 ≤ y)
    (hprimitive :
      ∀ d : ℕ,
        d ∣ q →
          ∀ χ : DirichletCharacter ℂ d,
            χ.IsPrimitive →
              ‖Arithmetic.characterMangoldtSum y χ -
                    @ite ℂ (χ = 1) (Classical.propDecidable _) (y : ℂ) 0‖ ≤
                R) :
    |psiInProgression y q a - y / (q.totient : ℝ)| ≤
      R + (q.primeFactors.card : ℝ) * Real.log y := by
  classical
  let : NeZero q := ⟨hq.ne'⟩
  apply psi_error_le_of_character_errors hq ha
  intro χ
  have he : (if χ.primitiveCharacter = 1 then (y : ℂ) else 0) = (if χ = 1 then (y : ℂ) else 0) := by
    by_cases h : χ = 1
    · subst χ
      rw [DirichletCharacter.primitiveCharacter_one, ite_eq_left rfl, ite_eq_left rfl]
    · rw [ite_eq_right (Arithmetic.primitiveCharacter_ne_one χ h), ite_eq_right h]
  have hp :=
    hprimitive χ.conductor χ.conductor_dvd_level χ.primitiveCharacter
      χ.primitiveCharacter_isPrimitive
  rw [he] at hp
  have hm := Arithmetic.norm_characterMangoldt_sub_primitive hq.ne' χ hy
  calc
    _ ≤
        ‖Arithmetic.characterMangoldtSum y χ -
              Arithmetic.characterMangoldtSum y χ.primitiveCharacter‖ +
          ‖Arithmetic.characterMangoldtSum y χ.primitiveCharacter -
              (if χ = 1 then (y : ℂ) else 0)‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ _ := (add_le_add hm hp).trans_eq (add_comm _ _)

/-- Fixed-level dyadic density with strip boundary σ₀ and exponent κ, counting
primitive zeros with multiplicity at conductors dividing the progression level. -/
def LevelDensityAt (σ₀ κ C : ℝ) : Prop :=
  ∀ R T n : ℕ,
    0 < n →
      n ≤ R →
        let S :=
          (DirichletLFunction.LogFreeDensity.occurrenceLedger R σ₀ T).filter
            (fun o ↦ o.1.val + 1 ∣ n)
        ∀ σ : ℝ,
          σ₀ ≤ σ →
            σ ≤ 1 →
            ∀ j : ℕ,
              (((S.filter
                          (fun o ↦
                            σ ≤ (DirichletLFunction.LogFreeDensity.occurrenceValue o).re)).filter
                      (fun o ↦
                        |(DirichletLFunction.LogFreeDensity.occurrenceValue o).im| ≤
                          (2 ^ (j + 1) : ℕ))).card :
                  ℝ) ≤
                C * Real.exp (κ * Real.log n * (1 - σ)) * ((2 ^ (j + 1) : ℕ) : ℝ) ^ (κ * (1 - σ))

/-- The level-wise density input needed for the `2.31` window. Count
primitive zeros of conductors dividing the level, including multiplicity,
at dyadic heights in the strip starting at `73/125`. -/
def LevelDensity231 (C : ℝ) : Prop :=
  LevelDensityAt (73 / 125) (2401 / 1000) C

/-- Comparing the ambient occurrence ledger with the fixed-level rectangle yields
the dyadic density estimate at the same strip boundary and exponent. -/
theorem levelDensityAt_of_rectangle {σ₀ κ C : ℝ}
    (h :
      ∀ n J : ℕ,
        0 < n →
          2 ≤ J →
          ∀ σ : ℝ,
            σ₀ ≤ σ →
              σ ≤ 1 →
              (((DirichletLFunction.LogFreeDensity.occurrenceLedger n σ J).filter
                      (fun o ↦ o.1.val + 1 ∣ n)).card :
                  ℝ) ≤
                C * ((n : ℝ) * J) ^ (κ * (1 - σ))) :
    LevelDensityAt σ₀ κ C := by
  intro R T n hn hnR
  dsimp only
  intro σ hσ hσ' j
  let J := 2 ^ (j + 1)
  have hJ : 2 ≤ J := by exact Nat.le_self_pow (Nat.succ_ne_zero j) 2
  have hcard :=
    (Nat.cast_le (α := ℝ)).mpr
      (DirichletLFunction.LogFreeDensity.card_level_ledger_le (T := T) (J := J) (σ₀ := σ₀) (σ := σ)
        hn hnR)
  refine hcard.trans ((h n J hn hJ σ hσ hσ').trans_eq ?_)
  have hn₀ : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have he : Real.log n * (κ * (1 - σ)) = κ * Real.log n * (1 - σ) := by ring
  rw [Real.mul_rpow hn₀.le (Nat.cast_nonneg J), Real.rpow_def_of_pos hn₀, he, ← mul_assoc]

/-- A density bound at the progression level itself and at integer heights
supplies the dyadic input, even when the construction uses a larger ambient
conductor cutoff. The count comparison preserves analytic multiplicity. -/
theorem levelDensity231_of_rectangle {C : ℝ}
    (h :
      ∀ n J : ℕ,
        0 < n →
          2 ≤ J →
          ∀ σ : ℝ,
            73 / 125 ≤ σ →
              σ ≤ 1 →
              (((DirichletLFunction.LogFreeDensity.occurrenceLedger n σ J).filter
                      (fun o ↦ o.1.val + 1 ∣ n)).card :
                  ℝ) ≤
                C * ((n : ℝ) * J) ^ ((2401 / 1000 : ℝ) * (1 - σ))) :
    LevelDensity231 C := by exact levelDensityAt_of_rectangle h

/-- On any fixed logarithmic-width strip next to one, the existing
family density theorem gives a uniform bound for the fixed-level count.
The bound includes all primitive zeros and their analytic multiplicities. -/
theorem level_rectangle_near_one {n J : ℕ} (hJ : 2 ≤ J) {σ L : ℝ} (hσ₀ : 1 / 2 ≤ σ) (hσ₁ : σ ≤ 1)
    (hgap : (1 - σ) * Real.log (((n + 1 : ℕ) : ℝ) * J) ≤ L) :
    let A := DirichletLFunction.LogFreeDensity.familyDensityExponent
    let C := DirichletLFunction.LogFreeDensity.familyDensityCoeff
    (((DirichletLFunction.LogFreeDensity.occurrenceLedger n σ J).filter
            (fun o ↦ o.1.val + 1 ∣ n)).card :
        ℝ) ≤
      C * Real.exp (A * L) := by
  dsimp only
  let A := DirichletLFunction.LogFreeDensity.familyDensityExponent
  let C := DirichletLFunction.LogFreeDensity.familyDensityCoeff
  obtain ⟨hA, hC, hD⟩ := DirichletLFunction.LogFreeDensity.familyDensity_at
  let δ := A * (1 - σ)
  have hδ : 0 ≤ δ := mul_nonneg hA.le (sub_nonneg.mpr hσ₁)
  have hf :=
    DirichletLFunction.LogFreeDensity.familyNat_rpow_le n J σ C δ hσ₁ hC.le hδ hJ
      (fun T hT ↦ hD T hT σ hσ₀ hσ₁)
  rw [DirichletLFunction.LogFreeDensity.familyNat_ledger_card] at hf
  refine ((Nat.cast_le (α := ℝ)).mpr (Finset.card_filter_le _ _)).trans (hf.trans ?_)
  have h₁ : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
  have h₂ : (0 : ℝ) < J := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) hJ)
  rw [mul_assoc, Real.rpow_eq_pow, Real.rpow_eq_pow, ← Real.mul_rpow h₁.le h₂.le,
    Real.rpow_def_of_pos (mul_pos h₁ h₂)]
  apply mul_le_mul_of_nonneg_left _ hC.le
  apply Real.exp_le_exp.mpr
  change Real.log (((n + 1 : ℕ) : ℝ) * J) * (A * (1 - σ)) ≤ A * L
  calc
    _ = A * ((1 - σ) * Real.log (((n + 1 : ℕ) : ℝ) * J)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hgap hA.le

/-- To obtain the exponent-`2401/1000` density input, a fixed-level
rectangle bound is only needed outside a fixed logarithmic-width strip
next to one. Inside that strip, increase the absolute density constant
using the already-proved family bound. -/
theorem levelDensity231_of_outside_near_one {C L : ℝ} (hC : 0 ≤ C)
    (h :
      ∀ n J : ℕ,
        0 < n →
          2 ≤ J →
          ∀ σ : ℝ,
            73 / 125 ≤ σ →
              σ ≤ 1 →
              L < (1 - σ) * Real.log (((n + 1 : ℕ) : ℝ) * J) →
              (((DirichletLFunction.LogFreeDensity.occurrenceLedger n σ J).filter
                      (fun o ↦ o.1.val + 1 ∣ n)).card :
                  ℝ) ≤
                C * ((n : ℝ) * J) ^ ((2401 / 1000 : ℝ) * (1 - σ))) :
    ∃ C' : ℝ, 0 ≤ C' ∧ LevelDensity231 C' := by
  let A := DirichletLFunction.LogFreeDensity.familyDensityExponent
  let K := DirichletLFunction.LogFreeDensity.familyDensityCoeff * Real.exp (A * L)
  have hK : 0 ≤ K :=
    mul_nonneg DirichletLFunction.LogFreeDensity.familyDensity_at.2.1.le (Real.exp_pos _).le
  refine ⟨C + K, add_nonneg hC hK, levelDensity231_of_rectangle ?_⟩
  intro n J hn hJ σ hσ₀ hσ₁
  let W := ((n : ℝ) * J) ^ ((2401 / 1000 : ℝ) * (1 - σ))
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hJ₁ : (1 : ℝ) ≤ J := by exact_mod_cast (Nat.le_trans (by decide : 1 ≤ 2) hJ)
  have hW : 1 ≤ W :=
    Real.one_le_rpow (one_le_mul_of_one_le_of_one_le hn₁ hJ₁)
      (mul_nonneg (by norm_num only) (sub_nonneg.mpr hσ₁))
  by_cases hg : L < (1 - σ) * Real.log (((n + 1 : ℕ) : ℝ) * J)
  · exact
      (h n J hn hJ σ hσ₀ hσ₁ hg).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hK) (zero_le_one.trans hW))
  · have hnear :=
      level_rectangle_near_one (n := n) hJ ((by norm_num only : (1 / 2 : ℝ) ≤ 73 / 125).trans hσ₀)
        hσ₁ (le_of_not_gt hg)
    exact
      hnear.trans
        ((le_add_of_nonneg_left hC : K ≤ C + K).trans
          (le_mul_of_one_le_right (add_nonneg hC hK) hW))

/-- Below real part four fifths, the exponent margin absorbs any fixed power of log Q
uniformly for Q at least one. The constant depends only on the logarithmic power. -/
theorem lower_strip_log_loss (k : ℕ) :
    ∃ K : ℝ,
      0 ≤ K ∧
        ∀ Q σ : ℝ,
          1 ≤ Q →
            σ ≤ 4 / 5 →
            Q ^ ((12 / 5 : ℝ) * (1 - σ)) * Real.log Q ^ k ≤
              K * Q ^ ((2401 / 1000 : ℝ) * (1 - σ)) := by
  let δ : ℝ := 1 / (5000 * ((k : ℝ) + 1))
  have hδ : 0 < δ := by positivity
  refine ⟨δ⁻¹ ^ k, by positivity, ?_⟩
  intro Q σ hQ hσ
  have hq := zero_le_one.trans hQ
  have hlog := pow_le_pow_left₀ (Real.log_nonneg hQ) (Real.log_le_rpow_div hq hδ) k
  rw [div_eq_mul_inv, mul_pow, ← Real.rpow_mul_natCast hq] at hlog
  have hδk : δ * (k : ℝ) ≤ 1 / 5000 := by
    calc
      _ ≤ δ * ((k : ℝ) + 1) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hδ.le
      _ = _ := by
        dsimp only [δ]
        rw [← div_div, div_mul_cancel₀ _ (by positivity)]
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left hlog (Real.rpow_nonneg hq _)
    _ = δ⁻¹ ^ k * Q ^ ((12 / 5 : ℝ) * (1 - σ) + δ * k) := by
      rw [Real.rpow_add (zero_lt_one.trans_le hQ)]
      ring
    _ ≤ _ :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hQ (by linarith only [hδk, hσ]))
        (pow_nonneg (inv_nonneg.mpr hδ.le) _)

/-- A fixed-level density bound of exponent 12/5 may lose a fixed logarithmic power
up to real part four fifths. Above that point the same bound must be log-free.
The two ranges together supply the density input for coefficient 2.31. -/
theorem levelDensity231_of_split_loss {C : ℝ} (hC : 0 ≤ C) (k : ℕ)
    (h :
      ∀ n J : ℕ,
        0 < n →
          2 ≤ J →
            ∀ σ : ℝ,
              73 / 125 ≤ σ →
                σ ≤ 1 →
                  let Q := (n : ℝ) * J
                  (((DirichletLFunction.LogFreeDensity.occurrenceLedger n σ J).filter
                          (fun o ↦ o.1.val + 1 ∣ n)).card :
                      ℝ) ≤
                    C *
                      (Q ^ ((12 / 5 : ℝ) * (1 - σ)) * (if σ ≤ 4 / 5 then Real.log Q ^ k else 1))) :
    ∃ C' : ℝ, 0 ≤ C' ∧ LevelDensity231 C' := by
  obtain ⟨K, hK, hlow⟩ := lower_strip_log_loss k
  refine ⟨C * max K 1, mul_nonneg hC (hK.trans (le_max_left _ _)), levelDensity231_of_rectangle ?_⟩
  intro n J hn hJ σ hs hu
  let Q := (n : ℝ) * J
  have hQ : 1 ≤ Q :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast hn)
      (by exact_mod_cast (show 1 ≤ J from (by decide : 1 ≤ 2).trans hJ))
  have hw := Real.rpow_nonneg (zero_le_one.trans hQ) ((2401 / 1000 : ℝ) * (1 - σ))
  rw [mul_assoc]
  apply (h n J hn hJ σ hs hu).trans
  apply mul_le_mul_of_nonneg_left _ hC
  split_ifs with hl
  · exact (hlow Q σ hQ hl).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hw)
  · rw [mul_one]
    exact
      (Real.rpow_le_rpow_of_exponent_le hQ
            (mul_le_mul_of_nonneg_right (by norm_num only) (sub_nonneg.mpr hu))).trans
        (le_mul_of_one_le_left hw (le_max_right _ _))

/-- The classical lower-strip density exponents are bounded by `(12/5)(1-σ)`.
The two denominators both reach their minimum of 5/4 at the branch boundary. -/
theorem classical_density_exponent_le {σ : ℝ} (hσ : σ ≤ 1) :
    (if σ ≤ 3 / 4 then 3 * (1 - σ) / (2 - σ) else 3 * (1 - σ) / (3 * σ - 1)) ≤
      12 / 5 * (1 - σ) := by
  have hn := sub_nonneg.mpr hσ
  split_ifs with h
  · apply (div_le_iff₀ (by linarith only [h])).mpr
    nlinarith only [mul_nonneg hn (sub_nonneg.mpr h)]
  · apply (div_le_iff₀ (by linarith only [lt_of_not_ge h])).mpr
    nlinarith only [mul_nonneg hn (sub_nonneg.mpr (le_of_not_ge h))]

/-- Every positive distribution exponent strictly below 5/12 admits a density exponent
strictly above 12/5 with product below one. A fixed positive additive loss is available
uniformly up to σ = 4/5 in the lower strip. -/
theorem density_margin_below_five_twelfths {θ : ℝ} (ht : 0 < θ) (ht' : θ < 5 / 12) :
    ∃ κ δ : ℝ,
      12 / 5 < κ ∧
        κ * θ < 1 ∧
        0 < δ ∧
        ∀ σ : ℝ,
          σ ≤ 4 / 5 →
            (if σ ≤ 3 / 4 then 3 * (1 - σ) / (2 - σ) else 3 * (1 - σ) / (3 * σ - 1)) + δ ≤
              κ * (1 - σ) := by
  obtain ⟨κ, hk, hk'⟩ :=
    exists_between ((lt_div_iff₀ ht).mpr (show 12 / 5 * θ < 1 by linarith only [ht']))
  refine
    ⟨κ, (κ - 12 / 5) / 5, hk, (lt_div_iff₀ ht).mp hk', div_pos (sub_pos.mpr hk) (by norm_num only),
      fun σ hσ => ?_⟩
  have h := classical_density_exponent_le (hσ.trans (by norm_num only : (4 / 5 : ℝ) ≤ 1))
  nlinarith only [h, mul_nonneg (sub_nonneg.mpr hk.le) (sub_nonneg.mpr hσ)]

/-- Classical fixed-level rectangle estimates with a small additive lower-strip loss
supply the dyadic ledger bound at a density exponent compatible with θ. -/
theorem levelDensityAt_of_classical_bounds {θ : ℝ} (ht : 0 < θ) (ht' : θ < 5 / 12) :
    ∃ κ δ : ℝ,
      12 / 5 < κ ∧
        κ * θ < 1 ∧
          0 < δ ∧
            ∀ σ₀ C : ℝ,
              0 ≤ C →
                (∀ n J : ℕ,
                    0 < n →
                      2 ≤ J →
                        ∀ σ : ℝ,
                          σ₀ ≤ σ →
                            σ ≤ 1 →
                              let e :=
                                if σ ≤ 4 / 5 then
                                  (if σ ≤ 3 / 4 then 3 * (1 - σ) / (2 - σ)
                                    else 3 * (1 - σ) / (3 * σ - 1)) +
                                    δ
                                else 12 / 5 * (1 - σ)
                              (((DirichletLFunction.LogFreeDensity.occurrenceLedger n σ J).filter
                                      (fun o ↦ o.1.val + 1 ∣ n)).card :
                                  ℝ) ≤
                                C * ((n : ℝ) * J) ^ e) →
                  LevelDensityAt σ₀ κ C := by
  obtain ⟨κ, δ, hk, hkθ, hd, hstrip⟩ := density_margin_below_five_twelfths ht ht'
  refine ⟨κ, δ, hk, hkθ, hd, fun σ₀ C hC h => ?_⟩
  apply levelDensityAt_of_rectangle
  intro n J hn hJ σ hlo hhi
  apply (h n J hn hJ σ hlo hhi).trans
  apply mul_le_mul_of_nonneg_left _ hC
  apply Real.rpow_le_rpow_of_exponent_le
  · exact
      one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr hn)
        (Nat.one_le_cast.mpr ((by decide : 1 ≤ 2).trans hJ))
  · by_cases hs : σ ≤ 4 / 5
    · simpa only [ite_eq_left hs] using hstrip σ hs
    · simpa only [ite_eq_right hs] using mul_le_mul_of_nonneg_right hk.le (sub_nonneg.mpr hhi)

/-- Choose one split for the middle-strip power saving and the upper-strip height sum.
Taking its complement strictly between θ and 1/κ leaves both inequalities strict. -/
theorem exists_common_density_split {θ κ : ℝ} (ht : 0 < θ) (hk : 2 ≤ κ) (hr : κ * θ < 1) :
    ∃ τ : ℝ, 1 / 2 ≤ τ ∧ τ ≤ 1 ∧ θ + τ < 1 ∧ κ * (1 - τ) < 1 := by
  have hk₀ : 0 < κ := lt_of_lt_of_le (by norm_num only : (0 : ℝ) < 2) hk
  obtain ⟨u, hu, hu'⟩ := exists_between ((lt_div_iff₀ hk₀).mpr (mul_comm κ θ ▸ hr))
  have hh : 1 / κ ≤ 1 / (2 : ℝ) := one_div_le_one_div_of_le (by norm_num only) hk
  have hm := (lt_div_iff₀ hk₀).mp hu'
  refine ⟨1 - u, ?_, ?_, ?_, ?_⟩
  · linarith only [hu', hh]
  · linarith only [ht, hu]
  · linarith only [hu]
  · rw [sub_sub_cancel, mul_comm]
    exact hm

/-- Below 5/12 the classical rectangle counts need only hold above the chosen split τ.
The resulting density bound uses the same τ as both weighted zero-sum estimates. -/
theorem levelDensityAt_common_split {θ : ℝ} (ht : 0 < θ) (ht' : θ < 5 / 12) :
    ∃ κ δ τ : ℝ,
      12 / 5 < κ ∧
        κ * θ < 1 ∧
          0 < δ ∧
            1 / 2 ≤ τ ∧
              τ ≤ 1 ∧
                θ + τ < 1 ∧
                  κ * (1 - τ) < 1 ∧
                    ∀ C : ℝ,
                      0 ≤ C →
                        (∀ n J : ℕ,
                            0 < n →
                              2 ≤ J →
                                ∀ σ : ℝ,
                                  τ ≤ σ →
                                    σ ≤ 1 →
                                      let e :=
                                        if σ ≤ 4 / 5 then
                                          (if σ ≤ 3 / 4 then 3 * (1 - σ) / (2 - σ)
                                            else 3 * (1 - σ) / (3 * σ - 1)) +
                                            δ
                                        else 12 / 5 * (1 - σ)
                                      (((DirichletLFunction.LogFreeDensity.occurrenceLedger n σ
                                                  J).filter
                                              (fun o ↦ o.1.val + 1 ∣ n)).card :
                                          ℝ) ≤
                                        C * ((n : ℝ) * J) ^ e) →
                          LevelDensityAt τ κ C := by
  obtain ⟨κ, δ, hk, hr, hd, h⟩ := levelDensityAt_of_classical_bounds ht ht'
  obtain ⟨τ, hlo, hhi, hm, hu⟩ :=
    exists_common_density_split ht ((by norm_num only : (2 : ℝ) ≤ 12 / 5).trans hk.le) hr
  exact ⟨κ, δ, τ, hk, hr, hd, hlo, hhi, hm, hu, h τ⟩

/-- On the lower density strip, the two classical exponents cross at three quarters.
Even at the crossing their minimum leaves an additive exponent loss of 1/4000
within the exponent used for the coefficient-2.31 construction. -/
theorem lower_strip_density_exponent {σ : ℝ} (hσ : σ ≤ 4 / 5) :
    (if σ ≤ 3 / 4 then 3 * (1 - σ) / (2 - σ) else 3 * (1 - σ) / (3 * σ - 1)) + 1 / 4000 ≤
      2401 / 1000 * (1 - σ) := by
  split_ifs with hs
  · have hd : 0 < 2 - σ := by linarith only [hs]
    rw [← le_sub_iff_add_le, div_le_iff₀ hd]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hs)
        (show 0 ≤ 2401 / 1000 * (1 - σ) + 1 / 1000 by linarith only [hs])]
  · have hd : 0 < 3 * σ - 1 := by linarith only [lt_of_not_ge hs]
    rw [← le_sub_iff_add_le, div_le_iff₀ hd]
    nlinarith only [mul_nonneg (sub_nonneg.mpr (le_of_not_ge hs))
        (show 0 ≤ 3 * (2401 / 1000) * (1 - σ) - 1 / 500 by linarith only [hσ])]

/-- Fixed-level rectangle counts with the two lower-strip exponents and a uniform
additive loss of 1/4000 suffice when the upper strip has a log-free bound of
exponent 12/5. Compare each power directly at the product of modulus and height. -/
theorem levelDensity231_of_classical_bounds {C : ℝ} (hC : 0 ≤ C)
    (h :
      ∀ n J : ℕ,
        0 < n →
          2 ≤ J →
            ∀ σ : ℝ,
              73 / 125 ≤ σ →
                σ ≤ 1 →
                  let e :=
                    if σ ≤ 4 / 5 then
                      (if σ ≤ 3 / 4 then 3 * (1 - σ) / (2 - σ) else 3 * (1 - σ) / (3 * σ - 1)) +
                        1 / 4000
                    else 12 / 5 * (1 - σ)
                  (((DirichletLFunction.LogFreeDensity.occurrenceLedger n σ J).filter
                          (fun o ↦ o.1.val + 1 ∣ n)).card :
                      ℝ) ≤
                    C * ((n : ℝ) * J) ^ e) :
    LevelDensity231 C := by
  apply levelDensity231_of_rectangle
  intro n J hn hJ σ hlo hhi
  apply (h n J hn hJ σ hlo hhi).trans
  apply mul_le_mul_of_nonneg_left _ hC
  apply Real.rpow_le_rpow_of_exponent_le
  · exact
      one_le_mul_of_one_le_of_one_le (by exact_mod_cast hn)
        (by exact_mod_cast (show 1 ≤ J from (by decide : 1 ≤ 2).trans hJ))
  · by_cases hs : σ ≤ 4 / 5
    · rw [ite_eq_left hs]
      exact lower_strip_density_exponent hs
    · rw [ite_eq_right hs]
      exact mul_le_mul_of_nonneg_right (by norm_num only) (sub_nonneg.mpr hhi)

/-- The multiplicity-counted density bound at a single modulus and all dyadic test heights. -/
abbrev LevelRectangleBound (τ A C : ℝ) (n : ℕ) : Prop :=
  ∀ J : ℕ,
    2 ≤ J →
      ∀ σ : ℝ,
        τ ≤ σ →
          σ ≤ 1 →
          (((DirichletLFunction.LogFreeDensity.occurrenceLedger n σ J).filter
                  (fun o ↦ o.1.val + 1 ∣ n)).card :
              ℝ) ≤
            C * ((n : ℝ) * J) ^ (A * (1 - σ))

/-- Dyadic counts from the ambient ledger at one progression level. -/
def LevelDyadicBound (τ A C : ℝ) (R T n : ℕ) : Prop :=
  let S :=
    (DirichletLFunction.LogFreeDensity.occurrenceLedger R τ T).filter (fun o ↦ o.1.val + 1 ∣ n)
  ∀ σ : ℝ,
    τ ≤ σ →
      σ ≤ 1 →
      ∀ j : ℕ,
        (((S.filter (fun o ↦ σ ≤ (DirichletLFunction.LogFreeDensity.occurrenceValue o).re)).filter
                (fun o ↦
                  |(DirichletLFunction.LogFreeDensity.occurrenceValue o).im| ≤
                    (2 ^ (j + 1) : ℕ))).card :
            ℝ) ≤
          C * Real.exp (A * Real.log n * (1 - σ)) * ((2 ^ (j + 1) : ℕ) : ℝ) ^ (A * (1 - σ))

/-- A rectangle bound at n controls its conductor-filtered counts in every larger ledger. -/
theorem dyadic_of_level_rectangle {τ A C : ℝ} {R T n : ℕ} (hn : 0 < n) (hnR : n ≤ R)
    (h : LevelRectangleBound τ A C n) : LevelDyadicBound τ A C R T n := by
  dsimp only [LevelDyadicBound]
  intro σ hσ hσ' j
  let J := 2 ^ (j + 1)
  have hJ : 2 ≤ J := by exact Nat.le_self_pow (Nat.succ_ne_zero j) 2
  have hcard :=
    (Nat.cast_le (α := ℝ)).mpr
      (DirichletLFunction.LogFreeDensity.card_level_ledger_le (T := T) (J := J) (σ₀ := τ) (σ := σ)
        hn hnR)
  refine hcard.trans ((h J hJ σ hσ hσ').trans_eq ?_)
  have hn₀ : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have he : Real.log n * (A * (1 - σ)) = A * Real.log n * (1 - σ) := by ring
  rw [Real.mul_rpow hn₀.le (Nat.cast_nonneg J), Real.rpow_def_of_pos hn₀, he, ← mul_assoc]

/-- To control dyadic tests inside a ledger of height T, the fixed-level
rectangle estimates are only needed through T. The test above T already
contains every ordinate in the ledger. -/
theorem dyadic_of_bounded_rectangle {τ A C : ℝ} {R T n : ℕ} (hA : 0 ≤ A) (hC : 0 ≤ C) (hn : 0 < n)
    (hnR : n ≤ R) (hT : 2 ≤ T)
    (h :
      ∀ J : ℕ,
        2 ≤ J →
          J ≤ T →
          ∀ σ : ℝ,
            τ ≤ σ →
              σ ≤ 1 →
              (((DirichletLFunction.LogFreeDensity.occurrenceLedger n σ J).filter
                      (fun o ↦ o.1.val + 1 ∣ n)).card :
                  ℝ) ≤
                C * ((n : ℝ) * J) ^ (A * (1 - σ))) :
    LevelDyadicBound τ A C R T n := by
  dsimp only [LevelDyadicBound]
  intro σ hσ hσ' j
  let J : ℕ := 2 ^ (j + 1)
  let U := min J T
  have hJ : 2 ≤ J := Nat.le_self_pow (Nat.succ_ne_zero j) 2
  have hU : 2 ≤ U := le_min hJ hT
  let S :=
    (DirichletLFunction.LogFreeDensity.occurrenceLedger R τ T).filter (fun o ↦ o.1.val + 1 ∣ n)
  let H := fun v : ℕ ↦
    (S.filter (fun o ↦ σ ≤ (DirichletLFunction.LogFreeDensity.occurrenceValue o).re)).filter
      (fun o ↦ |(DirichletLFunction.LogFreeDensity.occurrenceValue o).im| ≤ (v : ℝ))
  have hsub : H J ⊆ H U := by
    intro o ho
    obtain ⟨hm, hj⟩ := Finset.mem_filter.mp ho
    have hmem := (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).1
    have ht := DirichletLFunction.LogFreeDensity.occurrence_height_le hmem
    refine Finset.mem_filter.mpr ⟨hm, ?_⟩
    simpa only [U, Nat.cast_min] using le_min hj ht
  have hcount :=
    (Nat.cast_le (α := ℝ)).mpr
      (DirichletLFunction.LogFreeDensity.card_level_ledger_le (T := T) (J := U) (σ₀ := τ) (σ := σ)
        hn hnR)
  have hcard :
    ((H J).card : ℝ) ≤
      (((DirichletLFunction.LogFreeDensity.occurrenceLedger n σ U).filter
            (fun o ↦ o.1.val + 1 ∣ n)).card :
        ℝ) :=
    (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans hcount
  change ((H J).card : ℝ) ≤ _
  refine hcard.trans ((h U hU (min_le_right _ _) σ hσ hσ').trans ?_)
  have hn₀ : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have he : Real.log n * (A * (1 - σ)) = A * Real.log n * (1 - σ) := by ring
  have hpow : ((n : ℝ) * U) ^ (A * (1 - σ)) ≤ ((n : ℝ) * J) ^ (A * (1 - σ)) :=
    Real.rpow_le_rpow (mul_nonneg hn₀.le (Nat.cast_nonneg U))
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (min_le_left _ _)) hn₀.le)
      (mul_nonneg hA (sub_nonneg.mpr hσ'))
  refine (mul_le_mul_of_nonneg_left hpow hC).trans_eq ?_
  rw [Real.mul_rpow hn₀.le (Nat.cast_nonneg J), Real.rpow_def_of_pos hn₀, he, ← mul_assoc]

/-- A single local dyadic count suffices for each progression in the common window. -/
theorem eventually_theta_of_local_density {C θ τ A d : ℝ} (hC : 0 ≤ C) (hθ : 0 ≤ θ)
    (hhalf : 1 / 2 ≤ τ) (hm : θ + τ < 1) (hA : 0 ≤ A) (hd : 0 < d) (hsave : A * θ ≤ 1 - d)
    (hs : A * (1 - τ) < 1) :
    ∃ B : ℕ,
      ∀ᶠ X : ℝ in Filter.atTop,
        ∃ E : Finset ℕ,
          E.card ≤ B ∧
            (∀ e ∈ E, 1 < e) ∧
            (∀ e ∈ E, ¬e ∣ 4) ∧
            ∀ x : ℝ,
              X ^ (1 - θ) ≤ x →
                x ≤ X →
                ∀ n a : ℕ,
                  0 < n →
                    (n : ℝ) * X ^ (1 - θ) ≤ x →
                    (∀ e ∈ E, ¬e ∣ n) →
                    a.Coprime n →
                    LevelDyadicBound τ A C ⌈X⌉₊ (⌈x⌉₊ + 2) n →
                    x / (2 * (n.totient : ℝ)) ≤ thetaInProgressionReal x n a := by
  obtain ⟨b, hb, H, hH, Y, hY, hf⟩ :=
    DirichletLFunction.LogFreeDensity.halfFamily_small_of_density (κ := 4) (k := 2)
      (by norm_num only : (0 : ℝ) < 1 / 120) (by norm_num only) hC hθ hhalf hm hA hd hsave hs
  have he := DirichletLFunction.LogFreeDensity.eventually_exceptional_height_data hb H 4 (by decide)
  obtain ⟨R₀, hR₀⟩ := Filter.eventually_atTop.mp (hf.and he)
  have hθ' : θ < 1 / 2 := by linarith only [hm, hhalf]
  obtain ⟨V, hV⟩ := Filter.eventually_atTop.mp (eventually_theta_of_half_error hθ')
  let D := DirichletLFunction.LogFreeDensity.familyDensityExponent
  let K := DirichletLFunction.LogFreeDensity.familyDensityCoeff
  refine ⟨⌈K * Real.exp (D * b)⌉₊, ?_⟩
  have hβ : (0 : ℝ) < 1 - θ := by linarith only [hθ']
  have hpow := (tendsto_rpow_atTop hβ).eventually_ge_atTop (max Y V)
  filter_upwards [hpow, Filter.eventually_ge_atTop (max (R₀ : ℝ) 3)] with X hX hX'
  let R := ⌈X⌉₊
  have hXR : X ≤ (R : ℝ) := Nat.le_ceil X
  have hR : R₀ ≤ R := by exact_mod_cast (le_max_left (R₀ : ℝ) 3 |>.trans (hX'.trans hXR))
  obtain ⟨hf, he⟩ := hR₀ R hR
  have hX₃ : 3 ≤ X := (le_max_right _ _).trans hX'
  have hX₀ : 0 < X := by linarith only [hX₃]
  have hX₁ : 1 ≤ X := by linarith only [hX₃]
  let E := DirichletLFunction.LogFreeDensity.exceptionalConductorsAtHeight R H (1 - b / Real.log R)
  refine ⟨E, he.1, he.2.1, he.2.2, ?_⟩
  intro x hxl hxu n a hn hprod hav ha hcount
  let : NeZero n := ⟨hn.ne'⟩
  have hxY : Y ≤ x := ((le_max_left _ _).trans hX).trans hxl
  have hxV : V ≤ x := ((le_max_right _ _).trans hX).trans hxl
  have hx₀ : 0 < x := by linarith only [hY, hxY]
  have hxpow : (n : ℝ) ≤ x ^ θ := by
    have hp := Real.rpow_le_rpow hx₀.le hxu hβ.le
    apply (le_of_mul_le_mul_right ?_ (Real.rpow_pos_of_pos hx₀ (1 - θ)))
    calc
      (n : ℝ) * x ^ (1 - θ : ℝ) ≤ (n : ℝ) * X ^ (1 - θ : ℝ) :=
        mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg n)
      _ ≤ x := hprod
      _ = x ^ θ * x ^ (1 - θ : ℝ) := by
        rw [← Real.rpow_add hx₀, show (θ + (1 - θ) : ℝ) = 1 by ring, Real.rpow_one]
  have hnR : n ≤ R := by
    have hnx :=
      hxpow.trans
        ((Real.rpow_le_rpow_of_exponent_le (by linarith only [hY, hxY] : 1 ≤ x)
              (by linarith only [hθ'] : θ ≤ 1)).trans_eq
          (Real.rpow_one x))
    exact_mod_cast hnx.trans (hxu.trans hXR)
  have hRx : x + 3 ≤ (R : ℝ) ^ (2 : ℝ) := by
    rw [Real.rpow_two]
    exact
      (show x + 3 ≤ X ^ 2 by nlinarith only [hxu, hX₃, sq_nonneg (X - 3)]).trans
        ((sq_le_sq₀ hX₀.le (Nat.cast_nonneg R)).mpr hXR)
  have hscale : Real.log R ≤ 4 * Real.log x := by
    have hRc : (R : ℝ) ≤ 2 * X := by linarith only [Nat.ceil_lt_add_one hX₀.le, hX₁]
    have h₁ := Real.log_le_log (hX₀.trans_le hXR) hRc
    rw [Real.log_mul (by norm_num only) (ne_of_gt hX₀)] at h₁
    have h₂ := Real.log_le_log (Real.rpow_pos_of_pos hX₀ (1 - θ)) hxl
    rw [Real.log_rpow hX₀] at h₂
    have h₃ := Real.log_le_log (by norm_num only : (0 : ℝ) < 2) (by linarith only [hX₃] : 2 ≤ X)
    nlinarith only [h₁, h₂, h₃, mul_nonneg (sub_nonneg.mpr hθ'.le) (Real.log_nonneg hX₁)]
  classical
  have hhalf :=
    hf x hxY hRx hscale n hnR hxpow hav hcount
      ((Finset.univ : Finset (DirichletCharacter ℂ n)).erase 1)
      (fun χ hχ ↦ (Finset.mem_erase.mp hχ).1)
  exact hV x hxV n a ha hxpow (by simpa only [one_div_mul_eq_div] using hhalf)

/-- A fixed-level dyadic density estimate above a common split gives the full
coupled theta window at exponent θ, with a uniformly bounded exceptional set. -/
theorem eventually_theta_window_of_density {C θ τ A d : ℝ} (hC : 0 ≤ C) (hθ : 0 ≤ θ)
    (hhalf : 1 / 2 ≤ τ) (hm : θ + τ < 1) (hA : 0 ≤ A) (hd : 0 < d) (hsave : A * θ ≤ 1 - d)
    (hs : A * (1 - τ) < 1) (hcount : LevelDensityAt τ A C) :
    ∃ B : ℕ,
      ∀ᶠ X : ℝ in Filter.atTop,
        ∃ E : Finset ℕ,
          E.card ≤ B ∧ (∀ e ∈ E, 1 < e) ∧ (∀ e ∈ E, ¬e ∣ 4) ∧ ThetaOutsideWindow θ X E := by
  obtain ⟨B, hb⟩ := eventually_theta_of_local_density hC hθ hhalf hm hA hd hsave hs
  refine ⟨B, ?_⟩
  filter_upwards [hb, Filter.eventually_ge_atTop (1 : ℝ)] with X hX hX₁
  obtain ⟨E, hE, he, he4, hw⟩ := hX
  refine ⟨E, hE, he, he4, ?_⟩
  intro x hxl hxu n a hn hp hav ha
  have hu := Real.one_le_rpow hX₁ (show 0 ≤ 1 - θ by linarith only [hm, hhalf])
  have hnX := (le_mul_of_one_le_right (Nat.cast_nonneg n) hu).trans (hp.trans hxu)
  exact hw x hxl hxu n a hn hp hav ha (hcount _ _ n hn (Nat.cast_le.mp (hnX.trans (Nat.le_ceil X))))

/-- The level density input gives a common bounded exceptional set for the
whole `83/200` distribution window. Round the ambient scale up once and use
the single-argument half-scale estimate at every point of the window. -/
theorem eventually_theta_window_231 {C : ℝ} (hC : 0 ≤ C) (hd : LevelDensity231 C) :
    ∃ B : ℕ,
      ∀ᶠ X : ℝ in Filter.atTop,
        ∃ E : Finset ℕ,
          E.card ≤ B ∧
            (∀ e ∈ E, 1 < e) ∧ (∀ e ∈ E, ¬e ∣ 4) ∧ ThetaOutsideWindow (83 / 200) X E := by
  exact
    eventually_theta_window_of_density (d := 3 / 1000) hC (by norm_num only)
      DirichletLFunction.LogFreeDensity.level_strip_split_231.1
      DirichletLFunction.LogFreeDensity.level_strip_split_231.2.1 (by norm_num only)
      (by norm_num only) (by norm_num only)
      DirichletLFunction.LogFreeDensity.level_strip_split_231.2.2 hd

/-- A residual divisor-ledger weight at most x/5760 suffices for the progression
theta lower bound at level exponent 83/200. The half-scale scalar error uses the
other half of the x/120 budget, uniformly in the reduced residue class. -/
theorem theta_of_divisor_remainder {τ β b k : ℝ} (hlo : 73 / 125 ≤ τ) (hτ : τ < 117 / 200)
    (hβ : β < 11829397 / 20000000) (hb : 0 < b) :
    ∃ H : ℕ,
      0 < H ∧
        ∃ X : ℝ,
          8 ≤ X ∧
            ∀ᶠ R : ℕ in Filter.atTop,
              ∀ x : ℝ,
                X ≤ x →
                  x + 3 ≤ (R : ℝ) ^ k →
                    ∀ (n : ℕ) [NeZero n],
                      n ≤ R →
                        (n : ℝ) ≤ x ^ (83 / 200 : ℝ) →
                          (∀
                              e ∈
                                DirichletLFunction.LogFreeDensity.exceptionalConductorsAtHeight R H
                                  (1 - b / Real.log R),
                              ¬e ∣ n) →
                            let S :=
                              (DirichletLFunction.LogFreeDensity.occurrenceLedger R τ
                                    (⌈x⌉₊ + 2)).filter
                                (fun o ↦ o.1.val + 1 ∣ n)
                            let v := @DirichletLFunction.LogFreeDensity.occurrenceValue R
                            (∑
                                  o ∈
                                    S.filter
                                      (fun o ↦
                                        (v o).re < 1 - b / Real.log R ∧
                                          (β < (v o).re ∨ H < |(v o).im|)),
                                  x ^ (v o).re / ‖v o‖) ≤
                                x / 5760 →
                              ∀ a : ℕ,
                                a.Coprime n →
                                  x / (2 * (n.totient : ℝ)) ≤ thetaInProgressionReal x n a := by
  classical
  obtain ⟨H, hH, Y, hY, hu⟩ :=
    DirichletLFunction.LogFreeDensity.halfFamily_divisor_remainder (k := k) hlo hτ hβ hb
      (by norm_num only : (0 : ℝ) < 1 / 240)
  obtain ⟨V, hV⟩ := Filter.eventually_atTop.mp eventually_theta_of_half_error_231
  refine ⟨H, hH, max Y V, hY.trans (le_max_left _ _), ?_⟩
  filter_upwards [hu] with R hR
  intro x hx hr n _ hn hm hav S v hrem a ha
  apply hV x ((le_max_right Y V).trans hx) n a ha hm
  have h :=
    hR x ((le_max_left Y V).trans hx) hr n hn hm hav
      ((Finset.univ : Finset (DirichletCharacter ℂ n)).erase 1)
      (fun χ hχ ↦ (Finset.mem_erase.mp hχ).1)
  dsimp only [S, v] at hrem
  dsimp only at h
  linarith only [h, hrem]

/-- The residual zero-weight input on a coupled cutoff window. At each admissible
argument and modulus avoiding the height-H exceptional set, the remaining occurrence
weights have sum at most x/5760. The ambient conductor cutoff is rounded up once. -/
def DivisorRemainderWindow (τ β b : ℝ) (H : ℕ) (X : ℝ) : Prop :=
  let R := ⌈X⌉₊
  let E := DirichletLFunction.LogFreeDensity.exceptionalConductorsAtHeight R H (1 - b / Real.log R)
  ∀ (x : ℝ),
    X ^ (1 - 83 / 200 : ℝ) ≤ x →
      x ≤ X →
        ∀ n : ℕ,
          0 < n →
            (n : ℝ) * X ^ (1 - 83 / 200 : ℝ) ≤ x →
              (∀ e ∈ E, ¬e ∣ n) →
                let S :=
                  (DirichletLFunction.LogFreeDensity.occurrenceLedger R τ (⌈x⌉₊ + 2)).filter
                    (fun o ↦ o.1.val + 1 ∣ n)
                let v := @DirichletLFunction.LogFreeDensity.occurrenceValue R
                (∑
                    o ∈
                      S.filter
                        (fun o ↦ (v o).re < 1 - b / Real.log R ∧ (β < (v o).re ∨ H < |(v o).im|)),
                    x ^ (v o).re / ‖v o‖) ≤
                  x / 5760

/-- At fixed strip edges and near-one parameter, one exceptional height and cardinality
bound suffice for every large window satisfying the residual zero-weight estimate. -/
theorem theta_window_of_divisor_remainder {τ β b : ℝ} (hlo : 73 / 125 ≤ τ) (hτ : τ < 117 / 200)
    (hβ : β < 11829397 / 20000000) (hb : 0 < b) :
    ∃ H B : ℕ,
      0 < H ∧
        ∀ᶠ X : ℝ in Filter.atTop,
          DivisorRemainderWindow τ β b H X →
            ∃ E : Finset ℕ,
              E.card ≤ B ∧
                (∀ e ∈ E, 1 < e) ∧ (∀ e ∈ E, ¬e ∣ 4) ∧ ThetaOutsideWindow (83 / 200) X E := by
  obtain ⟨H, hH, Y, hY, hf⟩ := theta_of_divisor_remainder (k := 2) hlo hτ hβ hb
  have he := DirichletLFunction.LogFreeDensity.eventually_exceptional_height_data hb H 4 (by decide)
  obtain ⟨R₀, hR₀⟩ := Filter.eventually_atTop.mp (hf.and he)
  let A := DirichletLFunction.LogFreeDensity.familyDensityExponent
  let K := DirichletLFunction.LogFreeDensity.familyDensityCoeff
  refine ⟨H, ⌈K * Real.exp (A * b)⌉₊, hH, ?_⟩
  have hpowpos : (0 : ℝ) < 1 - 83 / 200 := by norm_num only
  have hpow := (tendsto_rpow_atTop hpowpos).eventually_ge_atTop Y
  filter_upwards [hpow, Filter.eventually_ge_atTop (max (R₀ : ℝ) 3)] with X hX hX'
  intro hrem
  let R := ⌈X⌉₊
  have hXR : X ≤ (R : ℝ) := Nat.le_ceil X
  have hR : R₀ ≤ R := by exact_mod_cast (le_max_left (R₀ : ℝ) 3 |>.trans (hX'.trans hXR))
  obtain ⟨hf, he⟩ := hR₀ R hR
  have hX₃ : 3 ≤ X := (le_max_right _ _).trans hX'
  have hX₀ : 0 < X := by linarith only [hX₃]
  let E := DirichletLFunction.LogFreeDensity.exceptionalConductorsAtHeight R H (1 - b / Real.log R)
  refine ⟨E, he.1, he.2.1, he.2.2, ?_⟩
  intro x hxl hxu n a hn hprod hav ha
  let : NeZero n := ⟨hn.ne'⟩
  have hxY : Y ≤ x := hX.trans hxl
  have hx₀ : 0 < x := by linarith only [hY, hxY]
  have hxpow : (n : ℝ) ≤ x ^ (83 / 200 : ℝ) := by
    have hp := Real.rpow_le_rpow hx₀.le hxu hpowpos.le
    apply (le_of_mul_le_mul_right ?_ (Real.rpow_pos_of_pos hx₀ (1 - 83 / 200)))
    calc
      (n : ℝ) * x ^ (1 - 83 / 200 : ℝ) ≤ (n : ℝ) * X ^ (1 - 83 / 200 : ℝ) :=
        mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg n)
      _ ≤ x := hprod
      _ = x ^ (83 / 200 : ℝ) * x ^ (1 - 83 / 200 : ℝ) := by
        rw [← Real.rpow_add hx₀, show (83 / 200 + (1 - 83 / 200) : ℝ) = 1 by ring, Real.rpow_one]
  have hnR : n ≤ R := by
    have hnx :=
      hxpow.trans
        ((Real.rpow_le_rpow_of_exponent_le (by linarith only [hY, hxY] : 1 ≤ x)
              (by norm_num only : (83 / 200 : ℝ) ≤ 1)).trans_eq
          (Real.rpow_one x))
    exact_mod_cast hnx.trans (hxu.trans hXR)
  have hRx : x + 3 ≤ (R : ℝ) ^ (2 : ℝ) := by
    rw [Real.rpow_two]
    exact
      (show x + 3 ≤ X ^ 2 by nlinarith only [hxu, hX₃, sq_nonneg (X - 3)]).trans
        ((sq_le_sq₀ hX₀.le (Nat.cast_nonneg R)).mpr hXR)
  exact hf x hxY hRx n hnR hxpow hav (hrem x hxl hxu n hn hprod hav) a ha

/-- Enlarging the exceptional height preserves the window estimate. Every previously
excluded conductor is still excluded, and only nonnegative summands are removed. -/
theorem divisor_remainder_height_mono {τ β b X : ℝ} {H J : ℕ} (hb : 0 ≤ b) (hX : 1 ≤ X)
    (hHJ : H ≤ J) (h : DivisorRemainderWindow τ β b H X) : DivisorRemainderWindow τ β b J X := by
  let R := ⌈X⌉₊
  have hR : 1 ≤ (R : ℝ) := hX.trans (Nat.le_ceil X)
  have hσ : 1 - b / Real.log R ≤ 1 := sub_le_self _ (div_nonneg hb (Real.log_nonneg hR))
  intro x hxl hxu n hn hprod hav
  have havH (e)
    (he :
      e ∈
        DirichletLFunction.LogFreeDensity.exceptionalConductorsAtHeight R H (1 - b / Real.log R)) :
    ¬e ∣ n := by
    obtain ⟨q, χ, ρ, rfl, hne, hp, hz, hr, ht⟩ :=
      DirichletLFunction.LogFreeDensity.exceptional_at_height_zero hσ he
    exact
      hav _
        (DirichletLFunction.LogFreeDensity.mem_exceptional_at_height hp hne hz hr
          (ht.trans (Nat.cast_le.mpr hHJ)))
  apply le_trans _ (h x hxl hxu n hn hprod havH)
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro o ho
    obtain ⟨hs, hr, ht⟩ := Finset.mem_filter.mp ho
    exact Finset.mem_filter.mpr ⟨hs, hr, ht.imp_right (fun hh ↦ (Nat.cast_le.mpr hHJ).trans_lt hh)⟩
  · intro o _ _
    exact
      div_nonneg (Real.rpow_nonneg ((Real.rpow_nonneg (zero_le_one.trans hX) _).trans hxl) _)
        (norm_nonneg _)

/-- The eventual window condition for every positive natural height is equivalent
to its single height-one instance, with a possibly height-dependent starting scale. -/
theorem divisor_remainder_all_heights_iff {τ β b : ℝ} (hb : 0 ≤ b) :
    (∀ H : ℕ, 0 < H → ∀ᶠ X : ℝ in Filter.atTop, DivisorRemainderWindow τ β b H X) ↔
      ∀ᶠ X : ℝ in Filter.atTop, DivisorRemainderWindow τ β b 1 X := by
  refine ⟨fun h ↦ h 1 Nat.zero_lt_one, ?_⟩
  intro h H hH
  filter_upwards [h, Filter.eventually_ge_atTop (1 : ℝ)] with X hw hX
  exact divisor_remainder_height_mono hb hX hH hw

/-- For sufficiently large scales, controlling only the intersection of the two residual
packets by x/D for D greater than 5760 gives the theta bound outside the exceptional conductors. -/
theorem theta_of_log_height_remainder {τ β b k : ℝ} (hlo : 73 / 125 ≤ τ) (hτ : τ < 117 / 200)
    (hβ : β < 11829397 / 20000000) (hb : 0 < b) (D : ℝ := 11520) (hD : 5760 < D := by norm_num only)
    (γ : ℝ := 11824397 / 20000000) (hγ : γ < 11833547 / 20000000 := by norm_num only)
    (δ : ℝ := 1 / 1000) (hδ : 0 < δ := by norm_num only) :
    ∃ H : ℕ,
      0 < H ∧
        ∃ X : ℝ,
          8 ≤ X ∧
            ∀ᶠ R : ℕ in Filter.atTop,
              ∀ x : ℝ,
                X ≤ x →
                  x + 3 ≤ (R : ℝ) ^ k →
                    ∀ (n : ℕ) [NeZero n],
                      n ≤ R →
                        (n : ℝ) ≤ x ^ (83 / 200 : ℝ) →
                          (∀
                              e ∈
                                DirichletLFunction.LogFreeDensity.exceptionalConductorsAtHeight R H
                                  (1 - b / Real.log R),
                              ¬e ∣ n) →
                            let S :=
                              (DirichletLFunction.LogFreeDensity.occurrenceLedger R τ
                                    (⌈x⌉₊ + 2)).filter
                                (fun o ↦ o.1.val + 1 ∣ n)
                            let v := @DirichletLFunction.LogFreeDensity.occurrenceValue R
                            (∑
                                  o ∈
                                    S.filter
                                      (fun o ↦
                                        (v o).re < 1 - b / Real.log R ∧
                                          (β < (v o).re ∨ H < |(v o).im|) ∧
                                          ¬DirichletLFunction.LogFreeDensity.inConductorEdge x δ o ∧
                                          1 - δ <
                                            Real.log (o.1.val + 1 : ℕ) / Real.log x + (v o).re ∧
                                          (γ < (v o).re ∨
                                            DirichletLFunction.LogFreeDensity.initialPacketHeight
                                                (o.1.val + 1) <
                                              (⌈|(v o).im|⌉₊ : ℝ) + 1 / 4)),
                                  x ^ (v o).re / ‖v o‖) ≤
                                x / D →
                              ∀ a : ℕ,
                                a.Coprime n →
                                  x / (2 * (n.totient : ℝ)) ≤ thetaInProgressionReal x n a := by
  classical
  obtain ⟨H, hH, Y, hY, hf⟩ := theta_of_divisor_remainder (k := k) hlo hτ hβ hb
  obtain ⟨V, hV⟩ :=
    Filter.eventually_atTop.mp
      (DirichletLFunction.LogFreeDensity.conductor_edge_remainder
        (sub_pos.mpr (one_div_lt_one_div_of_lt (by norm_num only : (0 : ℝ) < 5760) hD)) γ hγ δ hδ)
  refine ⟨H, hH, max Y V, hY.trans (le_max_left _ _), ?_⟩
  filter_upwards [hf] with R hR
  intro x hx hr n _ hn hm hav S v hrest
  apply hR x ((le_max_left Y V).trans hx) hr n hn hm hav
  let p (o : DirichletLFunction.LogFreeDensity.FamilyZeroOccurrence R) :=
    (v o).re < 1 - b / Real.log R ∧ (β < (v o).re ∨ H < |(v o).im|)
  have hs := Finset.filter_subset p S
  have hsub := hs.trans (Finset.filter_subset _ _)
  have h :=
    hV x ((le_max_right Y V).trans hx) (S.filter p) (Nat.pos_of_ne_zero (NeZero.ne n)) hsub
      (fun o ho ↦ (Finset.mem_filter.mp (hs ho)).2) hm
      (fun o ho ↦
        hlo.trans
          (DirichletLFunction.LogFreeDensity.occurrence_re_ge (by linarith only [hτ]) (hsub ho)))
  dsimp only at *
  simp only [S, p, v, Finset.filter_filter, and_assoc] at h hrest ⊢
  exact (h.trans (add_le_add_right hrest _)).trans_eq (by ring)

/-- The window bounds the residual weight after removing small conductors and the mixed height
rectangles by x/D, uniformly in the admissible scales and levels. -/
def LogHeightRemainderWindow (τ β b : ℝ) (H : ℕ) (X : ℝ) (D : ℝ := 11520)
    (γ : ℝ := 11824397 / 20000000) (δ : ℝ := 1 / 1000) : Prop :=
  let R := ⌈X⌉₊
  let E := DirichletLFunction.LogFreeDensity.exceptionalConductorsAtHeight R H (1 - b / Real.log R)
  ∀ (x : ℝ),
    X ^ (1 - 83 / 200 : ℝ) ≤ x →
      x ≤ X →
        ∀ n : ℕ,
          0 < n →
            (n : ℝ) * X ^ (1 - 83 / 200 : ℝ) ≤ x →
              (∀ e ∈ E, ¬e ∣ n) →
                let S :=
                  (DirichletLFunction.LogFreeDensity.occurrenceLedger R τ (⌈x⌉₊ + 2)).filter
                    (fun o ↦ o.1.val + 1 ∣ n)
                let v := @DirichletLFunction.LogFreeDensity.occurrenceValue R
                (∑
                    o ∈
                      S.filter
                        (fun o ↦
                          (v o).re < 1 - b / Real.log R ∧
                            (β < (v o).re ∨ H < |(v o).im|) ∧
                            ¬DirichletLFunction.LogFreeDensity.inConductorEdge x δ o ∧
                            1 - δ < Real.log (o.1.val + 1 : ℕ) / Real.log x + (v o).re ∧
                            (γ < (v o).re ∨
                              DirichletLFunction.LogFreeDensity.initialPacketHeight (o.1.val + 1) <
                                  (⌈|(v o).im|⌉₊ : ℝ) + 1 / 4 ∧
                                (117 / 200 < (v o).re ∨
                                  ((o.1.val + 1 : ℕ) : ℝ) ^ (1 / 2000 : ℝ) <
                                    (⌈|(v o).im|⌉₊ : ℝ) + 1 / 4))),
                    x ^ (v o).re / ‖v o‖) ≤
                  x / D

/-- At large scales the smaller residual packet supplies the full divisor remainder
window. The discarded strip uses the positive difference between x/5760 and x/D. -/
theorem divisor_window_of_log_height {τ β b : ℝ} (hlo : 73 / 125 ≤ τ) (hτ : τ ≤ 1) (H : ℕ)
    (D : ℝ := 11520) (hD : 5760 < D := by norm_num only) (γ : ℝ := 11824397 / 20000000)
    (hγ : γ < 11833547 / 20000000 := by norm_num only) (δ : ℝ := 1 / 1000)
    (hδ : 0 < δ := by norm_num only) :
    ∀ᶠ X : ℝ in Filter.atTop,
      LogHeightRemainderWindow τ β b H X D γ δ → DivisorRemainderWindow τ β b H X := by
  classical
  obtain ⟨Y, hY⟩ :=
    Filter.eventually_atTop.mp
      (DirichletLFunction.LogFreeDensity.mixed_conductor_edge_remainder
        (sub_pos.mpr (one_div_lt_one_div_of_lt (by norm_num only : (0 : ℝ) < 5760) hD)) γ hγ δ hδ)
  have hp : (0 : ℝ) < 1 - 83 / 200 := by norm_num only
  filter_upwards [(tendsto_rpow_atTop hp).eventually_ge_atTop (max Y 1)] with X hX
  intro hlog x hxl hxu n hn hprod hav
  have hx := (le_max_right Y 1).trans (hX.trans hxl)
  have hx' := zero_lt_one.trans_le hx
  have hm : (n : ℝ) ≤ x ^ (83 / 200 : ℝ) := by
    apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hx' (1 - 83 / 200))
    calc
      _ ≤ (n : ℝ) * X ^ (1 - 83 / 200 : ℝ) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx'.le hxu hp.le) (Nat.cast_nonneg n)
      _ ≤ x := hprod
      _ = _ := by
        rw [← Real.rpow_add hx', show (83 / 200 + (1 - 83 / 200) : ℝ) = 1 by ring, Real.rpow_one]
  have hrest := hlog x hxl hxu n hn hprod hav
  let R := ⌈X⌉₊
  let v := @DirichletLFunction.LogFreeDensity.occurrenceValue R
  let S :=
    (DirichletLFunction.LogFreeDensity.occurrenceLedger R τ (⌈x⌉₊ + 2)).filter
      (fun o ↦ o.1.val + 1 ∣ n)
  let p (o : DirichletLFunction.LogFreeDensity.FamilyZeroOccurrence R) :=
    (v o).re < 1 - b / Real.log R ∧ (β < (v o).re ∨ H < |(v o).im|)
  have hs := Finset.filter_subset p S
  have hsub := hs.trans (Finset.filter_subset _ _)
  have h :=
    hY x ((le_max_left Y 1).trans (hX.trans hxl)) (S.filter p) hn hsub
      (fun o ho ↦ (Finset.mem_filter.mp (hs ho)).2) hm
      (fun o ho ↦ hlo.trans (DirichletLFunction.LogFreeDensity.occurrence_re_ge hτ (hsub ho)))
  dsimp only at hrest ⊢
  simp only [S, p, v, R, Finset.filter_filter, and_assoc] at h hrest ⊢
  exact (h.trans (add_le_add_right hrest _)).trans_eq (by ring)

end PseudoPrime.AnalyticNumberTheory.AGP
