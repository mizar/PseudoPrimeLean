/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterPowerNumerics656
import all PseudoPrime.PrimeTestBounds.MillerRabin.QuarterPowerNumerics656
import all PseudoPrime.PrimeTestBounds.MillerRabin.QuarterPowerSupport656
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Nodup
import PseudoPrime.Analysis.ExpTaylorCap16
import PseudoPrime.Analysis.LogTaylorInteger
import PseudoPrime.PrimeTestBounds.MillerRabin.TablePrime

/-! # Transfer of certified prime-power rows from radius 322 -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- A scaled Taylor check at a nonnegative argument bounds its negative exponential.
Cast the rational cap before applying the real Taylor estimate. This serves both the
original row and the common shift. -/
private theorem power_exp_lower {z e : ℕ} (ht : (z : ℚ) / 1000000000 / 17 ≤ 1 / 2)
    (he : e * Analysis.expTaylorNumerator 1000000000 z ≤ (16 : ℕ).factorial * 1000000000 ^ 17) :
    (e : ℝ) / 1000000000 ≤ Real.exp (-((z : ℝ) / 1000000000)) := by
  have h := (Analysis.expTaylor_check_iff (G := 1000000000) (by decide) _ _).mp he
  have h' := (Rat.cast_le (K := ℝ)).mpr h
  simp only [Rat.cast_mul, Rat.cast_add, Rat.cast_div, Rat.cast_pow, Rat.cast_sum, Rat.cast_natCast,
    Rat.cast_one, Rat.cast_ofNat, Nat.cast_ofNat] at h'
  have ht' := (Rat.cast_le (K := ℝ)).mpr ht
  simp only [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat, Rat.cast_one] at ht'
  exact exp_neg_taylor_lower (div_nonneg (Nat.cast_nonneg _) (by norm_num only)) ht' h'

/-- Check the logarithm interval and the Taylor cap once for an endpoint.
The rounded shift uses only the difference of the two rational log inputs. -/
private theorem check_power_shift {r d f : ℕ} (lo hi : ℚ) (hr : 0 < r)
    (hlog : Analysis.rationalLogIntervalCheck r 8 27 lo hi = true)
    (hd : (d : ℚ) / 1000000000 ≤ 11 / 5 * (lo - 5774551543 / 1000000000))
    (ht : (d : ℚ) / 1000000000 / 17 ≤ 1 / 2)
    (he : f * Analysis.expTaylorNumerator 1000000000 d ≤ (16 : ℕ).factorial * 1000000000 ^ 17) :
    PowerShift r d f := by
  have hL := (Analysis.rationalLogIntervalCheck_sound hlog).1
  simp only [Rat.cast_natCast] at hL
  have hd' := (Rat.cast_le (K := ℝ)).mpr hd
  simp only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_natCast, Rat.cast_mul, Rat.cast_sub] at hd'
  exact
    ⟨Nat.cast_pos.mpr hr,
      hd'.trans (mul_le_mul_of_nonneg_left (sub_le_sub hL le_rfl) (by norm_num only)),
      power_exp_lower ht he⟩

/-- Integer credit in units of 10⁻¹¹ for the row shifted by d with decay factor f.
Only the final quotient is rounded, after applying the shift. -/
private def shiftedCredit (d f : ℕ) (a : PowerRow) : ℕ :=
  4000 * 100000000000 * a.logLo * (a.argLo + d) ^ 5 * a.expLo * f /
    (120 * a.rootHi * 1000000000 ^ 8)

/-- Clear the positive root denominator in the rounded credit.
Natural division gives the required one-sided bound for the shifted profile. -/
private theorem shifted_credit_le (a : PowerRow) (d f : ℕ) (hs : 0 < (a.rootHi : ℝ)) :
    (shiftedCredit d f a : ℝ) / 100000000000 ≤
      4 * ((a.logLo / 1000000000 : ℝ) / (a.rootHi / 1000)) *
        (((a.argLo + d : ℝ) / 1000000000) ^ 5 * ((a.expLo / 1000000000) * (f / 1000000000)) /
          120) := by
  have h :
    shiftedCredit d f a * (120 * a.rootHi * 1000000000 ^ 8) ≤
      4000 * 100000000000 * a.logLo * (a.argLo + d) ^ 5 * a.expLo * f :=
    Nat.div_mul_le_self _ _
  have h' := (Nat.cast_le (α := ℝ)).mpr h
  simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_add] at h'
  rw [div_le_iff₀ (by norm_num only : (0 : ℝ) < 100000000000), ←
    mul_le_mul_iff_of_pos_right
      (show (0 : ℝ) < 120 * a.rootHi * 1000000000 ^ 8 from
        mul_pos (mul_pos (by norm_num only) hs) (by norm_num only))]
  refine h'.trans_eq ?_
  rw [div_div_eq_mul_div]
  conv_lhs => rw [← mul_one (_ * (f : ℝ)), ← div_self hs.ne']
  ring

/-- Increasing the rational argument by the common displacement preserves the
lower bound for the kernel argument. Use the prime log upper bound and the
checked log shift, without subtracting two real log lower bounds. -/
private theorem shifted_arg_le {r d f : ℕ} (h : PowerShift r d f) (a : PowerRow) (hp : a.p.Prime)
    (hu : Real.log a.p ≤ (a.logHi : ℝ) / 1000000000)
    (hz :
      (a.argLo : ℚ) / 1000000000 ≤
        11 / 10 * (21 / 8 - (a.k * (a.logHi / 1000000000) - 2 * (5774551543 / 1000000000)))) :
    ((a.argLo : ℝ) + d) / 1000000000 ≤
      11 / 10 * (21 / 8 - Real.log (((a.p ^ a.k : ℕ) : ℝ) / (r : ℝ) ^ 2)) := by
  have hz' := (Rat.cast_le (K := ℝ)).mpr hz
  simp only [Rat.cast_mul, Rat.cast_sub, Rat.cast_div, Rat.cast_ofNat, Rat.cast_natCast] at hz'
  rw [Nat.cast_pow,
    Real.log_div (pow_ne_zero _ (Nat.cast_pos.mpr hp.pos).ne') (pow_ne_zero _ h.radius.ne'),
    Real.log_pow, Real.log_pow, Nat.cast_ofNat]
  linarith only [hz', h.shift, mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg a.k)]

/-- Multiply the two independent exponential lower bounds for the row and the
displacement. The sum of the arguments is the new rational argument. -/
private theorem shifted_exp_le {r d f z e : ℕ} (h : PowerShift r d f)
    (he : (e : ℝ) / 1000000000 ≤ Real.exp (-((z : ℝ) / 1000000000))) :
    (e : ℝ) / 1000000000 * (f / 1000000000) ≤ Real.exp (-(((z : ℝ) + d) / 1000000000)) := by
  rw [add_div, neg_add, Real.exp_add]
  exact
    mul_le_mul he h.decay (div_nonneg (Nat.cast_nonneg _) (by norm_num only)) (Real.exp_pos _).le

/-- Transfer one checked row at 322 to a radius whose square does not exceed
its prime power. Reuse the prime, log, root and exponential certificates and
apply the real kernel estimate to the shifted argument. -/
private theorem shifted_row_le {r d f : ℕ} (h : PowerShift r d f) (a : PowerRow) (ha : a.Valid)
    (hcut : r ^ 2 ≤ a.p ^ a.k) :
    (shiftedCredit d f a : ℝ) / 100000000000 ≤
      4 * (quarterKernel656.summand (1 : DirichletCharacter ℂ 1) ((r : ℝ) ^ 2) (a.p ^ a.k)).re := by
  obtain ⟨hp, hk, hlog, hroot, harg, ht, he⟩ := ha
  rw [table_prime_iff] at hp
  rw [Analysis.rational_log_check_fast_eq] at hlog
  have hlogs := Analysis.rationalLogIntervalCheck_sound hlog
  simp only [Rat.cast_natCast, Rat.cast_div, Rat.cast_ofNat] at hlogs
  have hs := (Analysis.scaledRoot_check_iff (G := 1000) (by decide) _ _).mp hroot
  have hs' := (Rat.cast_le (K := ℝ)).mpr hs
  simp only [Rat.cast_natCast, Rat.cast_pow, Rat.cast_div, Nat.cast_ofNat] at hs'
  have hsqrt : Real.sqrt (a.p ^ a.k : ℕ) ≤ (a.rootHi : ℝ) / 1000 :=
    Real.sqrt_le_iff.mpr ⟨div_nonneg (Nat.cast_nonneg _) (by norm_num only), hs'⟩
  have hpos := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (pow_pos hp.pos a.k))).trans_le hsqrt
  have hrootpos := (lt_div_iff₀ (by norm_num only : (0 : ℝ) < 1000)).mp hpos
  rw [zero_mul] at hrootpos
  exact
    (shifted_credit_le a d f hrootpos).trans
      (quarter_power_row_lower_656 hp hk h.radius
        (div_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by norm_num only))
        (shifted_arg_le h a hp hlogs.2 harg) (by exact_mod_cast hcut)
        (div_nonneg (Nat.cast_nonneg _) (by norm_num only)) hlogs.1 hsqrt
        (shifted_exp_le h (power_exp_lower ht he)))

/-- At radius 322 the prime powers are strictly increasing. Check only
adjacent keys and use transitivity to exclude all repetitions, including
those across blocks. This supplies injectivity for each later cut. -/
private theorem rows322_keys_nodup : (powerRows322.map fun a ↦ a.p ^ a.k).Nodup := by
  have h : (powerRows322.map fun a ↦ a.p ^ a.k).IsChain (· < ·) := by decide +kernel
  exact (List.isChain_iff_pairwise.mp h).nodup

/-- Check the image of all rows at radius 322 on the projected keys,
so the finite-set computation never compares entire rows. -/
private theorem rows322_image :
    powerRows322.toFinset.image (fun a ↦ a.p ^ a.k) = fixedPowers656 false := by
  trans (powerRows322.map fun a ↦ a.p ^ a.k).toFinset
  · apply Finset.ext
    intro n
    simp only [Finset.mem_image, List.mem_toFinset, List.mem_map]
  · decide +kernel

/-- Both support sets contain the image at 322. The larger support at 325
also contains two powers whose credits we can omit by nonnegativity. -/
private theorem base_subset (right : Bool) : fixedPowers656 false ⊆ fixedPowers656 right := by
  cases right
  · exact Finset.Subset.refl _
  · decide +kernel

/-- Distinct keys in the list give injectivity on the corresponding set. -/
private theorem rows322_inj : Set.InjOn (fun a : PowerRow ↦ a.p ^ a.k) ↑powerRows322.toFinset := by
  intro a ha b hb he
  exact
    List.inj_on_of_nodup_map rows322_keys_nodup (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb)
      he

/-- The list sum agrees with the row set sum because no row occurs twice. -/
private theorem rows322_nodup : powerRows322.Nodup := by exact rows322_keys_nodup.of_map

/-- Integer credit of all rows with index at least b². Evaluating the list
directly avoids reconstructing a finite set for each numerical check. -/
private def shiftedTotal (d f b : ℕ) : ℕ :=
  (powerRows322.map (fun a ↦ if b ^ 2 ≤ a.p ^ a.k then shiftedCredit d f a else 0)).sum

/-- Credit for one disjoint band from b² inclusive to c² exclusive.
Only the rows in that band require the integer quotient. -/
private def shiftedBand (d f b c : ℕ) : ℕ :=
  (powerRows322.map
      (fun a ↦ if b ^ 2 ≤ a.p ^ a.k ∧ a.p ^ a.k < c ^ 2 then shiftedCredit d f a else 0)).sum

/-- Extend a checked suffix towards smaller indices by adding a disjoint band.
Every retained row contributes to exactly one of the two sums. -/
private theorem shifted_total_step {d f b c x y : ℕ} (hbc : b ≤ c) (hband : shiftedBand d f b c = x)
    (htail : shiftedTotal d f c = y) : shiftedTotal d f b = x + y := by
  rw [← hband, ← htail, shiftedTotal, shiftedBand, shiftedTotal, ←
    List.sum_toFinset _ rows322_nodup, ← List.sum_toFinset _ rows322_nodup, ←
    List.sum_toFinset _ rows322_nodup, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases hc : c ^ 2 ≤ a.p ^ a.k
  · have hb := (Nat.pow_le_pow_left hbc 2).trans hc
    rw [ite_eq_left hb, ite_eq_right (fun h ↦ (not_lt_of_ge hc) h.2), ite_eq_left hc, zero_add]
  · simp only [Nat.lt_of_not_ge hc, and_true, ite_eq_right hc, add_zero]

/-- For a verified shift, sum the retained credits over any index set containing
the selected image. Restrict the injection at 322 and use nonnegativity for
any extra indices. Only the scalar credit crosses the numerical boundary. -/
private theorem PowerShift.bound {r d f b x : ℕ} (h : PowerShift r d f) (right : Bool) (hb : r ≤ b)
    (ht : shiftedTotal d f b = x) {K : Finset ℕ}
    (hK : ∀ n ∈ fixedPowers656 right, b ^ 2 ≤ n → n ∈ K) :
    (x : ℝ) / 100000000000 ≤
      ∑ n ∈ K, 4 * (quarterKernel656.summand (1 : DirichletCharacter ℂ 1) ((r : ℝ) ^ 2) n).re := by
  let rows := powerRows322.toFinset.filter (fun a ↦ b ^ 2 ≤ a.p ^ a.k)
  have hsub : rows.image (fun a ↦ a.p ^ a.k) ⊆ K := by
    intro n hn
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨ha', hc⟩ := Finset.mem_filter.mp ha
    refine hK _ (base_subset right ?_) hc
    rw [← rows322_image]
    exact Finset.mem_image_of_mem (fun a : PowerRow ↦ a.p ^ a.k) ha'
  have hsum :=
    Finset.sum_le_sum (s := rows)
      (fun a ha ↦
        shifted_row_le h a (power_rows_valid_322 a (Finset.mem_filter.mp ha).1)
          ((Nat.pow_le_pow_left hb 2).trans (Finset.mem_filter.mp ha).2))
  have hx : (∑ a ∈ rows, shiftedCredit d f a) = x := by
    rw [← ht, shiftedTotal, ← List.sum_toFinset _ rows322_nodup]
    exact Finset.sum_filter _ _
  rw [← Finset.sum_div, ← Nat.cast_sum, hx] at hsum
  refine
    le_trans ?_
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ ↦
        mul_nonneg (by norm_num only)
          (quarterKernel656.principal_summand_re_nonneg (sq_pos_of_pos h.radius) n))
  rw [Finset.sum_image
      (fun _ ha _ ha' he ↦ rows322_inj (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp ha').1 he)]
  exact hsum

/-- At radius 325 the shift from 322 is common to the full sum and the
sum excluding 331 squared. Verify its log interval and Taylor cap once. -/
private theorem shift325 : PowerShift 325 20402001 979804711 := by
  exact
    check_power_shift (5783825180 / 1000000000) (5783825185 / 1000000000) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- At 325 the suffix beginning at 332 squared omits exactly the first row.
Its integer sum is also used for the smaller support in section 137. -/
private theorem suffix325 : shiftedTotal 20402001 979804711 332 = 13711660244 := by decide +kernel

/-- A zero shift at 322 gives the gain on [322,325] by monotonicity. -/
theorem fixed_power_gain_322_656 {r : ℝ} (hr : r ∈ Set.Icc 322 325) :
    139723189 / 1000000000 ≤ fixedPowerGain656 false r := by
  have hs : PowerShift 322 0 1000000000 :=
    check_power_shift (5774551543 / 1000000000) (5774551548 / 1000000000) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have ht : shiftedTotal 0 1000000000 322 = 13972326346 := by decide +kernel
  have h := hs.bound false (K := fixedPowers656 false) (by decide) ht (fun _ hn _ ↦ hn)
  rw [Nat.cast_ofNat, Nat.cast_ofNat] at h
  refine le_trans ?_ (fixed_power_gain_left_656 false hr)
  rw [fixedPowerGain656, Finset.mul_sum]
  exact le_trans (by norm_num only) h

/-- Add the credit for 331 squared to the suffix at 325 and extend the
lower bound to [325,328] by monotonicity. -/
theorem fixed_power_gain_325_656 {r : ℝ} (hr : r ∈ Set.Icc 325 328) :
    143458466 / 1000000000 ≤ fixedPowerGain656 true r := by
  have ht : shiftedTotal 20402001 979804711 325 = 14345854040 :=
    shifted_total_step (x := 634193796) (by decide) (by decide +kernel) suffix325
  have h := shift325.bound true (K := fixedPowers656 true) (by decide) ht (fun _ hn _ ↦ hn)
  rw [Nat.cast_ofNat, Nat.cast_ofNat] at h
  refine le_trans ?_ (fixed_power_gain_left_656 true hr)
  rw [fixedPowerGain656, Finset.mul_sum]
  exact le_trans (by norm_num only) h

end PseudoPrime.PrimeTestBounds.MillerRabin
