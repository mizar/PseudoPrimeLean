/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTest.MillerRabin.AGP.ShortIntervalProducts
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt

/-! # Resonance counts for complete pairs in the Larsen construction -/

@[expose] public section

namespace PseudoPrime.PrimeTest.MillerRabin.AGP

/-- A progression logarithm differs from its homogeneous approximation
by a nonnegative error of at most `1/Y` on the relevant parameter range. -/
private theorem progression_log_error {a h Y : ℝ} (ha : 1 ≤ a) (hY : 0 < Y) (hYh : Y ≤ h) :
    0 ≤ Real.log (a * h + 1) - (Real.log a + Real.log h) ∧
      Real.log (a * h + 1) - (Real.log a + Real.log h) ≤ Y⁻¹ := by
  have hh := hY.trans_le hYh
  have hap := zero_lt_one.trans_le ha
  have hp := mul_pos hap hh
  have hfac : a * h + 1 = (a * h) * (1 + (a * h)⁻¹) := by
    rw [mul_add, mul_one, mul_inv_cancel₀ hp.ne']
  have hle : Y ≤ a * h := by
    have h := mul_le_mul_of_nonneg_right ha hh.le
    rw [one_mul] at h
    exact hYh.trans h
  have h₀ : 0 ≤ (a * h)⁻¹ := inv_nonneg.mpr hp.le
  have h₁ : 0 < 1 + (a * h)⁻¹ := one_pos.trans_le (le_add_of_nonneg_right h₀)
  have he : Real.log (a * h + 1) - (Real.log a + Real.log h) = Real.log (1 + (a * h)⁻¹) := by
    rw [hfac, Real.log_mul hp.ne' h₁.ne', Real.log_mul hap.ne' hh.ne', add_sub_cancel_left]
  rw [he]
  exact
    ⟨Real.log_nonneg (le_add_of_nonneg_right h₀),
      (Real.log_le_sub_one_of_pos h₁).trans ((add_sub_cancel_left _ _).le.trans (inv_anti₀ hY hle))⟩

/-- The difference of two progression logarithms stays within `1/Y` of
the log ratio of their coefficients. Both individual errors are nonnegative,
so subtracting them costs only a single copy of the error radius. -/
theorem larsen_log_ratio_error {a b h Y : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hY : 0 < Y) (hYh : Y ≤ h) :
    |Real.log (a * h + 1) - Real.log (b * h + 1) - Real.log (a / b)| ≤ Y⁻¹ := by
  obtain ⟨ha₀, ha₁⟩ := progression_log_error ha hY hYh
  obtain ⟨hb₀, hb₁⟩ := progression_log_error hb hY hYh
  rw [Real.log_div (zero_lt_one.trans_le ha).ne' (zero_lt_one.trans_le hb).ne', abs_le]
  exact ⟨by linarith only [ha₀, hb₁], by linarith only [ha₁, hb₀]⟩

/-- A separation estimate for the coefficient ratio transfers to the actual
candidate pair after charging the frequency times the logarithmic error. -/
theorem larsen_separation_of_ratio {a b h Y ω α ε : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hY : 0 < Y)
    (hYh : Y ≤ h) (j : ℤ) (hsep : 2 * ε + |ω| * Y⁻¹ ≤ |ω * Real.log (a / b) - (j : ℝ) * α|) :
    2 * ε ≤ |ω * (Real.log (a * h + 1) - Real.log (b * h + 1)) - (j : ℝ) * α| := by
  let x := ω * (Real.log (a * h + 1) - Real.log (b * h + 1)) - (j : ℝ) * α
  let y := ω * Real.log (a / b) - (j : ℝ) * α
  have hd : y - x = -(ω * (Real.log (a * h + 1) - Real.log (b * h + 1) - Real.log (a / b))) := by
    dsimp only [x, y]
    ring
  have he : |y - x| ≤ |ω| * Y⁻¹ := by
    rw [hd, abs_neg, abs_mul]
    exact mul_le_mul_of_nonneg_left (larsen_log_ratio_error ha hb hY hYh) (abs_nonneg ω)
  have ht := (abs_sub_le y x 0).trans (add_le_add he le_rfl)
  rw [sub_zero, sub_zero] at ht
  change 2 * ε + |ω| * Y⁻¹ ≤ |y| at hsep
  change 2 * ε ≤ |x|
  linarith only [ht, hsep]

/-- The condition that each candidate squared is at least the largest candidate
keeps the zero multiple outside the resonance window at the lower frequency cutoff. -/
theorem larsen_zero_multiple_excluded {q q₀ : ℕ} {ω ε : ℝ} (hq : 0 < q) (h₀ : 1 < q₀)
    (hsize : q₀ ≤ q ^ 2) (hω : 2 * ε ≤ |ω| * Real.log q₀) : ε ≤ |ω * Real.log q| := by
  have hx : (0 : ℝ) < (q₀ : ℝ) := Nat.cast_pos.mpr (zero_lt_one.trans h₀)
  have hlog := Real.log_le_log hx (show (q₀ : ℝ) ≤ (q : ℝ) ^ 2 by exact_mod_cast hsize)
  rw [Real.log_pow, Nat.cast_ofNat] at hlog
  have hqlog := Real.log_nonneg (Nat.one_le_cast.mpr hq)
  have hm := mul_le_mul_of_nonneg_left hlog (abs_nonneg ω)
  rw [abs_mul, abs_of_nonneg hqlog]
  nlinarith only [hm, hω]

/-- If both endpoints resonate, subtract their two approximate multiples.
The resulting distance from an integer multiple is strictly less than twice
the radius, also when the two multiples have the same index. -/
theorem resonance_sub_lt {x y α ε : ℝ} {j k : ℤ} (hx : |x - (j : ℝ) * α| < ε)
    (hy : |y - (k : ℝ) * α| < ε) : |x - y - ((j - k : ℤ) : ℝ) * α| < 2 * ε := by
  rw [Int.cast_sub, show x - y - ((j : ℝ) - k) * α = (x - (j : ℝ) * α) - (y - (k : ℝ) * α) by ring]
  exact (abs_sub _ _).trans_lt ((add_lt_add hx hy).trans_eq (two_mul ε).symm)

/-- A separation estimate for every integer multiple of the pair difference
excludes simultaneous endpoint resonance. The integer difference may be zero
even when neither endpoint resonates at the zero multiple. -/
theorem larsen_pair_separated {x y α ε : ℝ} (hsep : ∀ v : ℤ, 2 * ε ≤ |x - y - (v : ℝ) * α|)
    (j k : ℤ) : ε ≤ |x - (j : ℝ) * α| ∨ ε ≤ |y - (k : ℝ) * α| := by
  by_cases hx : ε ≤ |x - (j : ℝ) * α|
  · exact Or.inl hx
  · exact
      Or.inr (le_of_not_gt (fun hy ↦ (hsep (j - k)).not_gt (resonance_sub_lt (lt_of_not_ge hx) hy)))

/-- A separated coefficient ratio prevents simultaneous resonance of the
two progression values, in the form needed by the complete-pair count. -/
theorem larsen_pair_separated_of_ratio {a b h Y ω α ε : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hY : 0 < Y)
    (hYh : Y ≤ h) (hsep : ∀ v : ℤ, 2 * ε + |ω| * Y⁻¹ ≤ |ω * Real.log (a / b) - (v : ℝ) * α|)
    (j k : ℤ) :
    ε ≤ |ω * Real.log (a * h + 1) - (j : ℝ) * α| ∨
      ε ≤ |ω * Real.log (b * h + 1) - (k : ℝ) * α| := by
  apply larsen_pair_separated _ j k
  intro v
  rw [← mul_sub]
  exact larsen_separation_of_ratio ha hb hY hYh v (hsep v)

/-- The exact squared comparison on the window parameters implies the
zero-multiple gap throughout Larsen's lower frequency band. -/
theorem larsen_radius_le_band {q₀ : ℕ} {lam N Φ ω : ℝ} (h₀ : 1 < q₀) (hlam : 0 < lam) (hN : 0 < N)
    (hbound : 64 * lam ^ 2 * Real.log Φ ≤ N) (hband : 2 / (lam * Real.log q₀) ≤ |ω|) :
    2 * (8 * Real.sqrt (Real.log Φ / N)) ≤ |ω| * Real.log q₀ := by
  have hlog : 0 < Real.log (q₀ : ℝ) := Real.log_pos (Nat.one_lt_cast.mpr h₀)
  have hc : 0 < 8 * lam := mul_pos (by norm_num only) hlam
  have hs : Real.sqrt (Real.log Φ / N) ≤ (8 * lam)⁻¹ := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨inv_nonneg.mpr hc.le, (div_le_iff₀ hN).2 ?_⟩
    rw [inv_pow, inv_mul_eq_div]
    apply (le_div_iff₀ (sq_pos_of_pos hc)).2
    calc
      _ = 64 * lam ^ 2 * Real.log Φ := by ring
      _ ≤ _ := hbound
  have hleft : 2 * (8 * Real.sqrt (Real.log Φ / N)) ≤ 2 / lam := by
    calc
      _ ≤ 2 * (8 * (8 * lam)⁻¹) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs (by norm_num only))
          (by norm_num only)
      _ = _ := by
        rw [mul_inv_rev]; norm_num only; ring
  have hr := (div_le_iff₀ (mul_pos hlam hlog)).mp hband
  rw [mul_comm lam (Real.log q₀), ← mul_assoc] at hr
  exact hleft.trans ((div_le_iff₀ hlam).mpr hr)

/-- Separation of the logarithmic differences of complete pairs implies
Larsen's half-count for the union of their endpoints. The size condition
excludes the zero multiple for each endpoint separately. -/
theorem larsen_resonant_endpoints_half {ι : Type*} (I : Finset ι) (endpoint : ι × Bool → ℕ) {q₀ : ℕ}
    {ω α ε : ℝ} (h₀ : 1 < q₀) (hω : 2 * ε ≤ |ω| * Real.log q₀)
    (hinj : ((I ×ˢ (Finset.univ : Finset Bool) : Finset _) : Set _).InjOn endpoint)
    (hsize : ∀ i ∈ I, ∀ b, 0 < endpoint (i, b) ∧ q₀ ≤ endpoint (i, b) ^ 2)
    (hsep :
      ∀ i ∈ I,
        ∀ j k : ℤ,
          j ≠ 0 →
            k ≠ 0 →
            ε ≤ |ω * Real.log (endpoint (i, false)) - (j : ℝ) * α| ∨
              ε ≤ |ω * Real.log (endpoint (i, true)) - (k : ℝ) * α|) :
    letI : DecidablePred (fun q : ℕ ↦ ∃ j : ℤ, |ω * Real.log q - (j : ℝ) * α| < ε) :=
      Classical.decPred _
    let Q := (I ×ˢ (Finset.univ : Finset Bool)).image endpoint
    2 * (Q.filter (fun q : ℕ ↦ ∃ j : ℤ, |ω * Real.log q - (j : ℝ) * α| < ε)).card ≤ Q.card := by
  let : DecidablePred (fun q : ℕ ↦ ∃ j : ℤ, |ω * Real.log q - (j : ℝ) * α| < ε) :=
    Classical.decPred _
  apply bad_endpoints_at_most_half I endpoint _ hinj
  rintro i hi ⟨⟨j, hj⟩, ⟨k, hk⟩⟩
  have hnzero (b : Bool) (z : ℤ) (hz : |ω * Real.log (endpoint (i, b)) - (z : ℝ) * α| < ε) :
    z ≠ 0 := by
    rintro rfl
    rw [Int.cast_zero, zero_mul, sub_zero] at hz
    exact (larsen_zero_multiple_excluded (hsize i hi b).1 h₀ (hsize i hi b).2 hω).not_gt hz
  exact
    (hsep i hi j k (hnzero false j hj) (hnzero true k hk)).elim (fun h ↦ h.not_gt hj)
      (fun h ↦ h.not_gt hk)

end PseudoPrime.PrimeTest.MillerRabin.AGP
