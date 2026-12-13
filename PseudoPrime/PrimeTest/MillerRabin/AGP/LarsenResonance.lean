/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTest.MillerRabin.AGP.ShortIntervalProducts
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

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

/-- The squared norm of a normalized two-term Fourier factor is the
average of one and the cosine of its phase. -/
private theorem larsen_factor_norm_sq (x : ℝ) :
    ‖((1 + Complex.exp ((x : ℂ) * Complex.I)) / 2)‖ ^ 2 = (1 + Real.cos x) / 2 := by
  rw [norm_div, Complex.norm_two, div_pow, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, zero_add,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  nlinarith only [Real.sin_sq_add_cos_sq x]

/-- Reduce a phase modulo one revolution. If it stays at least `ε` from
every multiple of `2π`, its normalized Fourier factor has Gaussian decay. -/
theorem larsen_factor_decay {x ε : ℝ} (hε : 0 ≤ ε)
    (hsep : ∀ j : ℤ, ε ≤ |x - (j : ℝ) * (2 * Real.pi)|) :
    ‖((1 + Complex.exp ((x : ℂ) * Complex.I)) / 2)‖ ≤ Real.exp (-(ε ^ 2 / (2 * Real.pi ^ 2))) := by
  let j := ⌊(x + Real.pi) / (2 * Real.pi)⌋
  let u := x - (j : ℝ) * (2 * Real.pi)
  have hπ := mul_pos zero_lt_two Real.pi_pos
  have hlo := (le_div_iff₀ hπ).mp (Int.floor_le ((x + Real.pi) / (2 * Real.pi)))
  have hhi := (div_lt_iff₀ hπ).mp (Int.lt_floor_add_one ((x + Real.pi) / (2 * Real.pi)))
  have hu : |u| ≤ Real.pi := by
    apply abs_le.mpr
    dsimp only [u, j]
    constructor <;> linarith only [hlo, hhi]
  have hsq : ε ^ 2 ≤ u ^ 2 := by
    rw [← sq_abs u]
    exact pow_le_pow_left₀ hε (hsep j) 2
  have hcos := Real.cos_le_one_sub_mul_cos_sq hu
  rw [show Real.cos u = Real.cos x from Real.cos_sub_int_mul_two_pi x j] at hcos
  apply (sq_le_sq₀ (norm_nonneg _) (Real.exp_pos _).le).mp
  rw [larsen_factor_norm_sq, ← Real.exp_natCast_mul, Nat.cast_ofNat]
  have hp : (0 : ℝ) ≤ (Real.pi ^ 2)⁻¹ := inv_nonneg.mpr (sq_nonneg _)
  have hm := mul_le_mul_of_nonneg_right hsq hp
  calc
    _ ≤ -(ε ^ 2 / Real.pi ^ 2) + 1 := by
      simp only [div_eq_mul_inv] at hcos ⊢
      nlinarith only [hcos, hm]
    _ ≤ Real.exp (-(ε ^ 2 / Real.pi ^ 2)) := Real.add_one_le_exp _
    _ = _ := by
      congr 1
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring

/-- If at most half the endpoints resonate at spacing `2π / l`, the
Fourier product decays even after each endpoint is twisted by an integral
multiple of that spacing. Such twists include the phases of characters
whose orders divide `l`. -/
theorem larsen_fourier_prod_decay (Q : Finset ℕ) (phase : ℕ → ℤ) {l : ℕ} (hl : 0 < l) {ω ε : ℝ}
    (hε : 0 ≤ ε)
    (hhalf :
      let bad (q : ℕ) := ∃ j : ℤ, |ω * Real.log q - (j : ℝ) * (2 * Real.pi / l)| < ε
      let : DecidablePred bad := Classical.decPred _
      2 * (Q.filter bad).card ≤ Q.card) :
    ‖∏ q ∈ Q,
          (1 +
              Complex.exp
                ((↑(ω * Real.log q + (phase q : ℝ) * (2 * Real.pi / l)) : ℂ) * Complex.I)) /
            2‖ ≤
      Real.exp (-((Q.card : ℝ) * ε ^ 2 / (4 * Real.pi ^ 2))) := by
  let β : ℝ := 2 * Real.pi / l
  let bad (q : ℕ) := ∃ j : ℤ, |ω * Real.log q - (j : ℝ) * β| < ε
  let : DecidablePred bad := Classical.decPred _
  let F (q : ℕ) : ℂ :=
    (1 + Complex.exp ((↑(ω * Real.log q + (phase q : ℝ) * β) : ℂ) * Complex.I)) / 2
  let C := ε ^ 2 / (2 * Real.pi ^ 2)
  have hC : 0 ≤ C := div_nonneg (sq_nonneg _) (mul_nonneg zero_le_two (sq_nonneg _))
  have hβ : (l : ℝ) * β = 2 * Real.pi := by
    dsimp only [β]
    rw [mul_comm, div_mul_cancel₀ _ (Nat.cast_pos.mpr hl).ne']
  have hunit (q : ℕ) : ‖F q‖ ≤ 1 := by
    apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
    dsimp only [F]
    rw [larsen_factor_norm_sq, one_pow]
    linarith only [Real.cos_le_one (ω * Real.log q + (phase q : ℝ) * β)]
  have hdecay (q : ℕ) (hq : ¬bad q) : ‖F q‖ ≤ Real.exp (-C) := by
    apply larsen_factor_decay hε
    intro j
    have he :
      ω * Real.log q + (phase q : ℝ) * β - (j : ℝ) * (2 * Real.pi) =
        ω * Real.log q - ((j * (l : ℤ) - phase q : ℤ) : ℝ) * β := by
      rw [← hβ, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
      ring
    rw [he]
    exact le_of_not_gt (fun hj ↦ hq ⟨_, hj⟩)
  have hcard : (Q.card : ℝ) ≤ 2 * (Q.filter (fun q ↦ ¬bad q)).card := by
    change 2 * (Q.filter bad).card ≤ Q.card at hhalf
    have hh := Finset.card_filter_add_card_filter_not (s := Q) bad
    have hu : Q.card ≤ 2 * (Q.filter (fun q ↦ ¬bad q)).card := by
      rw [two_mul, ← hh] at hhalf
      have hle := Nat.le_of_add_le_add_left hhalf
      rw [← hh, two_mul]
      exact Nat.add_le_add_right hle _
    exact_mod_cast hu
  change ‖∏ q ∈ Q, F q‖ ≤ _
  rw [norm_prod, ← Finset.prod_filter_mul_prod_filter_not Q bad]
  calc
    _ ≤ 1 * Real.exp (-C) ^ (Q.filter (fun q ↦ ¬bad q)).card := by
      apply mul_le_mul
      · calc
          _ ≤ ∏ _q ∈ Q.filter bad, (1 : ℝ) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun q _ ↦ hunit q)
          _ = 1 := Finset.prod_const_one
      · rw [← Finset.prod_const]
        exact
          Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
            (fun q hq ↦ hdecay q (Finset.mem_filter.mp hq).2)
      · exact Finset.prod_nonneg (fun _ _ ↦ norm_nonneg _)
      · exact zero_le_one
    _ ≤ _ := by
      rw [one_mul, ← Real.exp_natCast_mul]
      apply Real.exp_le_exp.mpr
      have hc := mul_le_mul_of_nonneg_right hcard hC
      dsimp only [C] at hc ⊢
      simp only [div_eq_mul_inv, mul_inv_rev] at hc ⊢
      nlinarith only [hc]

/-- The Larsen radius turns the half-count Fourier decay into at least an
inverse factor of `Φ` when `N` is the number of endpoints. -/
theorem larsen_fourier_decay_le_inv {N Φ : ℝ} (hN : 0 < N) (hΦ : 1 ≤ Φ) :
    Real.exp (-(N * (8 * Real.sqrt (Real.log Φ / N)) ^ 2 / (4 * Real.pi ^ 2))) ≤ Φ⁻¹ := by
  have hlog := Real.log_nonneg hΦ
  have hΦ₀ := zero_lt_one.trans_le hΦ
  calc
    _ ≤ Real.exp (-Real.log Φ) := by
      apply Real.exp_le_exp.mpr
      rw [neg_le_neg_iff, mul_pow, Real.sq_sqrt (div_nonneg hlog hN.le), ← mul_assoc, ←
        mul_div_assoc]
      rw [show N * (8 : ℝ) ^ 2 * Real.log Φ / N = 64 * Real.log Φ
          by
          rw [show N * (8 : ℝ) ^ 2 * Real.log Φ = (8 : ℝ) ^ 2 * Real.log Φ * N by ac_rfl,
            mul_div_cancel_right₀ _ hN.ne']
          norm_num only]
      apply (le_div_iff₀ (mul_pos (by norm_num only) (sq_pos_of_pos Real.pi_pos))).mpr
      have hp := pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_four.le 2
      have hmul := mul_le_mul_of_nonneg_left hp hlog
      nlinarith only [hmul]
    _ = _ := by rw [Real.exp_neg, Real.exp_log hΦ₀]

end PseudoPrime.PrimeTest.MillerRabin.AGP
