/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.DirichletLFunction.UnconditionalLogLowZeros
public import PseudoPrime.AnalyticNumberTheory.DirichletLFunction.UnconditionalLogRightPowerWeights

/-! # Low-height regularized zeros below a general real threshold -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.DirichletLFunction

/-- For a real scale and threshold, combine the origin-regularized left-strip
majorant with `(8+4 log 2) x^sigma`. This bounds both the left strip and the
intermediate strip below the threshold. Its dependence on the scale is sublinear
when the threshold is fixed below one, apart from explicit logarithmic factors. -/
noncomputable def regularizedLowHeightMajorant (x σ : ℝ) : ℝ :=
  2 * Real.sqrt x * (Real.log x) ^ 2 + Real.log 2 * (Real.log x + 1) + (8 + 4 * Real.log 2) * x ^ σ

/-- At scale at least two, the combined low-height majorant is nonnegative for
any real threshold. Each logarithmic, square-root, and real-power factor is
nonnegative. This permits multiplication by the unconditional zero-count bound. -/
theorem regularizedLowHeightMajorant_nonneg {x σ : ℝ} (hx : 2 ≤ x) :
    0 ≤ regularizedLowHeightMajorant x σ := by
  have hl : 0 ≤ Real.log x := Real.log_nonneg (by linarith only [hx])
  have htwo : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num only)
  exact
    add_nonneg
      (add_nonneg (mul_nonneg (mul_nonneg (by norm_num only) (Real.sqrt_nonneg x)) (sq_nonneg _))
        (mul_nonneg htwo (by linarith only [hl])))
      (mul_nonneg (by linarith only [htwo]) (Real.rpow_nonneg (by linarith only [hx]) _))

/-- For a primitive nonprincipal character with nonprincipal inverse, scale at
least two, and real part below a threshold at most one, the regularized term is
bounded by its actual multiplicity times the combined low-height majorant.
Split at real part one half: use cancellation near the origin on the left and
the power-weighted kernel on the right. No RH or zero gap is required. -/
theorem regularizedHalfTerm_low_bound {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hp : χ.IsPrimitive) (hne : χ ≠ 1) (hinv : χ⁻¹ ≠ 1) {x σ : ℝ} (hx : 2 ≤ x) (hσ : σ ≤ 1) {ρ : ℂ}
    (hre : ρ.re ≤ σ) :
    ‖regularizedLogHalfZeroTerm χ x ρ‖ ≤
      (MeromorphicOn.divisor χ.completedLFunction Set.univ ρ : ℝ) *
        regularizedLowHeightMajorant x σ := by
  have hAn : AnalyticOnNhd ℂ χ.completedLFunction Set.univ := fun z _ ↦
    (χ.differentiable_completedLFunction hne).analyticAt z
  have hD : (0 : ℝ) ≤ MeromorphicOn.divisor χ.completedLFunction Set.univ ρ := by
    exact_mod_cast MeromorphicOn.AnalyticOnNhd.divisor_nonneg hAn ρ
  have hlog : 0 ≤ Real.log x := Real.log_nonneg (by linarith only [hx])
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num only)
  have hK : 0 ≤ 8 + 4 * Real.log 2 := by linarith only [hlog2]
  have hleft : 0 ≤ 2 * Real.sqrt x * (Real.log x) ^ 2 + Real.log 2 * (Real.log x + 1) :=
    add_nonneg (mul_nonneg (mul_nonneg (by norm_num only) (Real.sqrt_nonneg x)) (sq_nonneg _))
      (mul_nonneg hlog2 (by linarith only [hlog]))
  by_cases hh : ρ.re ≤ 1 / 2
  · have hb := norm_regularHalfTerm_le_low_re hp hne hinv hx hh
    have hright := mul_nonneg hD (mul_nonneg hK (Real.rpow_nonneg (by linarith only [hx]) σ))
    dsimp only [regularizedLowHeightMajorant]
    nlinarith only [hb, hright]
  · have hlo : 1 / 2 ≤ ρ.re := (lt_of_not_ge hh).le
    have hb := regularizedHalfTerm_right_bound hne hx hlo (hre.trans hσ)
    have hdiv : x ^ ρ.re / (1 + ρ.im ^ 2) ≤ x ^ ρ.re :=
      div_le_self (Real.rpow_nonneg (by linarith only [hx]) _) (by nlinarith only [sq_nonneg ρ.im])
    have hpow := Real.rpow_le_rpow_of_exponent_le (by linarith only [hx] : 1 ≤ x) hre
    have hm := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hdiv.trans hpow) hD) hK
    have he := mul_nonneg hD hleft
    dsimp only [regularizedLowHeightMajorant]
    nlinarith only [hb, hm, he]

/-- On the left half of the critical strip at ordinate of absolute value
at least one, the regularized kernel has quadratic height decay and carries
only a square-root power of the scale. Away from the origin, both factors
in the combined genus denominator control the absolute ordinate. -/
theorem regularized_left_large_im_le {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hne : χ ≠ 1)
    {x : ℝ} (hx : 2 ≤ x) {ρ : ℂ} (hre₀ : 0 ≤ ρ.re) (hre₁ : ρ.re ≤ 1 / 2) (him : 1 ≤ |ρ.im|) :
    ‖regularizedLogHalfZeroTerm χ x ρ‖ ≤
      (4 * Real.sqrt x + 4 * Real.log 2) *
        ((MeromorphicOn.divisor χ.completedLFunction Set.univ ρ : ℝ) / (1 + ρ.im ^ 2)) := by
  let D : ℝ := MeromorphicOn.divisor χ.completedLFunction Set.univ ρ
  have hD : 0 ≤ D := by
    dsimp only [D]
    rw [completed_divisor_eq_orderNat hne, Int.cast_natCast]
    exact Nat.cast_nonneg _
  have hρ := Complex.abs_im_le_norm ρ
  have h₂ρ : |ρ.im| ≤ ‖(2 : ℂ) - ρ‖ := by
    have h := Complex.abs_im_le_norm ((2 : ℂ) - ρ)
    simpa only [Complex.sub_im, Complex.im_ofNat, zero_sub, abs_neg] using h
  have hs : 1 ≤ ρ.im ^ 2 := by
    rw [← sq_abs ρ.im]
    simpa only [one_pow] using (sq_le_sq₀ zero_le_one (abs_nonneg _)).mpr him
  have hsq : ρ.im ^ 2 ≤ ‖ρ‖ ^ 2 := by
    rw [← sq_abs ρ.im]
    exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr hρ
  have hp : ρ.im ^ 2 ≤ ‖(2 : ℂ) - ρ‖ * ‖ρ‖ := by
    rw [← sq_abs ρ.im, pow_two]
    exact mul_le_mul h₂ρ hρ (abs_nonneg _) (norm_nonneg _)
  have hpos := zero_lt_one.trans_le (him.trans hρ)
  have hpos₂ := zero_lt_one.trans_le (him.trans h₂ρ)
  have hden : 0 < 1 + ρ.im ^ 2 := add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _)
  have hpow := norm_half_power_le_two_sqrt hx hre₀ hre₁
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num only)
  have hratio : 1 / ‖ρ‖ ^ 2 ≤ 2 / (1 + ρ.im ^ 2) := by
    rw [div_le_div_iff₀ (pow_pos hpos _) hden]
    linarith only [hs, hsq]
  have hgen : ‖1 / ((2 : ℂ) - ρ) + 1 / ρ‖ ≤ 4 / (1 + ρ.im ^ 2) := by
    rw [one_div_add_one_div (norm_pos_iff.mp hpos₂) (norm_pos_iff.mp hpos), sub_add_cancel,
      norm_div, norm_mul, Complex.norm_ofNat, div_le_div_iff₀ (mul_pos hpos₂ hpos) hden]
    linarith only [hs, hp]
  have hmain : ‖completedLogHalfZeroTerm χ x ρ‖ ≤ 4 * Real.sqrt x * (D / (1 + ρ.im ^ 2)) := by
    have he :
      ‖completedLogHalfZeroTerm χ x ρ‖ = D * ‖(1 - (2 : ℂ) ^ (-ρ)) * (x : ℂ) ^ ρ‖ / ‖ρ‖ ^ 2 := by
      simp only [completedLogHalfZeroTerm, norm_div, norm_mul, norm_pow, Complex.norm_intCast, D,
        abs_of_nonneg hD]
      ring
    rw [he]
    have h₁ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hD) (sq_nonneg ‖ρ‖)
    have h₂ :=
      mul_le_mul_of_nonneg_left hratio
        (mul_nonneg hD (mul_nonneg (by norm_num only : (0 : Real) <= 2) (Real.sqrt_nonneg x)))
    simp only [div_eq_mul_inv, one_mul] at h₁ h₂ ⊢
    nlinarith only [h₁, h₂]
  have ht :=
    norm_sub_le (completedLogHalfZeroTerm χ x ρ)
      ((Real.log 2 : ℂ) *
        ((MeromorphicOn.divisor χ.completedLFunction Set.univ ρ : ℂ) * (1 / ((2 : ℂ) - ρ) + 1 / ρ)))
  change ‖regularizedLogHalfZeroTerm χ x ρ‖ ≤ _ at ht
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlog,
    Complex.norm_intCast, abs_of_nonneg hD] at ht
  have hg := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgen hD) hlog
  refine ht.trans ((add_le_add hmain hg).trans_eq ?_)
  change _ = (4 * Real.sqrt x + 4 * Real.log 2) * (D / (1 + ρ.im ^ 2))
  simp only [div_eq_mul_inv]
  ring

/-- For a primitive character, the large-ordinate part of a finite left-strip
packet costs only a logarithm of the height cutoff. Apply the cumulative local
count at the smaller of the queried height and the packet cutoff, and sum the
quadratic weights. -/
theorem regularized_left_large_im_sum {q : ℕ} [NeZero q] (hq : 2 ≤ q) {χ : DirichletCharacter ℂ q}
    (hp : χ.IsPrimitive) (hne : χ ≠ 1) (hinv : χ⁻¹ ≠ 1) {x : ℝ} (hx : 2 ≤ x) (H : ℕ) (S : Finset ℂ)
    (hre : ∀ ρ ∈ S, 0 ≤ ρ.re ∧ ρ.re ≤ 1 / 2) (hh : ∀ ρ ∈ S, 1 ≤ |ρ.im| ∧ |ρ.im| ≤ H) :
    ∑ ρ ∈ S, ‖regularizedLogHalfZeroTerm χ x ρ‖ ≤
      (4 * Real.sqrt x + 4 * Real.log 2) *
        (48 * localMultiplicityCoeff * (Real.log q + Real.log (4 + (H : ℝ)) + 1)) := by
  obtain ⟨hK, hcount⟩ := localMultiplicity_at
  let w (ρ : ℂ) : ℝ := MeromorphicOn.divisor χ.completedLFunction Set.univ ρ
  let L := Real.log q + Real.log (4 + (H : ℝ)) + 1
  have hL : 0 ≤ L := by
    have hq₁ : (1 : ℝ) ≤ q := by exact_mod_cast (NeZero.pos q)
    have hH₁ : (1 : ℝ) ≤ 4 + (H : ℝ) := by linarith only [Nat.cast_nonneg (α := ℝ) H]
    dsimp only [L]
    linarith only [Real.log_nonneg hq₁, Real.log_nonneg hH₁]
  have hw (ρ : ℂ) : 0 ≤ w ρ := by
    dsimp only [w]
    rw [completed_divisor_eq_orderNat hne, Int.cast_natCast]
    exact Nat.cast_nonneg _
  have hb (n : ℕ) (hn : 2 ≤ n) :
    ∑ ρ ∈ S.filter (fun ρ ↦ |ρ.im| ≤ (n : ℝ)), w ρ ≤ (3 * localMultiplicityCoeff * L) * n := by
    let m := min n H
    have hm (ρ : ℂ) (hρ : ρ ∈ S.filter (fun ρ ↦ |ρ.im| ≤ (n : ℝ))) : |ρ.im| ≤ m := by
      rw [Nat.cast_min]
      exact le_min (Finset.mem_filter.mp hρ).2 (hh ρ (Finset.mem_filter.mp hρ).1).2
    have hc := sum_completed_divisor_height_bound hK (hcount q hq χ hp hne hinv) m _ hm
    have hlog :=
      Real.log_le_log (by linarith only [Nat.cast_nonneg (α := ℝ) m] : 0 < 4 + (m : ℝ))
        (add_le_add_right (Nat.cast_le.mpr (min_le_right n H)) 4)
    have hm' : (m : ℝ) ≤ n := Nat.cast_le.mpr (min_le_left n H)
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hcoef : 2 * (m : ℝ) + 1 ≤ 3 * n := by linarith only [hm', hn']
    have hmon :=
      mul_le_mul (mul_le_mul_of_nonneg_right hcoef hK.le)
        (show Real.log q + Real.log (4 + (m : ℝ)) + 1 ≤ L
          by
          dsimp only [L]
          linarith only [hlog])
        (by
          have hq₁ : (1 : ℝ) ≤ q := by exact_mod_cast (NeZero.pos q)
          have hm₁ : (1 : ℝ) ≤ 4 + (m : ℝ) := by linarith only [Nat.cast_nonneg (α := ℝ) m]
          linarith only [Real.log_nonneg hq₁, Real.log_nonneg hm₁])
        (mul_nonneg (mul_nonneg (by norm_num only) (Nat.cast_nonneg n)) hK.le)
    exact hc.trans (hmon.trans_eq (by ring))
  have hsum :=
    Analysis.sum_inverse_quadratic_of_linear_height_count S Complex.im w
      (mul_nonneg (mul_nonneg (by norm_num only) hK.le) hL) (fun ρ _ ↦ hw ρ) hb
  rw [← mul_assoc] at hsum
  have hM : 0 ≤ 4 * Real.sqrt x + 4 * Real.log 2 :=
    add_nonneg (mul_nonneg (by norm_num only) (Real.sqrt_nonneg x))
      (mul_nonneg (by norm_num only) (Real.log_nonneg (by norm_num only)))
  calc
    _ ≤ ∑ ρ ∈ S, (4 * Real.sqrt x + 4 * Real.log 2) * (w ρ / (1 + ρ.im ^ 2)) :=
      Finset.sum_le_sum fun ρ hρ ↦
        regularized_left_large_im_le hne hx (hre ρ hρ).1 (hre ρ hρ).2 (hh ρ hρ).1
    _ = (4 * Real.sqrt x + 4 * Real.log 2) * ∑ ρ ∈ S, w ρ / (1 + ρ.im ^ 2) :=
      (Finset.mul_sum ..).symm
    _ ≤ _ :=
      mul_le_mul_of_nonneg_left
        (hsum.trans_eq
          (by
            dsimp only [L]; ring))
        hM

/-- One positive absolute local-count constant bounds every finite regularized
norm sum below a real threshold at most one and within a natural height.
The character is primitive nonprincipal with nonprincipal inverse, modulus and
scale are at least two. Sum the combined kernel majorant and insert the proved
bounded-height count. This controls the left and intermediate strips uniformly. -/
theorem regularizedHalfTerm_low_at :
    0 < localMultiplicityCoeff ∧
      ∀ (q : ℕ) [NeZero q],
        2 ≤ q →
          ∀ (χ : DirichletCharacter ℂ q),
            χ.IsPrimitive →
              χ ≠ 1 →
              χ⁻¹ ≠ 1 →
              ∀ (x σ : ℝ),
                2 ≤ x →
                  σ ≤ 1 →
                  ∀ (H : ℕ) (S : Finset ℂ),
                    (∀ ρ ∈ S, ρ.re ≤ σ) →
                      (∀ ρ ∈ S, |ρ.im| ≤ H) →
                      ∑ ρ ∈ S, ‖regularizedLogHalfZeroTerm χ x ρ‖ ≤
                        ((2 * (H : ℝ) + 1) * localMultiplicityCoeff *
                            (Real.log q + Real.log (4 + (H : ℝ)) + 1)) *
                          regularizedLowHeightMajorant x σ := by
  obtain ⟨hK, hcount⟩ := localMultiplicity_at
  refine ⟨hK, ?_⟩
  intro q inst hq χ hp hne hinv x σ hx hσ H S hre hh
  have hc := sum_completed_divisor_height_bound hK (hcount q hq χ hp hne hinv) H S hh
  have hb :=
    Finset.sum_le_sum (fun ρ hρ ↦ regularizedHalfTerm_low_bound hp hne hinv hx hσ (hre ρ hρ))
  rw [← Finset.sum_mul] at hb
  exact hb.trans (mul_le_mul_of_nonneg_right hc (regularizedLowHeightMajorant_nonneg hx))

/-- One positive absolute local-count constant bounds every finite regularized
norm sum below a real threshold at most one and within a natural height.
The character is primitive nonprincipal with nonprincipal inverse, modulus and
scale are at least two. Sum the combined kernel majorant and insert the proved
bounded-height count. This controls the left and intermediate strips uniformly. -/
theorem regularizedHalfTerm_low_sum_bound :
    ∃ K : ℝ,
      0 < K ∧
        ∀ (q : ℕ) [NeZero q],
          2 ≤ q →
            ∀ (χ : DirichletCharacter ℂ q),
              χ.IsPrimitive →
                χ ≠ 1 →
                χ⁻¹ ≠ 1 →
                ∀ (x σ : ℝ),
                  2 ≤ x →
                    σ ≤ 1 →
                    ∀ (H : ℕ) (S : Finset ℂ),
                      (∀ ρ ∈ S, ρ.re ≤ σ) →
                        (∀ ρ ∈ S, |ρ.im| ≤ H) →
                        ∑ ρ ∈ S, ‖regularizedLogHalfZeroTerm χ x ρ‖ ≤
                          ((2 * (H : ℝ) + 1) * K * (Real.log q + Real.log (4 + (H : ℝ)) + 1)) *
                            regularizedLowHeightMajorant x σ := by
  obtain ⟨hC, hbound⟩ := regularizedHalfTerm_low_at
  exact ⟨_, hC, hbound⟩

/-- The complete finite left-strip packet has logarithmic dependence on its
height cutoff. Use origin regularization only for the zeros below height one
and quadratic decay for the others. -/
theorem regularized_left_sum_log_height {q : ℕ} [NeZero q] (hq : 2 ≤ q) {χ : DirichletCharacter ℂ q}
    (hp : χ.IsPrimitive) (hne : χ ≠ 1) (hinv : χ⁻¹ ≠ 1) {x : ℝ} (hx : 2 ≤ x) (H : ℕ) (S : Finset ℂ)
    (hre : ∀ ρ ∈ S, 0 ≤ ρ.re ∧ ρ.re ≤ 1 / 2) (hh : ∀ ρ ∈ S, |ρ.im| ≤ H) :
    ∑ ρ ∈ S, ‖regularizedLogHalfZeroTerm χ x ρ‖ ≤
      (3 * localMultiplicityCoeff * (Real.log q + Real.log 5 + 1)) *
          regularizedLowHeightMajorant x (1 / 2) +
        (4 * Real.sqrt x + 4 * Real.log 2) *
          (48 * localMultiplicityCoeff * (Real.log q + Real.log (4 + (H : ℝ)) + 1)) := by
  classical
  let p (ρ : ℂ) := |ρ.im| ≤ 1
  have hlo :=
    regularizedHalfTerm_low_at.2 q hq χ hp hne hinv x (1 / 2) hx (by norm_num only) 1 (S.filter p)
      (fun ρ hρ ↦ (hre ρ (Finset.mem_filter.mp hρ).1).2)
      (fun ρ hρ ↦ by simpa only [Nat.cast_one] using (Finset.mem_filter.mp hρ).2)
  have hhi :=
    regularized_left_large_im_sum hq hp hne hinv hx H (S.filter fun ρ ↦ ¬p ρ)
      (fun ρ hρ ↦ hre ρ (Finset.mem_filter.mp hρ).1)
      (fun ρ hρ ↦ ⟨(lt_of_not_ge (Finset.mem_filter.mp hρ).2).le, hh ρ (Finset.mem_filter.mp hρ).1⟩)
  rw [← Finset.sum_filter_add_sum_filter_not S p]
  norm_num only [Nat.cast_one] at hlo
  exact add_le_add hlo hhi

end PseudoPrime.AnalyticNumberTheory.DirichletLFunction
