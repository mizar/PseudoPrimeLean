/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.AGP.LarsenHalfScale
public import PseudoPrime.AnalyticNumberTheory.Arithmetic.CharacterLogIntegral
import PseudoPrime.AnalyticNumberTheory.Arithmetic.LogHalfScaleRecovery
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality

/-! # Removing logarithmic smoothing from the Larsen small-conductor estimate -/

namespace PseudoPrime.AnalyticNumberTheory.AGP

/-- A uniform half-scale difference bound controls the full logarithmic
sum up to the endpoint. Iterate halving at most `J` times and bound the
final scale by the unsigned logarithmic sum at four. -/
private theorem logSum_le_dyadic_bound {q : ℕ} (χ : DirichletCharacter ℂ q) {X B : ℝ} (hB : 0 ≤ B)
    (hstep :
      ∀ y : ℝ,
        4 ≤ y →
          y ≤ X →
          ‖Arithmetic.characterLogWeightedSum y χ - Arithmetic.characterLogWeightedSum (y / 2) χ‖ ≤
            B)
    (J : ℕ) {y : ℝ} (hy : 0 < y) (hyX : y ≤ X) (hyJ : y ≤ (2 : ℝ) ^ J) :
    ‖Arithmetic.characterLogWeightedSum y χ‖ ≤
      (J : ℝ) * B + Arithmetic.logWeightedMangoldtSum 4 := by
  have small {z : ℝ} (hz : 0 < z) (hz₄ : z ≤ 4) (j : ℕ) :
    ‖Arithmetic.characterLogWeightedSum z χ‖ ≤ (j : ℝ) * B + Arithmetic.logWeightedMangoldtSum 4 :=
    ((Arithmetic.norm_characterLogWeightedSum_le_unsigned χ hz).trans
          (Arithmetic.logWeightedMangoldtSum_mono_of_pos hz hz₄)).trans
      (le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) hB))
  induction J generalizing y with
  | zero =>
    rw [pow_zero] at hyJ
    exact small hy (hyJ.trans (by norm_num only)) 0
  | succ J ih =>
    by_cases hy₄ : y < 4
    · exact small hy hy₄.le (J + 1)
    have hhalf := div_pos hy (by norm_num only : (0 : ℝ) < 2)
    have hdivide : y / 2 ≤ (2 : ℝ) ^ J := by
      rw [pow_succ] at hyJ
      exact (div_le_iff₀ (by norm_num only : (0 : ℝ) < 2)).mpr hyJ
    have hi := ih hhalf ((div_le_self hy.le (by norm_num only)).trans hyX) hdivide
    calc
      _ ≤
          ‖Arithmetic.characterLogWeightedSum y χ - Arithmetic.characterLogWeightedSum (y / 2) χ‖ +
            ‖Arithmetic.characterLogWeightedSum (y / 2) χ‖ :=
        by
        conv_lhs =>
          rw [←
            sub_add_cancel (Arithmetic.characterLogWeightedSum y χ)
              (Arithmetic.characterLogWeightedSum (y / 2) χ)]
        exact norm_add_le _ _
      _ ≤ _ := by
        rw [Nat.cast_succ, add_mul, one_mul]
        linarith only [hstep y (le_of_not_gt hy₄) hyX, hi]

/-- The number of integers in a nonnegative interval is at most its length plus one. -/
private theorem interval_floor_length {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (((⌊b⌋₊ - ⌊a⌋₊ : ℕ) : ℝ)) ≤ b - a + 1 := by
  rw [Nat.cast_sub (Nat.floor_mono hab)]
  linarith only [Nat.floor_le (ha.trans hab), (Nat.lt_floor_add_one a).le]

/-- A common logarithmic sum bound up to `X` controls the ordinary character
sum up to any `y ≤ X` with `y ≥ 1`. Use a backward logarithmic difference of
width `δ > 0` to stay within the endpoint, and count the integers it crosses. -/
private theorem norm_mangoldt_le_of_log_bound {q : ℕ} (χ : DirichletCharacter ℂ q) {X D y δ : ℝ}
    (hy : 1 ≤ y) (hyX : y ≤ X) (hδ : 0 < δ)
    (hlog : ∀ t : ℝ, 0 < t → t ≤ X → ‖Arithmetic.characterLogWeightedSum t χ‖ ≤ D) :
    ‖Arithmetic.characterMangoldtSum y χ‖ ≤ 2 * D / δ + 2 * (X * δ + 1) * Real.log X := by
  let a := y * Real.exp (-δ)
  have hy₀ := zero_lt_one.trans_le hy
  have ha : 0 < a := mul_pos hy₀ (Real.exp_pos _)
  have hay : a < y := mul_lt_of_lt_one_right hy₀ (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hδ))
  have hr : Real.log (y / a) = δ := by
    rw [Real.log_div hy₀.ne' ha.ne']
    dsimp only [a]
    rw [Real.log_mul hy₀.ne' (Real.exp_pos _).ne', Real.log_exp]
    ring
  have hd : y - a ≤ y * δ := by
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-δ)) hy₀.le
    dsimp only [a]
    linarith only [h]
  have hfloor :=
    (interval_floor_length ha.le hay.le).trans
      (add_le_add (hd.trans (mul_le_mul_of_nonneg_right hyX hδ.le)) le_rfl)
  have hf :=
    mul_le_mul hfloor (Real.log_le_log hy₀ hyX) (Real.log_nonneg hy)
      (add_nonneg (mul_nonneg (hy₀.le.trans hyX) hδ.le) zero_le_one)
  have ht := Arithmetic.norm_characterMangoldt_le_log_difference χ ha hay
  rw [hr] at ht
  have hn :=
    (norm_sub_le (Arithmetic.characterLogWeightedSum y χ)
          (Arithmetic.characterLogWeightedSum a χ)).trans
      (add_le_add (hlog y hy₀ hyX) (hlog a ha (hay.le.trans hyX)))
  have hnorm :
    ‖Arithmetic.characterLogWeightedSum y χ - Arithmetic.characterLogWeightedSum a χ‖ / δ ≤
      2 * D / δ :=
    div_le_div_of_nonneg_right (hn.trans_eq (by ring)) hδ.le
  have hi := Arithmetic.norm_characterMangoldt_interval χ ha.le hay.le
  calc
    _ ≤
        ‖Arithmetic.characterMangoldtSum y χ - Arithmetic.characterMangoldtSum a χ‖ +
          ‖Arithmetic.characterMangoldtSum a χ‖ :=
      by
      conv_lhs =>
        rw [←
          sub_add_cancel (Arithmetic.characterMangoldtSum y χ)
            (Arithmetic.characterMangoldtSum a χ)]
      exact norm_add_le _ _
    _ ≤ _ := by linarith only [hf, ht, hi, hnorm]

/-- The least integer ceiling of the binary logarithm bounds the required
number of halvings of a positive endpoint. -/
private theorem le_two_pow_ceil_log {X : ℝ} (hX : 0 < X) :
    X ≤ (2 : ℝ) ^ ⌈Real.log X / Real.log 2⌉₊ := by
  let J := ⌈Real.log X / Real.log 2⌉₊
  have h2 := Real.log_pos (by norm_num only : (1 : ℝ) < 2)
  have h := (div_le_iff₀ h2).mp (Nat.le_ceil (Real.log X / Real.log 2))
  change X ≤ (2 : ℝ) ^ J
  calc
    X = Real.exp (Real.log X) := (Real.exp_log hX).symm
    _ ≤ Real.exp ((J : ℝ) * Real.log 2) := Real.exp_le_exp.mpr h
    _ = _ := by rw [Real.exp_natCast_mul, Real.exp_log (by norm_num only : (0 : ℝ) < 2)]

/-- The uniform small-conductor error for an unsmoothed Mangoldt sum up to `X`.
The number of halvings is the ceiling of the binary logarithm. The difference
width uses half of the Page exponent to balance the two errors after recovery. -/
@[expose]
public noncomputable def larsenMangoldtError (X : ℝ) : ℝ :=
  let T := larsenPageCutoff X
  let J := ⌈Real.log X / Real.log 2⌉₊
  let δ := Real.exp (-(1 / 131072 : ℝ) * Real.sqrt (Real.log X))
  let D := (J : ℝ) * larsenHalfError X X T (T - 1) + Arithmetic.logWeightedMangoldtSum 4
  2 * D / δ + 2 * (X * δ + 1) * Real.log X

/-- Convert the uniform half-scale bound for a character to the explicit
unsmoothed bound throughout `[1,X]`, provided `X ≥ 4`. -/
public theorem larsen_mangoldt_of_uniform_half {q : ℕ} (χ : DirichletCharacter ℂ q) {X y : ℝ}
    (hX : 4 ≤ X) (hy : 1 ≤ y) (hyX : y ≤ X)
    (hhalf :
      ∀ t : ℝ,
        4 ≤ t →
          t ≤ X →
          ‖Arithmetic.characterLogWeightedSum t χ - Arithmetic.characterLogWeightedSum (t / 2) χ‖ ≤
            larsenHalfError X X (larsenPageCutoff X) (larsenPageCutoff X - 1)) :
    ‖Arithmetic.characterMangoldtSum y χ‖ ≤ larsenMangoldtError X := by
  have hB := (norm_nonneg _).trans (hhalf 4 le_rfl hX)
  have hpow := le_two_pow_ceil_log ((by norm_num only : (0 : ℝ) < 4).trans_le hX)
  exact
    norm_mangoldt_le_of_log_bound χ hy hyX (Real.exp_pos _)
      (fun t ht htX ↦ logSum_le_dyadic_bound χ hB hhalf _ ht htX (htX.trans hpow))

/-- For sufficiently large distribution endpoint `X`, select one exceptional
prime before trimming the sets. For any retained slope times a coprime sieve
modulus, its primitive nonprincipal characters with conductor at most the Page
cutoff satisfy the same unsmoothed Mangoldt bound throughout `[1,X]`. -/
public theorem larsen_mangoldt_for_sieve_moduli :
    ∀ᶠ X : ℝ in Filter.atTop,
      let T := larsenPageCutoff X
      ∀ P S : Finset ℕ,
        (∀ p ∈ P, p.Prime) →
          (∀ p ∈ S, p.Prime) →
          ∃ j,
            j.Prime ∧
              ∀ Q ⊆ P,
                j ∉ Q →
                  ∀ d : ℕ,
                    d ∣ Q.prod id →
                      ∀ a : ℕ,
                        j.Coprime a →
                          ∀ q : Fin T,
                            2 ≤ q.val + 1 →
                              q.val + 1 ∣ (4 * (S.erase j).prod id * Q.prod id * d) * a →
                              ∀ χ : DirichletCharacter ℂ (q.val + 1),
                                χ.IsPrimitive →
                                  χ ≠ 1 →
                                  ∀ y : ℝ,
                                    1 ≤ y →
                                      y ≤ X →
                                      ‖Arithmetic.characterMangoldtSum y χ‖ ≤
                                        larsenMangoldtError X := by
  refine (larsen_log_for_sieve_moduli.and (Filter.eventually_ge_atTop (4 : ℝ))).mono ?_
  intro X ⟨hs, hX⟩ T P S hP hS
  obtain ⟨j, hj, hjhalf⟩ := hs P S hP hS
  refine ⟨j, hj, fun Q hQ hjQ d hd a ha q hq hdiv χ hp hn y hy hyX ↦ ?_⟩
  exact
    larsen_mangoldt_of_uniform_half χ hX hy hyX fun t ht htX ↦
      (hjhalf Q hQ hjQ d hd a ha q hq hdiv χ hp hn t ht htX).trans
        (larsen_half_error_le_endpoint ht htX (Nat.succ_le_succ (Nat.zero_le q.val))
          (Nat.succ_le_of_lt q.isLt))

/-- Bound the dyadic step count by a linear polynomial in the logarithm. -/
private theorem log_ceiling_le {X : ℝ} (hx : 1 ≤ X) :
    (⌈Real.log X / Real.log 2⌉₊ : ℝ) ≤ (1 + (Real.log 2)⁻¹) * (1 + Real.log X) := by
  have h₂ := Real.log_pos (by norm_num only : (1 : ℝ) < 2)
  have hl := Real.log_nonneg hx
  have hc := (Nat.ceil_lt_add_one (div_nonneg hl h₂.le)).le
  refine hc.trans ?_
  rw [div_eq_mul_inv]
  nlinarith only [hl, inv_nonneg.mpr h₂.le]

/-- Dividing the original Page saving by the backward logarithmic
difference width leaves half of its exponent. -/
private theorem exp_saving_div_eq (X u : ℝ) :
    (X * Real.exp (-(1 / 65536 : ℝ) * u)) / Real.exp (-(1 / 131072 : ℝ) * u) =
      X * Real.exp (-(1 / 131072 : ℝ) * u) := by
  rw [mul_div_assoc, ← Real.exp_sub]
  congr 2
  ring

/-- At scale `exp (u^2)` for `u ≥ 5`, even two factors of the selected
difference width leave a product at least one. -/
private theorem two_savings_ge_one {X u : ℝ} (hu : 5 ≤ u) (hX : X = Real.exp (u ^ 2)) :
    1 ≤ X * Real.exp (-(1 / 131072 : ℝ) * u) * Real.exp (-(1 / 131072 : ℝ) * u) := by
  rw [hX, mul_assoc, ← Real.exp_add, ← Real.exp_add, Real.one_le_exp_iff]
  nlinarith only [hu, sq_nonneg (u - 5)]

/-- Bound the explicit unsmoothed error by a fourth-degree logarithmic
polynomial times the exponential saving left after division by the difference width. -/
private theorem mangoldt_error_polynomial {X K : ℝ} (hK : 0 < K) (hu : 5 ≤ Real.sqrt (Real.log X))
    (hX : 1 ≤ X)
    (hh :
      let T := larsenPageCutoff X
      larsenHalfError X X T (T - 1) ≤
        K * (1 + Real.log X) ^ 3 * (X * Real.exp (-(1 / 65536 : ℝ) * Real.sqrt (Real.log X)))) :
    larsenMangoldtError X ≤
      (2 * (1 + (Real.log 2)⁻¹) * K + 2 * |Arithmetic.logWeightedMangoldtSum 4| + 4) *
        (1 + Real.log X) ^ 4 *
        (X * Real.exp (-(1 / 131072 : ℝ) * Real.sqrt (Real.log X))) := by
  let u := Real.sqrt (Real.log X)
  let W := 1 + Real.log X
  let B := X * Real.exp (-(1 / 131072 : ℝ) * u)
  let δ := Real.exp (-(1 / 131072 : ℝ) * u)
  let c := 1 + (Real.log 2)⁻¹
  let J := ⌈Real.log X / Real.log 2⌉₊
  let M := Arithmetic.logWeightedMangoldtSum 4
  let T := larsenPageCutoff X
  have huX : X = Real.exp (u ^ 2) := by
    rw [Real.sq_sqrt (Real.log_nonneg hX), Real.exp_log (zero_lt_one.trans_le hX)]
  have hBδ : 1 ≤ B * δ := two_savings_ge_one hu huX
  have hδ₀ : 0 < δ := Real.exp_pos _
  have hδ₁ : δ ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num only) (Real.sqrt_nonneg _))
  have hB₀ : 0 ≤ B := mul_nonneg (zero_le_one.trans hX) hδ₀.le
  have hB₁ : 1 ≤ B := hBδ.trans (mul_le_of_le_one_right hB₀ hδ₁)
  have hWin : 1 ≤ W := le_add_of_nonneg_right (Real.log_nonneg hX)
  have hW₀ := zero_le_one.trans hWin
  have hW₄ : 1 ≤ W ^ 4 := one_le_pow₀ hWin
  have hWW : W ≤ W ^ 4 := by
    rw [pow_succ, mul_comm]
    exact le_mul_of_one_le_right hW₀ (one_le_pow₀ hWin)
  have hc₀ : 0 ≤ c := add_nonneg zero_le_one (inv_nonneg.mpr (Real.log_nonneg (by norm_num only)))
  have hJ : (J : ℝ) ≤ c * W := log_ceiling_le hX
  have hh' : larsenHalfError X X T (T - 1) / δ ≤ K * W ^ 3 * B := by
    have h := div_le_div_of_nonneg_right hh hδ₀.le
    change _ ≤ K * W ^ 3 * (X * Real.exp (-(1 / 65536 : ℝ) * u)) / δ at h
    rw [mul_div_assoc, exp_saving_div_eq X u] at h
    exact h
  have hmain : (J : ℝ) * larsenHalfError X X T (T - 1) / δ ≤ c * K * (W ^ 4 * B) := by
    rw [mul_div_assoc]
    have hm :=
      (mul_le_mul_of_nonneg_left hh' (Nat.cast_nonneg J)).trans
        (mul_le_mul_of_nonneg_right hJ (mul_nonneg (mul_nonneg hK.le (pow_nonneg hW₀ _)) hB₀))
    linarith only [hm]
  have hm₀ : M / δ ≤ |M| * B := by
    calc
      _ ≤ |M| / δ := div_le_div_of_nonneg_right (le_abs_self _) hδ₀.le
      _ = |M| * (1 / δ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ((div_le_iff₀ hδ₀).mpr hBδ) (abs_nonneg _)
  have hm₁ : |M| * B ≤ |M| * (W ^ 4 * B) := by
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hB₀ hW₄) (abs_nonneg _)
  have hdiff : (B + 1) * Real.log X ≤ 2 * (W ^ 4 * B) := by
    have hh :=
      mul_le_mul (by linarith only [hB₁] : B + 1 ≤ 2 * B)
        ((le_add_of_nonneg_left zero_le_one : Real.log X ≤ W).trans hWW) (Real.log_nonneg hX)
        (mul_nonneg (by norm_num only) hB₀)
    linarith only [hh]
  unfold larsenMangoldtError
  dsimp only
  change
    2 * ((J : ℝ) * larsenHalfError X X T (T - 1) + M) / δ + 2 * (B + 1) * Real.log X ≤
      (2 * c * K + 2 * |M| + 4) * W ^ 4 * B
  rw [mul_add, add_div, mul_div_assoc 2, mul_div_assoc 2]
  linarith only [hmain, hm₀, hm₁, hdiff]

/-- Any fixed fourth-degree logarithmic factor is eventually absorbed by
`exp(k sqrt(log X))` for positive `k`. Apply the power-exponential limit after
substituting the square root of the logarithm. -/
private theorem eventually_poly_le_exp_sqrt {K k : ℝ} (hK : 0 ≤ K) (hk : 0 < k) :
    ∀ᶠ X : ℝ in Filter.atTop, K * (1 + Real.log X) ^ 4 ≤ Real.exp (k * Real.sqrt (Real.log X)) := by
  have ht :
    Filter.Tendsto (fun u : ℝ ↦ (16 * K) * (u ^ 8 * Real.exp (-k * u))) Filter.atTop
      (nhds (0 : ℝ)) := by
    have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((8 : ℕ) : ℝ) k hk).const_mul (16 * K)
    rw [mul_zero] at h
    refine h.congr fun u ↦ ?_
    rw [← Real.rpow_natCast]
  have hlog := Real.tendsto_log_atTop.eventually_ge_atTop 1
  refine
    (((ht.comp (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop)).eventually
              (Iio_mem_nhds (zero_lt_one : (0 : ℝ) < 1))).and
          hlog).mono
      ?_
  intro X ⟨h, hL⟩
  let u := Real.sqrt (Real.log X)
  have huL : u ^ 2 = Real.log X := Real.sq_sqrt (zero_le_one.trans hL)
  have hpoly : K * (1 + Real.log X) ^ 4 ≤ (16 * K) * u ^ 8 := by
    rw [← huL]
    have hp : (1 + u ^ 2) ^ 4 ≤ (2 * u ^ 2) ^ 4 :=
      pow_le_pow_left₀ (add_nonneg zero_le_one (sq_nonneg u))
        (by
          rw [huL]; linarith only [hL])
        4
    exact (mul_le_mul_of_nonneg_left hp hK).trans_eq (by ring)
  have hexp : (16 * K) * u ^ 8 ≤ Real.exp (k * u) := by
    have h' : (16 * K) * (u ^ 8 * Real.exp (-k * u)) < 1 := h
    rw [← mul_assoc, neg_mul, Real.exp_neg, ← div_eq_mul_inv] at h'
    exact ((div_lt_iff₀ (Real.exp_pos _)).mp h').le.trans_eq (one_mul _)
  exact hpoly.trans hexp

/-- The small-conductor Mangoldt error is eventually at most
`X exp(-sqrt(log X)/262144)`. Absorb the remaining logarithmic polynomial
using half of the exponent left after removing the smoothing. -/
public theorem larsen_mangoldt_error_exponential :
    ∀ᶠ X : ℝ in Filter.atTop,
      larsenMangoldtError X ≤ X * Real.exp (-(1 / 262144 : ℝ) * Real.sqrt (Real.log X)) := by
  obtain ⟨K, hK, hh⟩ := larsen_half_error_polynomial
  let A := 2 * (1 + (Real.log 2)⁻¹) * K + 2 * |Arithmetic.logWeightedMangoldtSum 4| + 4
  have hA : 0 ≤ A := by
    dsimp only [A]
    exact
      add_nonneg
        (add_nonneg
          (mul_nonneg
            (mul_nonneg (by norm_num only)
              (add_nonneg zero_le_one (inv_nonneg.mpr (Real.log_nonneg (by norm_num only)))))
            hK.le)
          (mul_nonneg (by norm_num only) (abs_nonneg _)))
        (by norm_num only)
  refine
    (((hh.and (eventually_poly_le_exp_sqrt hA (by norm_num only : (0 : ℝ) < 1 / 262144))).and
              ((Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop 5)).and
          (Filter.eventually_ge_atTop (1 : ℝ))).mono
      ?_
  intro X ⟨⟨⟨hhal, hpoly⟩, hu⟩, hX⟩
  let u := Real.sqrt (Real.log X)
  calc
    larsenMangoldtError X ≤ A * (1 + Real.log X) ^ 4 * (X * Real.exp (-(1 / 131072 : ℝ) * u)) :=
      mangoldt_error_polynomial hK hu hX hhal
    _ ≤ Real.exp ((1 / 262144 : ℝ) * u) * (X * Real.exp (-(1 / 131072 : ℝ) * u)) :=
      mul_le_mul_of_nonneg_right hpoly (mul_nonneg (zero_le_one.trans hX) (Real.exp_pos _).le)
    _ = X * Real.exp (-(1 / 262144 : ℝ) * u) := by
      rw [mul_left_comm, ← Real.exp_add]
      congr 2
      ring

/-- For a sufficiently large endpoint, an allowed primitive nonprincipal
conductor at most the Page cutoff has the uniform unsmoothed exponential
bound throughout `[1,X]`. -/
private theorem small_primitive_mangoldt :
    ∀ᶠ X : ℝ in Filter.atTop,
      let T := larsenPageCutoff X
      let E :=
        DirichletLFunction.LogFreeDensity.exceptionalConductorsAtHeight T T
          (1 - (1 / 65536 : ℝ) / Real.log T)
      ∀ (q : Fin T),
        2 ≤ q.val + 1 →
          (∀ e ∈ E, ¬e ∣ q.val + 1) →
          ∀ χ : DirichletCharacter ℂ (q.val + 1),
            χ.IsPrimitive →
              χ ≠ 1 →
              ∀ y : ℝ,
                1 ≤ y →
                  y ≤ X →
                  ‖Arithmetic.characterMangoldtSum y χ‖ ≤
                    X * Real.exp (-(1 / 262144 : ℝ) * Real.sqrt (Real.log X)) := by
  have h₁ :=
    (larsenPageCutoff_tendsto.eventually_ge_atTop 3).and
      (Real.tendsto_log_atTop.eventually_ge_atTop 1)
  refine
    ((larsen_mangoldt_error_exponential.and h₁).and (Filter.eventually_ge_atTop (4 : ℝ))).mono ?_
  intro X ⟨⟨he, hT, hlog⟩, hX⟩ T E q hq hav χ hp hn y hy hyX
  refine (larsen_mangoldt_of_uniform_half χ hX hy hyX ?_).trans he
  intro t ht htX
  have hh :=
    larsen_half_log_of_page hlog ht htX hav hq (dvd_refl _) hp hn (Nat.le_sub_of_add_le hT)
      (Nat.sub_add_cancel ((by decide : 1 ≤ 3).trans hT)).le
  exact
    hh.trans
      (larsen_half_error_le_endpoint ht htX (Nat.succ_le_succ (Nat.zero_le q.val))
        (Nat.succ_le_of_lt q.isLt))

/-- Uniformly bound a totient-normalized sum over any subset of characters.
There are exactly as many complex characters as there are units. -/
private theorem avg_le_of_bound {q : ℕ} [NeZero q] (S : Finset (DirichletCharacter ℂ q))
    (f : DirichletCharacter ℂ q → ℝ) {B : ℝ} (hB : 0 ≤ B) (hf : ∀ χ ∈ S, f χ ≤ B) :
    (∑ χ ∈ S, f χ) / q.totient ≤ B := by
  have hφ : 0 < (q.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos q))
  have hc : S.card ≤ q.totient := by
    rw [← DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q, Nat.card_eq_fintype_card]
    exact Finset.card_le_univ S
  apply (div_le_iff₀ hφ).mpr
  calc
    _ ≤ ∑ χ ∈ S, B := Finset.sum_le_sum hf
    _ = (S.card : ℝ) * B := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) hB).trans_eq (mul_comm _ _)

/-- The number of distinct positive conductor labels at most a real cutoff
is bounded by that cutoff. Compare their zero-based indices with a natural range. -/
private theorem card_finset_of_cutoff {T : ℕ} (S : Finset (Fin T)) {V : ℝ} (hV : 0 ≤ V)
    (hS : ∀ q ∈ S, ((q.val + 1 : ℕ) : ℝ) ≤ V) : (S.card : ℝ) ≤ V := by
  have hs : S.image Fin.val ⊆ Finset.range ⌊V⌋₊ := by
    intro q hq
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hq
    exact Finset.mem_range.mpr ((Nat.le_floor_iff hV).mpr (hS r hr))
  have hc := Finset.card_le_card hs
  rw [Finset.card_image_of_injective _ Fin.val_injective, Finset.card_range] at hc
  exact (Nat.cast_le.mpr hc).trans (Nat.floor_le hV)

/-- At sufficiently large `X`, summing totient-normalized absolute Mangoldt
sums over allowed primitive nonprincipal conductors up to
`exp(sqrt(log X)/524288)` gives at most `X exp(-sqrt(log X)/524288)`.
Evaluation scales may vary by character within `[1,X]`, so the bound applies
to the small-conductor part of the maximum in the sieve mean. -/
public theorem larsen_small_conductor_mean :
    ∀ᶠ X : ℝ in Filter.atTop,
      let T := larsenPageCutoff X
      let E :=
        DirichletLFunction.LogFreeDensity.exceptionalConductorsAtHeight T T
          (1 - (1 / 65536 : ℝ) / Real.log T)
      ∀ (S : Finset (Fin T)) (P : ∀ q : Fin T, Finset (DirichletCharacter ℂ (q.val + 1))),
        (∀ q ∈ S,
            2 ≤ q.val + 1 ∧
              ((q.val + 1 : ℕ) : ℝ) ≤ Real.exp ((1 / 524288 : ℝ) * Real.sqrt (Real.log X)) ∧
              (∀ e ∈ E, ¬e ∣ q.val + 1)) →
          (∀ q ∈ S, ∀ χ ∈ P q, χ.IsPrimitive ∧ χ ≠ 1) →
          ∀ y : (q : Fin T) → DirichletCharacter ℂ (q.val + 1) → ℝ,
            (∀ q ∈ S, ∀ χ ∈ P q, 1 ≤ y q χ ∧ y q χ ≤ X) →
              (∑ q ∈ S,
                  (∑ χ ∈ P q, ‖Arithmetic.characterMangoldtSum (y q χ) χ‖) / (q.val + 1).totient) ≤
                X * Real.exp (-(1 / 524288 : ℝ) * Real.sqrt (Real.log X)) := by
  refine (small_primitive_mangoldt.and (Filter.eventually_ge_atTop (1 : ℝ))).mono ?_
  intro X ⟨h, hX⟩ T E S P hS hP y hy
  let u := Real.sqrt (Real.log X)
  let B := X * Real.exp (-(1 / 262144 : ℝ) * u)
  let V := Real.exp ((1 / 524288 : ℝ) * u)
  have hB : 0 ≤ B := mul_nonneg (zero_le_one.trans hX) (Real.exp_pos _).le
  have hc : (S.card : ℝ) ≤ V :=
    card_finset_of_cutoff S (Real.exp_pos _).le (fun q hq ↦ (hS q hq).2.1)
  calc
    _ ≤ ∑ q ∈ S, B := by
      refine
        Finset.sum_le_sum fun q hq ↦
          avg_le_of_bound (P q) (fun χ ↦ ‖Arithmetic.characterMangoldtSum (y q χ) χ‖) hB ?_
      intro χ hχ
      exact
        h q (hS q hq).1 (hS q hq).2.2 χ (hP q hq χ hχ).1 (hP q hq χ hχ).2 (y q χ) (hy q hq χ hχ).1
          (hy q hq χ hχ).2
    _ = (S.card : ℝ) * B := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ V * B := mul_le_mul_of_nonneg_right hc hB
    _ = _ := by
      dsimp only [V, B, u]
      rw [mul_left_comm, ← Real.exp_add]
      congr 2
      ring

end PseudoPrime.AnalyticNumberTheory.AGP
