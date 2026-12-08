/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.AGP.LarsenHalfScale
public import PseudoPrime.AnalyticNumberTheory.Arithmetic.CharacterLogIntegral
import PseudoPrime.AnalyticNumberTheory.Arithmetic.LogHalfScaleRecovery

/-! # Removing logarithmic smoothing from the Larsen small-conductor estimate -/

namespace PseudoPrime.AnalyticNumberTheory.AGP

/-- A uniform half-scale difference bound controls the full logarithmic
sum up to the endpoint. Iterate halving at most `J` times and bound the
final scale by the unsigned logarithmic sum at four. -/
private theorem logSum_le_dyadic_bound {q : ℕ} (χ : DirichletCharacter ℂ q) {X B : ℝ}
    (hB : 0 ≤ B) (hstep : ∀ y : ℝ, 4 ≤ y → y ≤ X →
      ‖Arithmetic.characterLogWeightedSum y χ -
        Arithmetic.characterLogWeightedSum (y / 2) χ‖ ≤ B)
    (J : ℕ) {y : ℝ} (hy : 0 < y) (hyX : y ≤ X) (hyJ : y ≤ (2 : ℝ) ^ J) :
    ‖Arithmetic.characterLogWeightedSum y χ‖ ≤
      (J : ℝ) * B + Arithmetic.logWeightedMangoldtSum 4 := by
  have small {z : ℝ} (hz : 0 < z) (hz₄ : z ≤ 4) (j : ℕ) :
      ‖Arithmetic.characterLogWeightedSum z χ‖ ≤
        (j : ℝ) * B + Arithmetic.logWeightedMangoldtSum 4 :=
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
      _ ≤ ‖Arithmetic.characterLogWeightedSum y χ -
            Arithmetic.characterLogWeightedSum (y / 2) χ‖ +
          ‖Arithmetic.characterLogWeightedSum (y / 2) χ‖ := by
        conv_lhs => rw [← sub_add_cancel (Arithmetic.characterLogWeightedSum y χ)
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
private theorem norm_mangoldt_le_of_log_bound {q : ℕ} (χ : DirichletCharacter ℂ q)
    {X D y δ : ℝ} (hy : 1 ≤ y) (hyX : y ≤ X) (hδ : 0 < δ)
    (hlog : ∀ t : ℝ, 0 < t → t ≤ X → ‖Arithmetic.characterLogWeightedSum t χ‖ ≤ D) :
    ‖Arithmetic.characterMangoldtSum y χ‖ ≤
      2 * D / δ + 2 * (X * δ + 1) * Real.log X := by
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
  have hfloor := (interval_floor_length ha.le hay.le).trans
    (add_le_add (hd.trans (mul_le_mul_of_nonneg_right hyX hδ.le)) le_rfl)
  have hf := mul_le_mul hfloor (Real.log_le_log hy₀ hyX) (Real.log_nonneg hy)
    (add_nonneg (mul_nonneg (hy₀.le.trans hyX) hδ.le) zero_le_one)
  have ht := Arithmetic.norm_characterMangoldt_le_log_difference χ ha hay
  rw [hr] at ht
  have hn := (norm_sub_le (Arithmetic.characterLogWeightedSum y χ)
    (Arithmetic.characterLogWeightedSum a χ)).trans
      (add_le_add (hlog y hy₀ hyX) (hlog a ha (hay.le.trans hyX)))
  have hnorm : ‖Arithmetic.characterLogWeightedSum y χ -
      Arithmetic.characterLogWeightedSum a χ‖ / δ ≤ 2 * D / δ :=
    div_le_div_of_nonneg_right (hn.trans_eq (by ring)) hδ.le
  have hi := Arithmetic.norm_characterMangoldt_interval χ ha.le hay.le
  calc
    _ ≤ ‖Arithmetic.characterMangoldtSum y χ - Arithmetic.characterMangoldtSum a χ‖ +
        ‖Arithmetic.characterMangoldtSum a χ‖ := by
      conv_lhs => rw [← sub_add_cancel (Arithmetic.characterMangoldtSum y χ)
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
@[expose] public noncomputable def larsenMangoldtError (X : ℝ) : ℝ :=
  let T := larsenPageCutoff X
  let J := ⌈Real.log X / Real.log 2⌉₊
  let δ := Real.exp (-(1 / 131072 : ℝ) * Real.sqrt (Real.log X))
  let D := (J : ℝ) * larsenHalfError X X T (T - 1) + Arithmetic.logWeightedMangoldtSum 4
  2 * D / δ + 2 * (X * δ + 1) * Real.log X

/-- Convert the uniform half-scale bound for a character to the explicit
unsmoothed bound throughout `[1,X]`, provided `X ≥ 4`. -/
public theorem larsen_mangoldt_of_uniform_half {q : ℕ} (χ : DirichletCharacter ℂ q) {X y : ℝ}
    (hX : 4 ≤ X) (hy : 1 ≤ y) (hyX : y ≤ X)
    (hhalf : ∀ t : ℝ, 4 ≤ t → t ≤ X →
      ‖Arithmetic.characterLogWeightedSum t χ -
        Arithmetic.characterLogWeightedSum (t / 2) χ‖ ≤
          larsenHalfError X X (larsenPageCutoff X) (larsenPageCutoff X - 1)) :
    ‖Arithmetic.characterMangoldtSum y χ‖ ≤ larsenMangoldtError X := by
  have hB := (norm_nonneg _).trans (hhalf 4 le_rfl hX)
  have hpow := le_two_pow_ceil_log ((by norm_num only : (0 : ℝ) < 4).trans_le hX)
  exact norm_mangoldt_le_of_log_bound χ hy hyX (Real.exp_pos _)
    (fun t ht htX ↦ logSum_le_dyadic_bound χ hB hhalf _ ht htX (htX.trans hpow))

/-- For sufficiently large distribution endpoint `X`, select one exceptional
prime before trimming the sets. For any retained slope times a coprime sieve
modulus, its primitive nonprincipal characters with conductor at most the Page
cutoff satisfy the same unsmoothed Mangoldt bound throughout `[1,X]`. -/
public theorem larsen_mangoldt_for_sieve_moduli :
    ∀ᶠ X : ℝ in Filter.atTop,
      let T := larsenPageCutoff X
      ∀ P S : Finset ℕ, (∀ p ∈ P, p.Prime) → (∀ p ∈ S, p.Prime) →
      ∃ j, j.Prime ∧
        ∀ Q ⊆ P, j ∉ Q → ∀ d : ℕ, d ∣ Q.prod id → ∀ a : ℕ, j.Coprime a →
        ∀ q : Fin T, 2 ≤ q.val + 1 →
          q.val + 1 ∣ (4 * (S.erase j).prod id * Q.prod id * d) * a →
            ∀ χ : DirichletCharacter ℂ (q.val + 1), χ.IsPrimitive → χ ≠ 1 →
              ∀ y : ℝ, 1 ≤ y → y ≤ X →
                ‖Arithmetic.characterMangoldtSum y χ‖ ≤ larsenMangoldtError X := by
  refine (larsen_log_for_sieve_moduli.and (Filter.eventually_ge_atTop (4 : ℝ))).mono ?_
  intro X ⟨hs, hX⟩ T P S hP hS
  obtain ⟨j, hj, hjhalf⟩ := hs P S hP hS
  refine ⟨j, hj, fun Q hQ hjQ d hd a ha q hq hdiv χ hp hn y hy hyX ↦ ?_⟩
  exact larsen_mangoldt_of_uniform_half χ hX hy hyX fun t ht htX ↦
    (hjhalf Q hQ hjQ d hd a ha q hq hdiv χ hp hn t ht htX).trans
      (larsen_half_error_le_endpoint ht htX (Nat.succ_le_succ (Nat.zero_le q.val))
        (Nat.succ_le_of_lt q.isLt))

end PseudoPrime.AnalyticNumberTheory.AGP
