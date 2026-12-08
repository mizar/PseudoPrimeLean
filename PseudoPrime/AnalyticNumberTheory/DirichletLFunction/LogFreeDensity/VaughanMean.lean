/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.DirichletLFunction.LogFreeDensity.VaughanTypeIIBound
import PseudoPrime.AnalyticNumberTheory.DirichletLFunction.LogFreeDensity.VaughanTypeI
import PseudoPrime.Analysis.LogarithmicPowerAbsorption
import PseudoPrime.Analysis.ParameterizedThirteenthLogBudget

/-! # Exponential mean bounds for large conductors in Vaughan's identity -/

namespace PseudoPrime.AnalyticNumberTheory.DirichletLFunction.LogFreeDensity

/-- At the minimal admissible cyclic modulus, the dyadic block counts and the
coefficient and Fourier losses cost at most a sixth power of `1 + log X`.
The conductor cap is no larger than the common endpoint. -/
private theorem typeII_log_bound {X Q : ℕ} (hX : 1 ≤ X) (hQ : Q ≤ X) :
    ((Q.log2 : ℝ) + 1) * ((X.log2 : ℝ) + 1) ^ 2 * typeIILogLoss (4 * (X + 1) ^ 2) X ≤
      192 * (1 + Real.log X) ^ 6 := by
  let L := 1 + Real.log (X : ℝ)
  have hx : (1 : ℝ) ≤ X := Nat.one_le_cast.mpr hX
  have hx₀ := zero_lt_one.trans_le hx
  have hl : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg hx
  have hL : 1 ≤ L := le_add_of_nonneg_right hl
  have hL₀ := zero_le_one.trans hL
  have hlog : Real.log (Q : ℝ) ≤ Real.log X := by
    by_cases h : Q = 0
    · simpa only [h, Nat.cast_zero, Real.log_zero] using hl
    · exact Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h)) (Nat.cast_le.mpr hQ)
  have hb (N : ℕ) (h : Real.log (N : ℝ) ≤ Real.log X) : (N.log2 : ℝ) + 1 ≤ 2 * L := by
    have hJ := Analysis.log2_succ_le_three_halves_one_add_log N
    rw [Nat.cast_add, Nat.cast_one] at hJ
    dsimp only [L] at *
    linarith only [hJ, h, hl]
  have h₂ : Real.log (2 : ℝ) ≤ 1 := by
    linarith only [Real.log_le_sub_one_of_pos (by norm_num only : (0 : ℝ) < 2)]
  have h₄ : Real.log (4 : ℝ) ≤ 3 := by
    linarith only [Real.log_le_sub_one_of_pos (by norm_num only : (0 : ℝ) < 4)]
  have hMX : Real.log (2 * (X : ℝ)) ≤ L := by
    rw [Real.log_mul (by norm_num only : (2 : ℝ) ≠ 0) hx₀.ne']
    exact add_le_add h₂ le_rfl
  have hMX₀ : 0 ≤ Real.log (2 * (X : ℝ)) :=
    Real.log_nonneg (one_le_mul_of_one_le_of_one_le (by norm_num only) hx)
  have hDX : 2 + Real.log ((4 * (X + 1) ^ 2 : ℕ) : ℝ) ≤ 8 * L := by
    have h :=
      Real.log_le_log (add_pos hx₀ zero_lt_one) (show (X : ℝ) + 1 ≤ 2 * X by linarith only [hx])
    push_cast only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    rw [Real.log_mul (by norm_num only : (4 : ℝ) ≠ 0) (pow_ne_zero _ (add_pos hx₀ zero_lt_one).ne'),
      Real.log_pow, Nat.cast_ofNat]
    dsimp only [L] at *
    linarith only [h₄, h, hMX, hl]
  have hs : Real.sqrt ((Real.log 4 + 4) * Real.log (2 * (X : ℝ)) * L ^ 3) ≤ 3 * L ^ 2 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨mul_nonneg (by norm_num only) (sq_nonneg _), ?_⟩
    have h :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul (add_le_add h₄ le_rfl) hMX hMX₀ (by norm_num only : (0 : ℝ) ≤ 3 + 4))
        (pow_nonneg hL₀ 3)
    refine h.trans ?_
    nlinarith only [pow_nonneg hL₀ 4]
  have hscale : typeIILogLoss (4 * (X + 1) ^ 2) X ≤ (8 * L) * (3 * L ^ 2) :=
    mul_le_mul hDX hs (Real.sqrt_nonneg _) (mul_nonneg (by norm_num only) hL₀)
  refine
    (mul_le_mul
          (mul_le_mul (hb Q hlog)
            (pow_le_pow_left₀ (add_nonneg (Nat.cast_nonneg _) zero_le_one) (hb X le_rfl) 2)
            (sq_nonneg _) (mul_nonneg (by norm_num only) hL₀))
          hscale
          (mul_nonneg (add_nonneg (by norm_num only) (Real.log_natCast_nonneg _))
            (Real.sqrt_nonneg _))
          (mul_nonneg (mul_nonneg (by norm_num only) hL₀) (sq_nonneg _))).trans_eq
      ?_
  change _ = 192 * L ^ 6
  ring

/-- A fixed sixth power of `1 + log X` is eventually absorbed by any positive
exponential rate on the square-root logarithmic scale. Apply power absorption
at `exp (sqrt (log X))`. -/
private theorem eventually_log6_exp {C δ : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ) :
    ∀ᶠ X : ℕ in Filter.atTop,
      C * (1 + Real.log (X : ℝ)) ^ 6 ≤ Real.exp (δ * Real.sqrt (Real.log X)) := by
  have hcast : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop
  have hu := (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop).comp hcast
  have hexp := Real.tendsto_exp_atTop.comp hu
  refine (hexp.eventually (Analysis.eventually_mul_one_add_log_pow_lt_rpow hC hδ 12)).mono ?_
  intro X h
  let u := Real.sqrt (Real.log (X : ℝ))
  change C * (1 + Real.log (Real.exp u)) ^ 12 < Real.exp u ^ δ at h
  rw [Real.log_exp, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, mul_comm u δ] at h
  have hu₀ : 0 ≤ u := Real.sqrt_nonneg _
  have he : u ^ 2 = Real.log (X : ℝ) := Real.sq_sqrt (Real.log_natCast_nonneg _)
  have hh : 1 + Real.log (X : ℝ) ≤ (1 + u) ^ 2 := by nlinarith only [he, hu₀]
  refine
    (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (add_nonneg zero_le_one (Real.log_natCast_nonneg _)) hh 6) hC).trans
      ?_
  rw [← pow_mul]
  exact h.le

/-- Convert the Type II power saving to an exponential bound once the square root
of the logarithm dominates the chosen rate. -/
private theorem power_saving_le_exp {x a : ℝ} (hx : 1 ≤ x) (ha : 12 * a ≤ Real.sqrt (Real.log x)) :
    x ^ (11 / 12 : ℝ) ≤ x * Real.exp (-a * Real.sqrt (Real.log x)) := by
  have hx₀ := zero_lt_one.trans_le hx
  let u := Real.sqrt (Real.log x)
  have h := mul_le_mul_of_nonneg_right ha (Real.sqrt_nonneg (Real.log x))
  change 12 * a * u ≤ u * u at h
  rw [← pow_two, show u ^ 2 = Real.log x from Real.sq_sqrt (Real.log_nonneg hx)] at h
  change x ^ (11 / 12 : ℝ) ≤ x * Real.exp (-a * u)
  calc
    _ = Real.exp (Real.log x * (11 / 12 : ℝ)) := Real.rpow_def_of_pos hx₀ _
    _ ≤ Real.exp (Real.log x + -a * u) := Real.exp_le_exp.mpr (by linarith only [h])
    _ = _ := by rw [Real.exp_add, Real.exp_log hx₀]

/-- The Type II term of the Mangoldt sum at the real endpoint `y`.
Sum the Mangoldt coefficient above `V` and the Möbius coefficient above `U`
over products bounded by `floor y`, with the character applied to both variables. -/
@[expose]
public noncomputable def vaughanTypeIIPrefix {q : ℕ} (χ : DirichletCharacter ℂ q) (y : ℝ)
    (U V : ℕ) : ℂ :=
  ∑ d ∈ Finset.Ioc V ⌊y⌋₊,
    ((ArithmeticFunction.vonMangoldt d : ℂ) * χ d) *
      ∑ m ∈ Finset.Ioc U (⌊y⌋₊ / d), (Arithmetic.vaughanTypeII U m : ℂ) * χ m

/-- For large `X`, the totient-normalized Type II mean above conductors
`exp (a * sqrt (log X))` is at most `X * exp (-(a/2) * sqrt (log X))`.
The conductor cap and the variable cutoffs are in the Larsen power ranges.
Each primitive character may use its own endpoint at least one and with floor at most `X`. -/
public theorem vaughanII_mean_exp {a : ℝ} (ha : 0 < a) :
    ∀ᶠ X : ℕ in Filter.atTop,
      ∀ {S : Finset ℕ} {Q U V W : ℕ},
        (Q : ℝ) ≤ (X : ℝ) ^ (2 / 5 : ℝ) →
          0 < W →
          W ≤ U →
          W ≤ V →
          (X : ℝ) ^ (1 / 6 : ℝ) / 2 ≤ W →
          (∀ q ∈ S, 1 < q ∧ Real.exp (a * Real.sqrt (Real.log X)) < (q : ℝ) ∧ q ≤ Q) →
          ∀ y : (q : ℕ) → DirichletCharacter ℂ q → ℝ,
            (∀ q ∈ S, ∀ χ ∈ primitiveCharacters q, 1 ≤ y q χ ∧ ⌊y q χ⌋₊ ≤ X) →
              (∑ q ∈ S,
                  (∑ χ ∈ primitiveCharacters q, ‖vaughanTypeIIPrefix χ (y q χ) U V‖) /
                    (q.totient : ℝ)) ≤
                (X : ℝ) * Real.exp (-(a / 2) * Real.sqrt (Real.log X)) := by
  have hcast : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop
  have hu := (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop).comp hcast
  refine
    ((eventually_log6_exp (C := 21504) (by norm_num only) (half_pos ha)).and
          ((hu.eventually_ge_atTop (12 * a)).and (Filter.eventually_ge_atTop (1 : ℕ)))).mono
      ?_
  intro X ⟨hlog, huX, hX⟩ S Q U V W hQ hW hWU hWV hWX hS y hy
  let u := Real.sqrt (Real.log (X : ℝ))
  let P := ⌊Real.exp (a * u)⌋₊ + 1
  let D : ℕ := 4 * (X + 1) ^ 2
  let : NeZero D := ⟨Nat.ne_of_gt (Nat.mul_pos (by decide) (Nat.pow_pos (Nat.succ_pos X)))⟩
  have hx : (1 : ℝ) ≤ X := Nat.one_le_cast.mpr hX
  have hQX : Q ≤ X :=
    Nat.cast_le.mp
      (hQ.trans
        ((Real.rpow_le_rpow_of_exponent_le hx (by norm_num only : (2 / 5 : ℝ) ≤ 1)).trans_eq
          (Real.rpow_one _)))
  have hPq (q : ℕ) (hq : q ∈ S) : P ≤ q := by
    have h := (Nat.floor_lt (Real.exp_pos _).le).mpr (hS q hq).2.1
    exact Nat.succ_le_of_lt h
  have hP : Real.exp (a * u) ≤ (P : ℝ) := by
    dsimp only [P]
    rw [Nat.cast_add, Nat.cast_one]
    exact (Nat.lt_floor_add_one _).le
  have hhy : ∀ q ∈ S, ∀ χ ∈ primitiveCharacters q, 0 < ⌊y q χ⌋₊ ∧ ⌊y q χ⌋₊ ≤ X := by
    intro q hq χ hχ
    obtain ⟨hl, hr⟩ := hy q hq χ hχ
    exact
      ⟨(Nat.le_floor_iff (zero_le_one.trans hl)).mpr (by simpa only [Nat.cast_one] using hl), hr⟩
  have hB : 0 ≤ 16 * (X : ℝ) / P + 96 * (X : ℝ) ^ (11 / 12 : ℝ) :=
    add_nonneg (div_nonneg (mul_nonneg (by norm_num only) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
      (mul_nonneg (by norm_num only) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  have hMain :=
    vaughanII_mean_power (D := D) le_rfl hX (Nat.succ_pos _) hW hWU hWV hWX hQ S
      (fun q hq ↦ ⟨(hS q hq).1, hPq q hq, (hS q hq).2.2⟩) (fun q χ ↦ ⌊y q χ⌋₊) hhy
  change _ ≤ (X : ℝ) * Real.exp (-(a / 2) * u)
  refine hMain.trans ((mul_le_mul_of_nonneg_right (typeII_log_bound hX hQX) hB).trans ?_)
  have hb :
    16 * (X : ℝ) / P + 96 * (X : ℝ) ^ (11 / 12 : ℝ) ≤ 112 * ((X : ℝ) * Real.exp (-a * u)) := by
    have hp : 16 * (X : ℝ) / P ≤ 16 * ((X : ℝ) * Real.exp (-a * u)) := by
      refine
        (div_le_div_of_nonneg_left (mul_nonneg (by norm_num only) (Nat.cast_nonneg _))
              (Real.exp_pos _) hP).trans_eq
          ?_
      rw [div_eq_mul_inv, ← Real.exp_neg, neg_mul]
      ring
    exact
      (add_le_add hp
            (mul_le_mul_of_nonneg_left (power_saving_le_exp hx huX)
              (by norm_num only : (0 : ℝ) ≤ 96))).trans_eq
        (by ring)
  calc
    _ ≤ (192 * (1 + Real.log (X : ℝ)) ^ 6) * (112 * ((X : ℝ) * Real.exp (-a * u))) :=
      mul_le_mul_of_nonneg_left hb
        (mul_nonneg (by norm_num only)
          (pow_nonneg (add_nonneg zero_le_one (Real.log_natCast_nonneg _)) _))
    _ = (21504 * (1 + Real.log (X : ℝ)) ^ 6) * ((X : ℝ) * Real.exp (-a * u)) := by ring
    _ ≤ Real.exp ((a / 2) * u) * ((X : ℝ) * Real.exp (-a * u)) :=
      mul_le_mul_of_nonneg_right hlog (mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le)
    _ = (X : ℝ) * (Real.exp ((a / 2) * u) * Real.exp (-a * u)) := by ring
    _ = _ := by
      rw [← Real.exp_add]
      congr 2
      ring

/-- The mean of the absolute Mangoldt sums is bounded by the sum of the two
absolute Vaughan means, by the triangle inequality and nonnegative totient weights. -/
private theorem vaughan_mean_split {S : Finset ℕ} (U V : ℕ)
    (y : (q : ℕ) → DirichletCharacter ℂ q → ℝ) :
    (∑ q ∈ S,
        (∑ χ ∈ primitiveCharacters q, ‖Arithmetic.characterMangoldtSum (y q χ) χ‖) /
          (q.totient : ℝ)) ≤
      (∑ q ∈ S,
          (∑ χ ∈ primitiveCharacters q, ‖vaughanTypeIPrefix χ (y q χ) U V‖) / (q.totient : ℝ)) +
        (∑ q ∈ S,
          (∑ χ ∈ primitiveCharacters q, ‖vaughanTypeIIPrefix χ (y q χ) U V‖) /
            (q.totient : ℝ)) := by
  have hb (q : ℕ) (χ : DirichletCharacter ℂ q) :
    ‖Arithmetic.characterMangoldtSum (y q χ) χ‖ ≤
      ‖vaughanTypeIPrefix χ (y q χ) U V‖ + ‖vaughanTypeIIPrefix χ (y q χ) U V‖ := by
    rw [vaughan_prefix_split χ (y q χ) U V]
    exact norm_add_le _ _
  simp only [← Finset.sum_add_distrib, ← add_div]
  exact
    Finset.sum_le_sum fun q _ ↦
      div_le_div_of_nonneg_right (Finset.sum_le_sum fun χ _ ↦ hb q χ) (Nat.cast_nonneg _)

/-- Bound the totient-normalized Mangoldt mean for primitive characters with
conductors between `exp (a * sqrt (log X))` (excluded) and `X^(2/5)`. For any
positive `a` and all sufficiently large `X), the mean is at most
`X * exp (-(a/4) * sqrt (log X))`. Choose both Vaughan cutoffs as
`floor (X^(1/6))` and combine the Type I and Type II bounds. -/
public theorem vaughan_large_conductor_mean {a : ℝ} (ha : 0 < a) :
    ∀ᶠ X : ℕ in Filter.atTop,
      ∀ {S : Finset ℕ} {Q : ℕ},
        (Q : ℝ) ≤ (X : ℝ) ^ (2 / 5 : ℝ) →
          (∀ q ∈ S, 1 < q ∧ Real.exp (a * Real.sqrt (Real.log X)) < (q : ℝ) ∧ q ≤ Q) →
          ∀ y : (q : ℕ) → DirichletCharacter ℂ q → ℝ,
            (∀ q ∈ S, ∀ χ ∈ primitiveCharacters q, 1 ≤ y q χ ∧ ⌊y q χ⌋₊ ≤ X) →
              (∑ q ∈ S,
                  (∑ χ ∈ primitiveCharacters q, ‖Arithmetic.characterMangoldtSum (y q χ) χ‖) /
                    (q.totient : ℝ)) ≤
                (X : ℝ) * Real.exp (-(a / 4) * Real.sqrt (Real.log X)) := by
  have hcast : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop
  have hs := (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop).comp hcast
  have ht := (tendsto_rpow_atTop (by norm_num only : (0 : ℝ) < 1 / 6)).comp hcast
  have hW := ht.eventually_ge_atTop 2
  refine
    ((typeI_mean_exp (a / 2)).and
          ((vaughanII_mean_exp ha).and (hW.and (hs.eventually_ge_atTop (4 / a))))).mono
      ?_
  intro X ⟨hI, hII, hWX, hsX⟩ S Q hQ hS y hy
  let t := (X : ℝ) ^ (1 / 6 : ℝ)
  let W := ⌊t⌋₊
  change 2 ≤ t at hWX
  have ht₀ := (by norm_num only : (0 : ℝ) ≤ 2).trans hWX
  have hW₁ : 0 < W :=
    (Nat.le_floor_iff ht₀).mpr
      (by
        rw [Nat.cast_one]
        exact (by norm_num only : (1 : ℝ) ≤ 2).trans hWX)
  have hWL : t / 2 ≤ (W : ℝ) := by
    have hf := Nat.lt_floor_add_one t
    change t < (W : ℝ) + 1 at hf
    linarith only [hf, hWX]
  have hWR : (W : ℝ) ≤ t := Nat.floor_le ht₀
  refine
    (vaughan_mean_split W W y).trans
      ((add_le_add
            (hI hQ hWR hWR (fun q hq ↦ ⟨(hS q hq).1, (hS q hq).2.2⟩) y
              (fun q hq χ hχ ↦ (hy q hq χ hχ).2))
            (hII hQ hW₁ le_rfl le_rfl hWL hS y hy)).trans
        ?_)
  let u := Real.sqrt (Real.log (X : ℝ))
  have hu₁ : 1 ≤ (a / 4) * u := by
    have hh := mul_le_mul_of_nonneg_left hsX (div_nonneg ha.le (by norm_num only : (0 : ℝ) ≤ 4))
    change (a / 4) * (4 / a) ≤ (a / 4) * u at hh
    have he : (a / 4) * (4 / a) = 1 := by
      rw [div_mul_div_comm, mul_comm (4 : ℝ) a, div_self (mul_ne_zero ha.ne' (by norm_num only))]
    rwa [he] at hh
  have hu₂ : 2 ≤ Real.exp ((a / 4) * u) := by linarith only [Real.add_one_le_exp ((a / 4) * u), hu₁]
  change
    (X : ℝ) * Real.exp (-(a / 2) * u) + (X : ℝ) * Real.exp (-(a / 2) * u) ≤
      (X : ℝ) * Real.exp (-(a / 4) * u)
  calc
    _ = 2 * ((X : ℝ) * Real.exp (-(a / 2) * u)) := by ring
    _ ≤ Real.exp ((a / 4) * u) * ((X : ℝ) * Real.exp (-(a / 2) * u)) :=
      mul_le_mul_of_nonneg_right hu₂ (mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le)
    _ = (X : ℝ) * (Real.exp ((a / 4) * u) * Real.exp (-(a / 2) * u)) := by ring
    _ = _ := by
      rw [← Real.exp_add]
      congr 2
      ring

end PseudoPrime.AnalyticNumberTheory.DirichletLFunction.LogFreeDensity
