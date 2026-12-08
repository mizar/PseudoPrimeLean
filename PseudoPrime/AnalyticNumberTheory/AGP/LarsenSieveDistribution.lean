/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.AGP.LarsenPrimeDistribution
import PseudoPrime.AnalyticNumberTheory.Arithmetic.ReciprocalTotientMean
import PseudoPrime.Analysis.LogarithmicPowerAbsorption

/-! # Relative prime distribution on Larsen sieve intervals -/

namespace PseudoPrime.AnalyticNumberTheory.AGP

/-- The explicit error budget for one affine prime distribution estimate at ambient
endpoint `X` and modulus cutoff `Q`. The three terms bound missing Euler factors,
prime powers, and the nonprincipal character mean. -/
@[expose]
public noncomputable def larsenPrimeBudget (X Q : ℕ) : ℝ :=
  6 *
    ((Q : ℝ) ^ 2 * Real.log X + 36 * (Q : ℝ) * Real.sqrt X +
      4 * (1 + Real.log Q) * ((X : ℝ) * Real.exp (-(1 / 4194304 : ℝ) * Real.sqrt (Real.log X))))

/-- Each term of the affine prime error budget is nonnegative for natural endpoints and cutoffs. -/
private theorem prime_budget_nonneg (X Q : ℕ) : 0 ≤ larsenPrimeBudget X Q :=
  mul_nonneg (by norm_num only)
    (add_nonneg
      (add_nonneg (mul_nonneg (sq_nonneg _) (Real.log_natCast_nonneg _))
        (mul_nonneg (mul_nonneg (by norm_num only) (Nat.cast_nonneg _)) (Real.sqrt_nonneg _)))
      (mul_nonneg
        (mul_nonneg (by norm_num only) (add_nonneg zero_le_one (Real.log_natCast_nonneg _)))
        (mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le)))

/-- The totient ratios for any set of positive multipliers with `A * d ≤ Q` sum to at
most `4 * (1 + log Q)`. Apply the reciprocal-totient bound to the multiples of `A`. -/
private theorem normalized_totient_multiples_le {A Q : ℕ} (hA : 0 < A) (D : Finset ℕ)
    (hD : ∀ d ∈ D, 0 < d ∧ A * d ≤ Q) :
    (∑ d ∈ D, (A.totient : ℝ) / ((A * d).totient : ℝ)) ≤ 4 * (1 + Real.log Q) := by
  have hφ : (0 : ℝ) < A.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hA)
  have hi : Set.InjOn (fun d : ℕ ↦ A * d) D := fun _ _ _ _ h ↦ Nat.eq_of_mul_eq_mul_left hA h
  have hs : D.image (fun d ↦ A * d) ⊆ (Finset.Icc 1 Q).filter (fun q ↦ A ∣ q) := by
    intro q hq
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hq
    exact
      Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hA (hD d hd).1, (hD d hd).2⟩, dvd_mul_right A d⟩
  have he :
    (∑ d ∈ D, (A.totient : ℝ) / ((A * d).totient : ℝ)) =
      (A.totient : ℝ) * ∑ d ∈ D, 1 / ((A * d).totient : ℝ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ (mul_one_div _ _).symm
  rw [he, ← Finset.sum_image (f := fun q : ℕ ↦ 1 / (q.totient : ℝ)) hi]
  have h :=
    Finset.sum_le_sum_of_subset_of_nonneg (f := fun q : ℕ ↦ 1 / (q.totient : ℝ)) hs
      (fun q _ _ ↦ one_div_nonneg.mpr (Nat.cast_nonneg q.totient))
  exact
    (mul_le_mul_of_nonneg_left (h.trans (Arithmetic.inv_totient_multiples_le hA)) hφ.le).trans_eq
      (by rw [mul_comm, div_mul_cancel₀ _ hφ.ne'])

/-- For each reduced progression of a fixed affine form `A * t + B`, center its
prime count at the actual count of prime values on `(L,U]`, multiplied by
`φ(A) / φ(A * d)`. The total error follows from the ambient estimates for the
progression moduli and for the base modulus `A`, all outside the exceptional set. -/
public theorem larsen_affine_prime_self_mean :
    ∀ᶠ X : ℕ in Filter.atTop,
      let T := larsenPageCutoff (X : ℝ)
      let E :=
        DirichletLFunction.LogFreeDensity.exceptionalConductorsAtHeight T T
          (1 - (1 / 65536 : ℝ) / Real.log T)
      ∀ {A B L U Q : ℕ} (D : Finset ℕ),
        0 < A →
          L ≤ U →
          2 ≤ A * L + B →
          A * U + B ≤ X →
          (Q : ℝ) ≤ (X : ℝ) ^ (2 / 5 : ℝ) →
          A ≤ Q →
          (∀ e ∈ E, ¬e ∣ A) →
          B.Coprime A →
          (∀ d ∈ D, 0 < d ∧ A * d ≤ Q ∧ ∀ e ∈ E, ¬e ∣ A * d) →
          ∀ r : ℕ → ℕ,
            (∀ d ∈ D, (A * r d + B).Coprime (A * d)) →
              (∑ d ∈ D,
                  |(((Finset.Ioc L U).filter (fun t ↦ (A * t + B).Prime ∧ t % d = r d % d)).card :
                        ℝ) -
                      ((A.totient : ℝ) / ((A * d).totient : ℝ)) *
                        (((Finset.Ioc L U).filter (fun t ↦ (A * t + B).Prime)).card : ℝ)|) ≤
                (1 + 4 * (1 + Real.log Q)) * larsenPrimeBudget X Q := by
  refine larsen_affine_prime_relative_mean.mono ?_
  intro X h T E A B L U Q D hA hLU hL hU hQ hAQ hAE hBA hD r hr
  let V d := (((Finset.Ioc L U).filter (fun t ↦ (A * t + B).Prime ∧ t % d = r d % d)).card : ℝ)
  let N := (((Finset.Ioc L U).filter (fun t ↦ (A * t + B).Prime)).card : ℝ)
  let G :=
    (primeCountInProgression (A * U + B) 1 0 : ℝ) - (primeCountInProgression (A * L + B) 1 0 : ℝ)
  let w d := (A.totient : ℝ) / ((A * d).totient : ℝ)
  let K := larsenPrimeBudget X Q
  have hφ : (A.totient : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hA).ne'
  have hw (d : ℕ) : 0 ≤ w d := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hpart : (∑ d ∈ D, |V d - G / ((A * d).totient : ℝ)|) ≤ K := h D hA hLU hL hU hQ hD r hr
  have hbase : |N - G / (A.totient : ℝ)| ≤ K := by
    have hb :=
      h (A := A) (B := B) (L := L) (U := U) (Q := Q) {1} hA hLU hL hU hQ
        (fun d hd ↦ by
          rw [Finset.mem_singleton.mp hd, Nat.mul_one]
          exact ⟨Nat.zero_lt_one, hAQ, hAE⟩)
        (fun _ ↦ 0)
        (fun d hd ↦ by
          rw [Finset.mem_singleton.mp hd, Nat.mul_one, Nat.mul_zero, zero_add]
          exact hBA)
    simpa only [Finset.sum_singleton, Nat.mod_one, true_and, and_true, Nat.mul_one, N, G, K,
      larsenPrimeBudget] using hb
  have hp (d : ℕ) : |V d - w d * N| ≤ |V d - G / ((A * d).totient : ℝ)| + w d * K := by
    have he : w d * (G / (A.totient : ℝ)) = G / ((A * d).totient : ℝ) := by
      dsimp only [w]
      rw [div_mul_div_comm, mul_comm ((A * d).totient : ℝ) (A.totient : ℝ), mul_div_mul_left _ _ hφ]
    rw [show V d - w d * N = (V d - G / ((A * d).totient : ℝ)) - w d * (N - G / (A.totient : ℝ)) by
        rw [mul_sub, he]; ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (hw d)]
    exact add_le_add_right (mul_le_mul_of_nonneg_left hbase (hw d)) _
  calc
    _ ≤ ∑ d ∈ D, (|V d - G / ((A * d).totient : ℝ)| + w d * K) := Finset.sum_le_sum fun d _ ↦ hp d
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul]
      exact
        (add_le_add hpart
              (mul_le_mul_of_nonneg_right
                (normalized_totient_multiples_le hA D (fun d hd ↦ ⟨(hD d hd).1, (hD d hd).2.1⟩))
                (prime_budget_nonneg X Q))).trans_eq
          (by ring)

/-- When `Q ≤ X^(2/5)`, bound the normalized prime-count error by a logarithmic
factor times a power saving and a subexponential saving in `X`. -/
private theorem prime_budget_coarse {X Q : ℕ} (hX : 1 ≤ X) (hQ : (Q : ℝ) ≤ (X : ℝ) ^ (2 / 5 : ℝ)) :
    (1 + 4 * (1 + Real.log Q)) * larsenPrimeBudget X Q ≤
      1200 * (1 + Real.log X) ^ 2 *
        ((X : ℝ) ^ (9 / 10 : ℝ) +
          (X : ℝ) * Real.exp (-(1 / 4194304 : ℝ) * Real.sqrt (Real.log X))) := by
  let x : ℝ := X
  let l := 1 + Real.log x
  let p := x ^ (9 / 10 : ℝ)
  let z := x * Real.exp (-(1 / 4194304 : ℝ) * Real.sqrt (Real.log x))
  have hx : 1 ≤ x := Nat.one_le_cast.mpr hX
  have hx₀ := zero_lt_one.trans_le hx
  have hl : 1 ≤ l := le_add_of_nonneg_right (Real.log_nonneg hx)
  have hl₀ := zero_le_one.trans hl
  have hp : 0 ≤ p := Real.rpow_nonneg hx₀.le _
  have hz : 0 ≤ z := mul_nonneg hx₀.le (Real.exp_pos _).le
  have hlogQ : Real.log Q ≤ Real.log x := by
    by_cases h : Q = 0
    · simpa only [h, Nat.cast_zero, Real.log_zero] using Real.log_nonneg hx
    · apply Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h))
      exact
        hQ.trans
          ((Real.rpow_le_rpow_of_exponent_le hx (by norm_num only : (2 / 5 : ℝ) ≤ 1)).trans_eq
            (Real.rpow_one _))
  have h₁ : (Q : ℝ) ^ 2 * Real.log x ≤ l * p := by
    have hu := pow_le_pow_left₀ (Nat.cast_nonneg Q) hQ 2
    have he : (x ^ (2 / 5 : ℝ)) ^ 2 = x ^ (4 / 5 : ℝ) := by
      rw [← Real.rpow_ofNat, ← Real.rpow_mul hx₀.le]
      norm_num only
    change (Q : ℝ) ^ 2 ≤ (x ^ (2 / 5 : ℝ)) ^ 2 at hu
    rw [he] at hu
    exact
      (mul_le_mul
            (hu.trans
              (Real.rpow_le_rpow_of_exponent_le hx (by norm_num only : (4 / 5 : ℝ) ≤ 9 / 10)))
            (le_add_of_nonneg_left zero_le_one) (Real.log_nonneg hx) hp).trans_eq
        (mul_comm _ _)
  have h₂ : (Q : ℝ) * Real.sqrt x ≤ p := by
    rw [Real.sqrt_eq_rpow]
    refine (mul_le_mul_of_nonneg_right hQ (Real.rpow_nonneg hx₀.le _)).trans_eq ?_
    change x ^ (2 / 5 : ℝ) * x ^ (1 / 2 : ℝ) = p
    rw [← Real.rpow_add hx₀]
    norm_num only [p]
  have h₃ :
    (Q : ℝ) ^ 2 * Real.log x + 36 * (Q : ℝ) * Real.sqrt x + 4 * (1 + Real.log Q) * z ≤
      37 * l * p + 4 * l * z := by
    have hu := mul_le_mul_of_nonneg_left h₂ (by norm_num only : (0 : ℝ) ≤ 36)
    have hv := le_mul_of_one_le_left hp hl
    have hw :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (add_le_add_right hlogQ 1) (by norm_num only : (0 : ℝ) ≤ 4)) hz
    nlinarith only [h₁, hu, mul_le_mul_of_nonneg_left hv (by norm_num only : (0 : ℝ) ≤ 36), hw]
  have h₄ : 1 + 4 * (1 + Real.log Q) ≤ 5 * l := by
    dsimp only [l] at *
    linarith only [hlogQ, Real.log_nonneg hx]
  have hn : 0 ≤ larsenPrimeBudget X Q := prime_budget_nonneg X Q
  change _ ≤ 1200 * l ^ 2 * (p + z)
  refine
    (mul_le_mul h₄ (mul_le_mul_of_nonneg_left h₃ (by norm_num only)) hn
          (mul_nonneg (by norm_num only) hl₀)).trans
      ?_
  nlinarith only [mul_nonneg (sq_nonneg l) hp, mul_nonneg (sq_nonneg l) hz]

/-- For every fixed `n`, the normalized prime-count budget is eventually at most
`U / log U ^ n` if `X` exceeds `U` by at most the stated subexponential factor.
Both savings at `X` survive the change of scale, then absorb the logarithmic factors. -/
public theorem eventually_prime_budget_at_length (n : ℕ) :
    ∀ᶠ U : ℝ in Filter.atTop,
      ∀ {X Q : ℕ},
        U ≤ (X : ℝ) →
          (X : ℝ) ≤ U * Real.exp ((1 / 16777216 : ℝ) * Real.sqrt (Real.log U)) →
          (Q : ℝ) ≤ (X : ℝ) ^ (2 / 5 : ℝ) →
          (1 + 4 * (1 + Real.log Q)) * larsenPrimeBudget X Q ≤ U / Real.log U ^ n := by
  let c : ℝ := 1 / 4194304
  have hc : 0 < c := by norm_num only [c]
  have hs := Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop
  have he := Real.tendsto_exp_atTop.comp hs
  have ha :=
    he.eventually
      (Analysis.eventually_mul_one_add_log_pow_lt_rpow (C := 9600) (by norm_num only) (half_pos hc)
        (2 * (n + 2)))
  filter_upwards [ha, hs.eventually_ge_atTop (10 * c), Filter.eventually_gt_atTop (1 : ℝ)] with U
    ha' hsU hU X Q hUX hXU hQ
  let x : ℝ := X
  let u := Real.sqrt (Real.log U)
  let B := U * Real.exp (-(c / 2) * u)
  have hc4 : c / 4 = (1 / 16777216 : ℝ) := by norm_num only [c]
  rw [← hc4] at hXU
  change 10 * c ≤ u at hsU
  have hu : 0 ≤ u := Real.sqrt_nonneg (Real.log U)
  have hU₀ := zero_lt_one.trans hU
  have hx := hU.trans_le hUX
  have hx₀ := zero_lt_one.trans hx
  have hl := Real.log_pos hU
  have hlog : Real.log U ≤ Real.log x := Real.log_le_log hU₀ hUX
  have hcu : 0 ≤ c * u := mul_nonneg hc.le hu
  have hstep : 10 * c * u ≤ Real.log U := by
    calc
      _ ≤ u * u := mul_le_mul_of_nonneg_right hsU hu
      _ = _ := by rw [← pow_two, show u ^ 2 = Real.log U from Real.sq_sqrt hl.le]
  have hlog₂ : Real.log x ≤ 2 * Real.log U := by
    have h := Real.log_le_log hx₀ hXU
    change Real.log x ≤ Real.log (U * Real.exp ((c / 4) * u)) at h
    rw [Real.log_mul hU₀.ne' (Real.exp_pos _).ne', Real.log_exp] at h
    have hsmall : c / 4 * u ≤ 10 * c * u := by
      calc
        _ = (1 / 4 : ℝ) * (c * u) := by ring
        _ ≤ 10 * (c * u) := mul_le_mul_of_nonneg_right (by norm_num only) hcu
        _ = _ := by ring
    exact h.trans ((add_le_add_right (hsmall.trans hstep) (Real.log U)).trans_eq (by ring))
  have hxExp : x * Real.exp (-c * u) ≤ B := by
    refine (mul_le_mul_of_nonneg_right hXU (Real.exp_pos _).le).trans ?_
    change U * Real.exp ((c / 4) * u) * Real.exp (-c * u) ≤ U * Real.exp (-(c / 2) * u)
    rw [mul_assoc, ← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ hU₀.le
    apply Real.exp_le_exp.mpr
    calc
      _ = (-(3 / 4) : ℝ) * (c * u) := by ring
      _ ≤ (-(1 / 2) : ℝ) * (c * u) := mul_le_mul_of_nonneg_right (by norm_num only) hcu
      _ = _ := by ring
  have hpower : x ^ (9 / 10 : ℝ) ≤ x * Real.exp (-c * u) := by
    have h : c * u ≤ Real.log x / 10 := by
      apply (le_div_iff₀ (by norm_num only : (0 : ℝ) < 10)).mpr
      exact (le_of_eq (by ring : c * u * 10 = 10 * c * u)).trans (hstep.trans hlog)
    calc
      _ = Real.exp (Real.log x * (9 / 10 : ℝ)) := Real.rpow_def_of_pos hx₀ _
      _ ≤ Real.exp (Real.log x + -c * u) := by
        apply Real.exp_le_exp.mpr
        calc
          _ = Real.log x - Real.log x / 10 := by ring
          _ ≤ Real.log x - c * u := sub_le_sub_left h _
          _ = _ := by ring
      _ = _ := by rw [Real.exp_add, Real.exp_log hx₀]
  have htail : x * Real.exp (-c * Real.sqrt (Real.log x)) ≤ x * Real.exp (-c * u) :=
    mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonpos_left (Real.sqrt_le_sqrt hlog) (neg_nonpos.mpr hc.le)))
      hx₀.le
  have hlogmul : (1 + Real.log x) ^ 2 ≤ (2 * (1 + Real.log U)) ^ 2 := by
    apply pow_le_pow_left₀ (add_nonneg zero_le_one (Real.log_nonneg hx.le)) _ 2
    linarith only [hlog₂]
  have hB₀ : 0 ≤ B := mul_nonneg hU₀.le (Real.exp_pos _).le
  have hmain :
    (1 + 4 * (1 + Real.log Q)) * larsenPrimeBudget X Q ≤ 9600 * (1 + Real.log U) ^ 2 * B := by
    refine (prime_budget_coarse (Nat.one_le_cast.mp hx.le) hQ).trans ?_
    exact
      (mul_le_mul (mul_le_mul_of_nonneg_left hlogmul (by norm_num only))
            (add_le_add (hpower.trans hxExp) (htail.trans hxExp))
            (add_nonneg (Real.rpow_nonneg hx₀.le _) (mul_nonneg hx₀.le (Real.exp_pos _).le))
            (mul_nonneg (by norm_num only) (sq_nonneg _))).trans_eq
        (by ring)
  refine hmain.trans ((le_div_iff₀ (pow_pos hl _)).mpr ?_)
  change 9600 * (1 + Real.log (Real.exp u)) ^ (2 * (n + 2)) < Real.exp u ^ (c / 2) at ha'
  rw [Real.log_exp, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, mul_comm u] at ha'
  have huSq : 1 + Real.log U ≤ (1 + u) ^ 2 := by
    nlinarith only [show u ^ 2 = Real.log U from Real.sq_sqrt hl.le, hu]
  calc
    _ = 9600 * (1 + Real.log U) ^ 2 * Real.log U ^ n * B := by ring
    _ ≤ 9600 * (1 + Real.log U) ^ (n + 2) * B := by
      have h := pow_le_pow_left₀ hl.le (le_add_of_nonneg_left zero_le_one) n
      refine
        (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left h (mul_nonneg (by norm_num only) (sq_nonneg _)))
              hB₀).trans_eq
          ?_
      rw [pow_add]
      ring
    _ ≤ 9600 * (1 + u) ^ (2 * (n + 2)) * B := by
      rw [pow_mul]
      exact
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (add_nonneg zero_le_one hl.le) huSq _)
            (by norm_num only))
          hB₀
    _ ≤ Real.exp ((c / 2) * u) * B := mul_le_mul_of_nonneg_right ha'.le hB₀
    _ = U := by
      dsimp only [B]
      rw [mul_left_comm, ← Real.exp_add, ← add_mul, add_neg_cancel, zero_mul, Real.exp_zero,
        mul_one]

/-- For any logarithmic saving, sufficiently large parameter scales `Y` support the
relative affine prime count with total error at most `Y / log Y ^ n`. The ambient
endpoint `X` may exceed `Y` by the stated subexponential factor. -/
public theorem larsen_affine_prime_at_length (n : ℕ) :
    ∀ᶠ Y : ℝ in Filter.atTop,
      ∀ {X : ℕ},
        Y ≤ (X : ℝ) →
          (X : ℝ) ≤ Y * Real.exp ((1 / 16777216 : ℝ) * Real.sqrt (Real.log Y)) →
            let T := larsenPageCutoff (X : ℝ)
            let E :=
              DirichletLFunction.LogFreeDensity.exceptionalConductorsAtHeight T T
                (1 - (1 / 65536 : ℝ) / Real.log T)
            ∀ {A B L U Q : ℕ} (D : Finset ℕ),
              0 < A →
                L ≤ U →
                2 ≤ A * L + B →
                A * U + B ≤ X →
                (Q : ℝ) ≤ (X : ℝ) ^ (2 / 5 : ℝ) →
                A ≤ Q →
                (∀ e ∈ E, ¬e ∣ A) →
                B.Coprime A →
                (∀ d ∈ D, 0 < d ∧ A * d ≤ Q ∧ ∀ e ∈ E, ¬e ∣ A * d) →
                ∀ r : ℕ → ℕ,
                  (∀ d ∈ D, (A * r d + B).Coprime (A * d)) →
                    (∑ d ∈ D,
                        |(((Finset.Ioc L U).filter
                                  (fun t ↦ (A * t + B).Prime ∧ t % d = r d % d)).card :
                              ℝ) -
                            ((A.totient : ℝ) / ((A * d).totient : ℝ)) *
                              (((Finset.Ioc L U).filter (fun t ↦ (A * t + B).Prime)).card : ℝ)|) ≤
                      Y / Real.log Y ^ n := by
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp larsen_affine_prime_self_mean
  filter_upwards [eventually_prime_budget_at_length n, Filter.eventually_ge_atTop (X₀ : ℝ)] with Y
    hY h₀ X hYX hXY T E A B L U Q D hA hLU hL hU hQ hAQ hAE hBA hD r hr
  have hX : X₀ ≤ X := Nat.cast_le.mp (h₀.trans hYX)
  exact (hX₀ X hX D hA hLU hL hU hQ hAQ hAE hBA hD r hr).trans (hY hYX hXY hQ)

/-- If `log Y ≥ y^s` for a fixed `s > 2` and `log H ≤ C * y`, then the
Larsen endpoint `2 * Y * H` lies in the range of the parameter-scale
distribution estimate for all sufficiently large `y`. -/
public theorem larsen_endpoint_at_length {s C : ℝ} (hs : 2 < s) :
    ∀ᶠ y : ℝ in Filter.atTop,
      ∀ {Y H : ℕ},
        1 ≤ Y →
          1 ≤ H →
          y ^ s ≤ Real.log Y →
          Real.log H ≤ C * y →
          (Y : ℝ) ≤ ((2 * Y * H : ℕ) : ℝ) ∧
            ((2 * Y * H : ℕ) : ℝ) ≤ Y * Real.exp ((1 / 16777216 : ℝ) * Real.sqrt (Real.log Y)) := by
  have hs' : 0 < s / 2 - 1 := by linarith only [hs]
  have hg := (tendsto_rpow_atTop hs').eventually_ge_atTop (16777216 * (1 + max 0 C))
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ), hg] with y hy hg Y H hY hH hys hlogH
  have hy₀ := zero_lt_one.trans_le hy
  have hY₀ : (0 : ℝ) < (Y : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_one.trans_le hY)
  have hH₀ : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_one.trans_le hH)
  have hroot : y ^ (s / 2) ≤ Real.sqrt (Real.log Y) := by
    have h := Real.sqrt_le_sqrt hys
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hy₀.le] at h
    rwa [show s * (1 / 2) = s / 2 by ring] at h
  have hpow : (16777216 : ℝ) * (1 + max 0 C) * y ≤ y ^ (s / 2) := by
    refine (mul_le_mul_of_nonneg_right hg hy₀.le).trans_eq ?_
    calc
      _ = y ^ (s / 2 - 1) * y ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hy₀, sub_add_cancel]
  have hlog₂ : Real.log (2 * (H : ℝ)) ≤ (1 + max 0 C) * y := by
    rw [Real.log_mul (by norm_num only) hH₀.ne']
    have h₂ := (Real.log_le_sub_one_of_pos (by norm_num only : (0 : ℝ) < 2))
    have hC := mul_le_mul_of_nonneg_right (le_max_right 0 C) hy₀.le
    linarith only [h₂, hlogH, hC, hy]
  have hfit : 2 * (H : ℝ) ≤ Real.exp ((1 / 16777216 : ℝ) * Real.sqrt (Real.log Y)) := by
    rw [← Real.exp_log (mul_pos (by norm_num only : (0 : ℝ) < 2) hH₀)]
    apply Real.exp_le_exp.mpr
    have h := hpow.trans hroot
    linarith only [hlog₂, h]
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, mul_right_comm (2 : ℝ), mul_comm _ (Y : ℝ)]
  exact
    ⟨le_mul_of_one_le_right hY₀.le
        (by
          have h : (1 : ℝ) ≤ (H : ℝ) := Nat.one_le_cast.mpr hH
          linarith only [h]),
      mul_le_mul_of_nonneg_left hfit hY₀.le⟩

/-- On the parameter interval `[Y, 2 * Y)`, bound the sum over reduced
residue classes of a fixed affine form by `Y / log Y ^ n`, centered at its
actual prime count with the totient ratio. Take the exceptional conductors
at the common endpoint `2 * Y * H`, where `H` bounds the slope. The growth
assumptions on `Y` and `H` make the bound uniform as `y` grows. -/
public theorem larsen_affine_prime_sieve_interval (n : ℕ) {s C : ℝ} (hs : 2 < s) :
    ∀ᶠ y : ℝ in Filter.atTop,
      ∀ {Y H : ℕ},
        3 ≤ Y →
          1 ≤ H →
            y ^ s ≤ Real.log Y →
              Real.log H ≤ C * y →
                let X := 2 * Y * H
                let T := larsenPageCutoff (X : ℝ)
                let E :=
                  DirichletLFunction.LogFreeDensity.exceptionalConductorsAtHeight T T
                    (1 - (1 / 65536 : ℝ) / Real.log T)
                ∀ {A B Q : ℕ} (D : Finset ℕ),
                  0 < A →
                    A ≤ H →
                    B ≤ A →
                    (Q : ℝ) ≤ (X : ℝ) ^ (2 / 5 : ℝ) →
                    A ≤ Q →
                    (∀ e ∈ E, ¬e ∣ A) →
                    B.Coprime A →
                    (∀ d ∈ D, 0 < d ∧ A * d ≤ Q ∧ ∀ e ∈ E, ¬e ∣ A * d) →
                    ∀ r : ℕ → ℕ,
                      (∀ d ∈ D, (A * r d + B).Coprime (A * d)) →
                        (∑ d ∈ D,
                            |(((Finset.Ico Y (2 * Y)).filter
                                      (fun t ↦ (A * t + B).Prime ∧ t % d = r d % d)).card :
                                  ℝ) -
                                ((A.totient : ℝ) / ((A * d).totient : ℝ)) *
                                  (((Finset.Ico Y (2 * Y)).filter
                                        (fun t ↦ (A * t + B).Prime)).card :
                                    ℝ)|) ≤
                          (Y : ℝ) / Real.log Y ^ n := by
  obtain ⟨Y₀, hY₀⟩ := Filter.eventually_atTop.mp (larsen_affine_prime_at_length n)
  have ht := Real.tendsto_exp_atTop.comp (tendsto_rpow_atTop (by linarith only [hs] : 0 < s))
  filter_upwards [larsen_endpoint_at_length (C := C) hs, ht.eventually_ge_atTop Y₀] with y hscale h₀
    Y H hY hH hys hlogH X T E A B Q D hA hAH hB hQ hAQ hAE hBA hD r hr
  have hY₁ := (by decide : 1 ≤ 3).trans hY
  have hYpos : (0 : ℝ) < (Y : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_one.trans_le hY₁)
  have hYlarge : Y₀ ≤ (Y : ℝ) := h₀.trans ((Real.exp_le_exp.mpr hys).trans_eq (Real.exp_log hYpos))
  obtain ⟨hYX, hXY⟩ := hscale hY₁ hH hys hlogH
  have hY₂ : Y ≤ 2 * Y := Nat.le_mul_of_pos_left _ (by decide)
  have h₂Y := hY₁.trans hY₂
  have hL : 2 ≤ A * (Y - 1) + B :=
    (Nat.le_sub_of_add_le hY).trans ((Nat.le_mul_of_pos_left _ hA).trans (Nat.le_add_right _ _))
  have hU : A * (2 * Y - 1) + B ≤ X := by
    calc
      _ ≤ A * (2 * Y - 1) + A := Nat.add_le_add_left hB _
      _ = A * (2 * Y) := by rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel h₂Y]
      _ ≤ X := (Nat.mul_le_mul_right _ hAH).trans_eq (Nat.mul_comm H (2 * Y))
  have hi : Finset.Ico Y (2 * Y) = Finset.Ioc (Y - 1) (2 * Y - 1) := by
    rw [← Finset.Ico_add_one_add_one_eq_Ioc, Nat.sub_add_cancel hY₁, Nat.sub_add_cancel h₂Y]
  rw [hi]
  exact hY₀ _ hYlarge hYX hXY D hA (Nat.sub_le_sub_right hY₂ _) hL hU hQ hAQ hAE hBA hD r hr

end PseudoPrime.AnalyticNumberTheory.AGP
