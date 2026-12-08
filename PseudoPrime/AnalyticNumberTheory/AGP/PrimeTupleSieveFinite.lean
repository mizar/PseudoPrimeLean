/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.Data.Int.CardIntervalMod
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import PseudoPrime.Analysis.LogarithmicPowerAbsorption

/-! # Finite distribution and counting estimates for a prime-tuple sieve -/

namespace PseudoPrime.AnalyticNumberTheory.AGP

/-- In a dyadic integer interval of length `Y`, the count in any class
modulo a positive `q` differs from `Y/q` by at most one. Use the ceiling formula. -/
public theorem dyadic_residue_error (Y q r : ℕ) (hq : 0 < q) :
    |(((Finset.Ico Y (2 * Y)).filter (fun t ↦ t % q = r % q)).card : ℝ) - (Y : ℝ) / q| ≤ 1 := by
  let a : ℚ := ((Y : ℚ) - r) / q
  let b : ℚ := ((2 * (Y : ℚ)) - r) / q
  have hq₀ : (0 : ℚ) < q := Nat.cast_pos.mpr hq
  have hab : a ≤ b := by
    exact
      div_le_div_of_nonneg_right
        (sub_le_sub_right (le_mul_of_one_le_left (Nat.cast_nonneg Y) one_le_two) _) hq₀.le
  have hcard := Nat.Ico_filter_modEq_card Y (2 * Y) hq r
  simp only [Nat.cast_mul, Nat.cast_ofNat] at hcard
  change
    (((Finset.Ico Y (2 * Y)).filter (fun t ↦ t % q = r % q)).card : ℤ) = max (⌈b⌉ - ⌈a⌉) 0 at hcard
  rw [max_eq_left (sub_nonneg.mpr (Int.ceil_mono hab))] at hcard
  have hcast :
    (((Finset.Ico Y (2 * Y)).filter (fun t ↦ t % q = r % q)).card : ℚ) = (⌈b⌉ : ℤ) - (⌈a⌉ : ℤ) := by
    exact_mod_cast hcard
  have he : b - a = (Y : ℚ) / q := by
    dsimp only [a, b]
    rw [← sub_div]
    congr 1
    ring
  have h :
    |(((Finset.Ico Y (2 * Y)).filter (fun t ↦ t % q = r % q)).card : ℚ) - (Y : ℚ) / q| ≤ 1 := by
    rw [hcast, ← he]
    exact
      abs_le.mpr
        ⟨by linarith only [Int.le_ceil b, Int.ceil_lt_add_one a], by
          linarith only [Int.ceil_lt_add_one b, Int.le_ceil a]⟩
  simpa only [Rat.cast_abs, Rat.cast_sub, Rat.cast_div, Rat.cast_natCast, Rat.cast_one] using
    (Rat.cast_le (K := ℝ)).mpr h

/-- The integer parameters in `[Y,2Y)` have total residue-count error
at most `Y / log Y ^ n` eventually for any fixed `n`, and at most `2Y/q`
parameters in each class. Choose any positive moduli through `Y^(1/3)`. -/
public theorem dyadic_parameter_dist (n : ℕ) :
    ∀ᶠ Y : ℕ in Filter.atTop,
      ∀ (D : Finset ℕ) (r : ℕ → ℕ),
        (∀ q ∈ D, 0 < q ∧ (q : ℝ) ≤ (Y : ℝ) ^ (1 / 3 : ℝ)) →
          (∑ q ∈ D,
                |(((Finset.Ico Y (2 * Y)).filter (fun t ↦ t % q = r q % q)).card : ℝ) -
                    (Y : ℝ) / q|) ≤
              (Y : ℝ) / Real.log Y ^ n ∧
            ∀ q ∈ D,
              (((Finset.Ico Y (2 * Y)).filter (fun t ↦ t % q = r q % q)).card : ℝ) ≤
                2 * (Y : ℝ) / q := by
  have ht :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (Analysis.eventually_mul_one_add_log_pow_lt_rpow (C := 1) (by norm_num only)
        (by norm_num only : (0 : ℝ) < 2 / 3) n)
  filter_upwards [ht, Filter.eventually_ge_atTop (2 : ℕ)] with Y hlog hY D r hD
  let x : ℝ := Y
  have hx : (1 : ℝ) < x := Nat.one_lt_cast.mpr (one_lt_two.trans_le hY)
  have hxp := zero_lt_one.trans hx
  have h₀ := Real.log_pos hx
  have hcap : x ^ (1 / 3 : ℝ) ≤ x :=
    (Real.rpow_le_rpow_of_exponent_le hx.le (by norm_num only)).trans_eq (Real.rpow_one _)
  have hsub : D ⊆ Finset.Icc 1 ⌊x ^ (1 / 3 : ℝ)⌋₊ := fun q hq ↦
    Finset.mem_Icc.mpr ⟨(hD q hq).1, Nat.le_floor (hD q hq).2⟩
  have hM : (D.card : ℝ) ≤ x ^ (1 / 3 : ℝ) := by
    have h := Finset.card_le_card hsub
    rw [Nat.card_Icc, Nat.add_sub_cancel] at h
    exact (Nat.cast_le.mpr h).trans (Nat.floor_le (Real.rpow_nonneg hxp.le _))
  constructor
  · have hs := Finset.sum_le_sum (fun q hq ↦ dyadic_residue_error Y q (r q) (hD q hq).1)
    rw [Finset.sum_const, nsmul_eq_mul, mul_one] at hs
    refine hs.trans (hM.trans ((le_div_iff₀ (pow_pos h₀ n)).mpr ?_))
    have h := pow_le_pow_left₀ h₀.le (le_add_of_nonneg_left zero_le_one) n
    change 1 * (1 + Real.log x) ^ n < x ^ (2 / 3 : ℝ) at hlog
    rw [one_mul] at hlog
    calc
      _ ≤ x ^ (1 / 3 : ℝ) * x ^ (2 / 3 : ℝ) :=
        mul_le_mul_of_nonneg_left (h.trans hlog.le) (Real.rpow_nonneg hxp.le _)
      _ = _ := by
        rw [← Real.rpow_add hxp, show (1 / 3 : ℝ) + 2 / 3 = 1 by norm_num only, Real.rpow_one]
  · intro q hq
    have hq₀ : (0 : ℝ) < q := Nat.cast_pos.mpr (hD q hq).1
    have hle := (hD q hq).2.trans hcap
    have h₁ : 1 ≤ x / q := (le_div_iff₀ hq₀).mpr (by rwa [one_mul])
    have he := (abs_le.mp (dyadic_residue_error Y q (r q) (hD q hq).1)).2
    rw [mul_div_assoc]
    linarith only [he, h₁]

/-- A lower bound on the signed excess of successful hits gives a count
bound when the nonnegative weight is bounded on the successful indices. -/
private theorem weighted_excess_le_count {ι : Type*} (S : Finset ι) (hits : ι → ℕ) (w : ι → ℝ)
    {m k : ℕ} {W : ℝ} (hw : ∀ t ∈ S, 0 ≤ w t) (hk : ∀ t ∈ S, hits t ≤ k)
    (hcap : ∀ t ∈ S, m < hits t → w t ≤ W) :
    (∑ t ∈ S, w t * ((hits t : ℝ) - m)) ≤
      (k : ℝ) * W * ((S.filter (fun t ↦ m < hits t)).card : ℝ) := by
  calc
    _ ≤ ∑ t ∈ S, if m < hits t then (k : ℝ) * W else 0 := by
      apply Finset.sum_le_sum
      intro t ht
      by_cases h : m < hits t
      · rw [ite_eq_left h, mul_comm (k : ℝ)]
        exact
          (mul_le_mul_of_nonneg_left
                ((sub_le_self _ (Nat.cast_nonneg m)).trans (Nat.cast_le.mpr (hk t ht)))
                (hw t ht)).trans
            (mul_le_mul_of_nonneg_right (hcap t ht h) (Nat.cast_nonneg k))
      · rw [ite_eq_right h]
        exact
          mul_nonpos_of_nonneg_of_nonpos (hw t ht)
            (sub_nonpos.mpr (Nat.cast_le.mpr (Nat.not_lt.mp h)))
    _ = _ := by rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- The maximum of a residue error over the admissible representatives
in `[0,q)`, with value zero for an empty set. Its sum is the sieve's
maximal error when `ok` tests reduced classes. -/
@[expose]
public noncomputable def residueErrorMax (q : ℕ) (ok : ℕ → Prop) [DecidablePred ok]
    (error : ℕ → ℝ) : ℝ :=
  if h : ((Finset.range q).filter ok).Nonempty then ((Finset.range q).filter ok).sup' h error else 0

/-- A residue error that agrees with its least representative is at most the admissible maximum. -/
public theorem residue_error_le_max {q r : ℕ} (hq : 0 < q) (ok : ℕ → Prop) [DecidablePred ok]
    (error : ℕ → ℝ) (hr : ok (r % q)) (he : error (r % q) = error r) :
    error r ≤ residueErrorMax q ok error := by
  have hm := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt r hq), hr⟩
  rw [← he, residueErrorMax, dite_eq_left ⟨r % q, hm⟩]
  exact Finset.le_sup' error hm

/-- Nonnegativity and a uniform class bound pass to the maximal error.
Use a maximizing representative when one exists, and zero otherwise. -/
private theorem residue_error_max_bounds (q : ℕ) (ok : ℕ → Prop) [DecidablePred ok] (error : ℕ → ℝ)
    {B : ℝ} (hB : 0 ≤ B) (h : ∀ r, ok r → 0 ≤ error r ∧ error r ≤ B) :
    0 ≤ residueErrorMax q ok error ∧ residueErrorMax q ok error ≤ B := by
  unfold residueErrorMax
  split
  · rename_i hgood
    obtain ⟨r, hr, he⟩ := Finset.exists_mem_eq_sup' hgood error
    rw [he]
    exact h r (Finset.mem_filter.mp hr).2
  · exact ⟨le_rfl, hB⟩

/-- An upper bound uniform in the residue choices for every subset of
moduli also bounds the sum of individual maxima. Choose maximizers on
the moduli with a nonempty admissible set. -/
public theorem residue_error_max_sum_le (D : Finset ℕ) (ok : ℕ → ℕ → Prop)
    [∀ q, DecidablePred (ok q)] (error : ℕ → ℕ → ℝ) {B : ℝ}
    (h : ∀ F ⊆ D, ∀ r : ℕ → ℕ, (∀ q ∈ F, ok q (r q)) → (∑ q ∈ F, error q (r q)) ≤ B) :
    (∑ q ∈ D, residueErrorMax q (ok q) (error q)) ≤ B := by
  let good (q : ℕ) := ((Finset.range q).filter (ok q)).Nonempty
  have he (q : ℕ) : ∃ r, good q → ok q r ∧ residueErrorMax q (ok q) (error q) = error q r := by
    by_cases hq : good q
    · obtain ⟨r, hr, heq⟩ := Finset.exists_mem_eq_sup' hq (error q)
      exact ⟨r, fun _ ↦ ⟨(Finset.mem_filter.mp hr).2, (dite_eq_left hq).trans heq⟩⟩
    · exact ⟨0, fun hq' ↦ (hq hq').elim⟩
  choose r hr using he
  let F := D.filter good
  calc
    _ = ∑ q ∈ D, if good q then error q (r q) else 0 := by
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      by_cases hq : good q
      · rw [ite_eq_left hq, (hr q hq).2]
      · rw [ite_eq_right hq, residueErrorMax, dite_eq_right hq]
    _ = ∑ q ∈ F, error q (r q) := (Finset.sum_filter _ _).symm
    _ ≤ B := h F (Finset.filter_subset _ _) r (fun q hq ↦ (hr q (Finset.mem_filter.mp hq).2).1)

/-- Bound the number in one residue class of a subset of the dyadic parameter interval. -/
private theorem dyadic_subset_residue_cap {Y q r : ℕ} {T : Finset ℕ} (hT : T ⊆ Finset.Ico Y (2 * Y))
    (hq : 0 < q) (hqY : q ≤ Y) :
    ((T.filter (fun t ↦ t % q = r % q)).card : ℝ) ≤ 2 * (Y : ℝ) / q := by
  have hsub :=
    (Nat.cast_le (α := ℝ)).mpr
      (Finset.card_le_card (Finset.filter_subset_filter (fun t ↦ t % q = r % q) hT))
  have hone : (1 : ℝ) ≤ (Y : ℝ) / q :=
    (le_div_iff₀ (Nat.cast_pos.mpr hq)).mpr (by simpa only [one_mul] using Nat.cast_le.mpr hqY)
  have he := (abs_le.mp (dyadic_residue_error Y q r hq)).2
  rw [mul_div_assoc]
  linarith only [hsub, hone, he]

/-- The normalization for an affine progression is at most the reciprocal totient of its modulus. -/
private theorem affine_totient_ratio_cap {A q : ℕ} (hA : 0 < A) (hq : 0 < q) :
    (A.totient : ℝ) / ((A * q).totient : ℝ) ≤ 1 / (q.totient : ℝ) := by
  have hAq : (0 : ℝ) < (A * q).totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr (Nat.mul_pos hA hq))
  have hqφ : (0 : ℝ) < q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
  exact
    (div_le_div_iff₀ hAq hqφ).mpr
      (by
        simpa only [one_mul, ← Nat.cast_mul] using
          (Nat.cast_le (α := ℝ)).mpr (Nat.totient_super_multiplicative A q))

/-- Compare the count in one affine parameter class to its totient-ratio main term.
The class count and main term both lie between zero and `2 * Y / q.totient`. -/
private theorem dyadic_affine_residue_error_le {A Y q r : ℕ} {T : Finset ℕ} (hA : 0 < A)
    (hT : T ⊆ Finset.Ico Y (2 * Y)) (hq : 0 < q) (hqY : q ≤ Y) :
    |((T.filter (fun t ↦ t % q = r % q)).card : ℝ) -
          ((A.totient : ℝ) / ((A * q).totient : ℝ)) * T.card| ≤
      2 * (Y : ℝ) / q.totient := by
  have hqφ : (0 : ℝ) < q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
  have hnum : (0 : ℝ) ≤ 2 * Y := mul_nonneg zero_le_two (Nat.cast_nonneg _)
  have hcount :=
    (dyadic_subset_residue_cap hT hq hqY (r := r)).trans
      (div_le_div_of_nonneg_left hnum hqφ (Nat.cast_le.mpr q.totient_le))
  have hTcard : (T.card : ℝ) ≤ Y := by
    have hc := Finset.card_le_card hT
    rw [Nat.card_Ico, Nat.two_mul, Nat.add_sub_cancel_left] at hc
    exact Nat.cast_le.mpr hc
  have hmain :=
    mul_le_mul (affine_totient_ratio_cap hA hq) hTcard (Nat.cast_nonneg _)
      (one_div_nonneg.mpr hqφ.le)
  have hmain₀ : 0 ≤ ((A.totient : ℝ) / ((A * q).totient : ℝ)) * T.card :=
    mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  have hcap : (1 : ℝ) / q.totient * Y ≤ 2 * (Y : ℝ) / q.totient := by
    rw [one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_left (Nat.cast_nonneg _) one_le_two) hqφ.le
  have hcount₀ : 0 ≤ ((T.filter (fun t ↦ t % q = r % q)).card : ℝ) := Nat.cast_nonneg _
  exact abs_le.mpr ⟨by linarith only [hmain.trans hcap, hcount₀], by linarith only [hcount, hmain₀]⟩

/-- The maximal affine residue error over any admissible classes of a positive
modulus `q ≤ Y` lies between zero and `2 * Y / q.totient`. Together with
the summed distribution estimate this supplies the errors for a sieve moment. -/
public theorem dyadic_affine_error_max_bounds {A Y q : ℕ} {T : Finset ℕ} (ok : ℕ → Prop)
    [DecidablePred ok] (hA : 0 < A) (hT : T ⊆ Finset.Ico Y (2 * Y)) (hq : 0 < q) (hqY : q ≤ Y) :
    let err :=
      residueErrorMax q ok
        (fun r ↦
          |((T.filter (fun t ↦ t % q = r % q)).card : ℝ) -
              ((A.totient : ℝ) / ((A * q).totient : ℝ)) * T.card|)
    0 ≤ err ∧ err ≤ 2 * (Y : ℝ) / q.totient := by
  apply
    residue_error_max_bounds q ok _
      (div_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
  exact fun r _ ↦ ⟨abs_nonneg _, dyadic_affine_residue_error_le hA hT hq hqY⟩

/-- The maximum absolute discrepancy from `Y/q` over residue classes in `[Y,2Y)`. -/
@[expose]
public noncomputable def dyadicParameterError (Y q : ℕ) : ℝ :=
  residueErrorMax q (fun _ ↦ True)
    (fun r ↦ |(((Finset.Ico Y (2 * Y)).filter (fun t ↦ t % q = r % q)).card : ℝ) - (Y : ℝ) / q|)

/-- The maximal dyadic parameter error is nonnegative and within the pointwise
budget used for prime moments. The class discrepancy is at most one, and
`q.totient ≤ q ≤ Y` places one inside that budget. -/
public theorem dyadic_parameter_error_bounds {Y q : ℕ} (hq : 0 < q) (hqY : q ≤ Y) :
    0 ≤ dyadicParameterError Y q ∧ dyadicParameterError Y q ≤ 2 * (Y : ℝ) / q.totient := by
  have hφ : 0 < q.totient := Nat.totient_pos.mpr hq
  have hYφ : (q.totient : ℝ) ≤ 2 * (Y : ℝ) :=
    (Nat.cast_le.mpr (q.totient_le.trans hqY)).trans
      (le_mul_of_one_le_left (Nat.cast_nonneg Y) one_le_two)
  have h1 : (1 : ℝ) ≤ 2 * (Y : ℝ) / q.totient := by
    exact (le_div_iff₀ (Nat.cast_pos.mpr hφ)).mpr (by simpa only [one_mul] using hYφ)
  exact
    residue_error_max_bounds q _ _ (zero_le_one.trans h1) fun r _ ↦
      ⟨abs_nonneg _, (dyadic_residue_error Y q r hq).trans h1⟩

/-- Maximize the two-sided parameter discrepancy over all residue representatives.
The same dyadic count gives the individual nonconcentration bound for each class. -/
public theorem dyadic_parameter_max_dist (n : ℕ) :
    ∀ᶠ Y : ℕ in Filter.atTop,
      ∀ D : Finset ℕ,
        (∀ q ∈ D, 0 < q ∧ (q : ℝ) ≤ (Y : ℝ) ^ (1 / 3 : ℝ)) →
          (∑ q ∈ D,
                residueErrorMax q (fun _ ↦ True)
                  (fun r ↦
                    |(((Finset.Ico Y (2 * Y)).filter (fun t ↦ t % q = r % q)).card : ℝ) -
                        (Y : ℝ) / q|)) ≤
              (Y : ℝ) / Real.log Y ^ n ∧
            ∀ q ∈ D,
              ∀ r : ℕ,
                (((Finset.Ico Y (2 * Y)).filter (fun t ↦ t % q = r % q)).card : ℝ) ≤
                  2 * (Y : ℝ) / q := by
  filter_upwards [dyadic_parameter_dist n] with Y h D hD
  exact
    ⟨residue_error_max_sum_le D _ _ (fun F hF r _ ↦ (h F r (fun q hq ↦ hD q (hF hq))).1),
      fun q hq r ↦ (h D (fun _ ↦ r) hD).2 q hq⟩

/-- Convert nonnegative sieve weights into a lower bound `T` for the
number of indices giving at least five hits. The prime-weighted moment
must exceed four times the total mass by at least `T * k * W`, where `k`
bounds the hit count and `W` bounds the weight on successful indices. -/
public theorem five_count_of_sieve_moments {ι : Type*} (S : Finset ι) (hits : ι → ℕ) (w : ι → ℝ)
    {k : ℕ} {T W : ℝ} (hk₀ : 0 < k) (hW : 0 < W) (hw : ∀ t ∈ S, 0 ≤ w t) (hk : ∀ t ∈ S, hits t ≤ k)
    (hcap : ∀ t ∈ S, 4 < hits t → w t ≤ W)
    (hmoment : T * ((k : ℝ) * W) + 4 * (∑ t ∈ S, w t) ≤ ∑ t ∈ S, w t * hits t) :
    T ≤ ((S.filter (fun t ↦ 5 ≤ hits t)).card : ℝ) := by
  have h := weighted_excess_le_count S hits w hw hk hcap
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, Nat.cast_ofNat] at h
  rw [show (∑ t ∈ S, w t) * 4 = 4 * (∑ t ∈ S, w t) by ring] at h
  have ht := (le_sub_iff_add_le.mpr hmoment).trans h
  rw [mul_comm ((k : ℝ) * W)] at ht
  exact le_of_mul_le_mul_right ht (mul_pos (Nat.cast_pos.mpr hk₀) hW)

/-- A penalty of `k` times the mass of the bad set permits a weight bound
only on successful indices outside that set. Restrict the weight to the good
set before applying the two-moment counting estimate. -/
public theorem five_count_of_penalized_moments {ι : Type*} (S : Finset ι) (hits : ι → ℕ) (w : ι → ℝ)
    (bad : ι → Prop) [DecidablePred bad] {k : ℕ} {T W : ℝ} (hk₀ : 0 < k) (hW : 0 < W)
    (hw : ∀ t ∈ S, 0 ≤ w t) (hk : ∀ t ∈ S, hits t ≤ k)
    (hcap : ∀ t ∈ S, ¬bad t → 4 < hits t → w t ≤ W)
    (hmoment :
      T * ((k : ℝ) * W) + 4 * (∑ t ∈ S, w t) + (k : ℝ) * (∑ t ∈ S with bad t, w t) ≤
        ∑ t ∈ S, w t * hits t) :
    T ≤ ((S.filter (fun t ↦ 5 ≤ hits t)).card : ℝ) := by
  let v (t : ι) := if bad t then 0 else w t
  have hv (t : ι) (ht : t ∈ S) : 0 ≤ v t := ite_nonneg le_rfl (hw t ht)
  have hvW (t : ι) (ht : t ∈ S) (hh : 4 < hits t) : v t ≤ W := by
    by_cases h : bad t
    · simp only [v, ite_eq_left h]
      exact hW.le
    · simp only [v, ite_eq_right h]
      exact hcap t ht h hh
  refine five_count_of_sieve_moments S hits v hk₀ hW hv hk hvW ?_
  have hp :
    (∑ t ∈ S, (w t * (hits t : ℝ) - 4 * w t - (k : ℝ) * (if bad t then w t else 0))) ≤
      ∑ t ∈ S, (v t * (hits t : ℝ) - 4 * v t) := by
    refine Finset.sum_le_sum fun t ht ↦ ?_
    by_cases h : bad t
    · simp only [v, ite_eq_left h, zero_mul, mul_zero, sub_zero]
      have hmul := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hk t ht)) (hw t ht)
      linarith only [hmul, hw t ht]
    · simp only [v, ite_eq_right h, mul_zero, sub_zero, le_refl]
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_filter] at hp
  linarith only [hp, hmoment]

end PseudoPrime.AnalyticNumberTheory.AGP
