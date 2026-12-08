/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.GRH.Definition
public import PseudoPrime.AnalyticNumberTheory.AGP.ProgressionPrimeAbel
import PseudoPrime.AnalyticNumberTheory.AGP.ExplicitNarrowTheta
import PseudoPrime.Analysis.LogarithmicPowerAbsorption

/-! # Prime counts for the Larsen sieve under GRH -/

namespace PseudoPrime.AnalyticNumberTheory.AGP

/-- The absolute prime-count error budget at the common endpoint `X` on
the GRH route. It combines the theta coefficient four with partial summation. -/
@[expose]
public noncomputable def grhPrimeCountError (X : ℝ) : ℝ :=
  16 * Real.sqrt X * Real.log X ^ 2

/-- Under GRH, the prime count in a reduced class of positive modulus
`q ≤ u` differs from the totient-scaled logarithmic integral by at most
`16 * sqrt X * (log X)^2` on every interval `[u,v] ⊆ [2^24,X]`. -/
public theorem prime_interval_error_of_GRH (hG : GRH.GeneralizedRiemannHypothesis) {u v X : ℝ}
    (hu : 2 ^ 24 ≤ u) (huv : u ≤ v) (hv : v ≤ X) {q a : ℕ} (hq : 0 < q) (hqu : (q : ℝ) ≤ u)
    (ha : a.Coprime q) :
    |(primeCountInProgression ⌊v⌋₊ q a : ℝ) - (primeCountInProgression ⌊u⌋₊ q a : ℝ) -
          (∫ t in u..v, (Real.log t)⁻¹) / (q.totient : ℝ)| ≤
      grhPrimeCountError X := by
  have hu₂ := (by norm_num only : (2 : ℝ) ≤ 2 ^ 24).trans hu
  refine
    (prime_count_error_of_theta hu₂ huv q a (B := 4 * Real.sqrt X * Real.log X ^ 2)
          (fun t ht ↦ ?_)).trans_eq
      (by
        unfold grhPrimeCountError; ring)
  have ht₁ := one_le_two.trans (hu₂.trans ht.1)
  have htX := ht.2.trans hv
  have hlog := Real.log_le_log (zero_lt_one.trans_le ht₁) htX
  refine (theta_error_pos_of_GRH hG (hu.trans ht.1) hq (hqu.trans ht.1) ha).trans ?_
  exact
    mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt htX) (by norm_num only))
      (pow_le_pow_left₀ (Real.log_nonneg ht₁) hlog 2) (sq_nonneg _)
      (mul_nonneg (by norm_num only) (Real.sqrt_nonneg _))

/-- Recenter a progression error around the observed base-modulus count.
A totient ratio at most one makes the extra error at most the base error. -/
private theorem recenter_prime_error {V N G w z K : ℝ} (hw : 0 ≤ w) (hw₁ : w ≤ 1) (he : w * z = G)
    (hV : |V - G| ≤ K) (hN : |N - z| ≤ K) : |V - w * N| ≤ 2 * K := by
  have hK : 0 ≤ K := (abs_nonneg _).trans hN
  rw [show V - w * N = (V - G) - w * (N - z) by
      rw [mul_sub, he]; ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg hw, two_mul]
  exact add_le_add hV ((mul_le_mul_of_nonneg_left hN hw).trans (mul_le_of_le_one_left hK hw₁))

/-- A positive multiple of a positive modulus has totient at least that
of the original modulus, so the normalization ratio lies in `[0,1]`. -/
private theorem affine_totient_ratio_le_one {A d : ℕ} (hA : 0 < A) (hd : 0 < d) :
    (A.totient : ℝ) / ((A * d).totient : ℝ) ≤ 1 := by
  have hp := Nat.totient_pos.mpr (Nat.mul_pos hA hd)
  exact
    (div_le_one₀ (Nat.cast_pos.mpr hp)).mpr
      (Nat.cast_le.mpr (Nat.le_of_dvd hp (Nat.totient_dvd_of_dvd (dvd_mul_right A d))))

/-- For one affine form under GRH, the residue-count errors on `(L,U]`,
centered at the same form's prime count times the totient ratio, cost
at most twice the interval error budget per modulus. The same estimate
bounds the actual affine prime count from below by its integral main term
minus the interval error budget. -/
public theorem larsen_affine_counts_of_GRH (hG : GRH.GeneralizedRiemannHypothesis) {A B L U : ℕ}
    {X : ℝ} (D : Finset ℕ) (hA : 0 < A) (hLU : L ≤ U) (hL : (2 : ℝ) ^ 24 ≤ (A * L + B : ℕ))
    (hU : ((A * U + B : ℕ) : ℝ) ≤ X) (hAu : A ≤ A * L + B) (hBA : B.Coprime A)
    (hD : ∀ d ∈ D, 0 < d ∧ A * d ≤ A * L + B) (r : ℕ → ℕ)
    (hr : ∀ d ∈ D, (A * r d + B).Coprime (A * d)) :
    let N : ℝ := (((Finset.Ioc L U).filter (fun t ↦ (A * t + B).Prime)).card : ℝ)
    ((∫ t in ((A * L + B : ℕ) : ℝ)..((A * U + B : ℕ) : ℝ), (Real.log t)⁻¹) / (A.totient : ℝ) -
          grhPrimeCountError X ≤
        N) ∧
      (∑ d ∈ D,
          |(((Finset.Ioc L U).filter (fun t ↦ (A * t + B).Prime ∧ t % d = r d % d)).card : ℝ) -
              ((A.totient : ℝ) / ((A * d).totient : ℝ)) * N|) ≤
        (D.card : ℝ) * (2 * grhPrimeCountError X) := by
  intro N
  let u : ℝ := (A * L + B : ℕ)
  let v : ℝ := (A * U + B : ℕ)
  let G := ∫ t in u..v, (Real.log t)⁻¹
  let K := grhPrimeCountError X
  have huv : u ≤ v := Nat.cast_le.mpr (Nat.add_le_add_right (Nat.mul_le_mul_left _ hLU) _)
  have hbase := prime_interval_error_of_GRH hG hL huv hU hA (Nat.cast_le.mpr hAu) hBA
  have hN : |N - G / (A.totient : ℝ)| ≤ K := by
    have he := affine_prime_interval_count_eq (B := B) (d := 1) (r := 0) hA hLU
    simp only [Nat.mod_one, and_true, Nat.mul_one, Nat.mul_zero, zero_add] at he
    simpa only [N, he, G, K, u, v, Nat.floor_natCast] using hbase
  refine ⟨by linarith only [(abs_le.mp hN).1], ?_⟩
  have hφ : (A.totient : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hA).ne'
  calc
    _ ≤ ∑ d ∈ D, 2 * K := by
      apply Finset.sum_le_sum
      intro d hd
      let w := (A.totient : ℝ) / ((A * d).totient : ℝ)
      have he : w * (G / (A.totient : ℝ)) = G / ((A * d).totient : ℝ) := by
        dsimp only [w]
        rw [div_mul_div_comm, mul_comm ((A * d).totient : ℝ) (A.totient : ℝ),
          mul_div_mul_left _ _ hφ]
      apply
        recenter_prime_error (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
          (affine_totient_ratio_le_one hA (hD d hd).1) he _ hN
      rw [affine_prime_interval_count_eq hA hLU]
      simpa only [Nat.floor_natCast, G, K, u, v] using
        prime_interval_error_of_GRH hG hL huv hU (Nat.mul_pos hA (hD d hd).1)
          (Nat.cast_le.mpr (hD d hd).2) (hr d hd)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

/-- Under fixed power growth of `log Y` and linear growth of `log H`, the
common distribution endpoint is eventually at most `Y^(13/12)`. -/
private theorem grh_sieve_endpoint_le {s C : ℝ} (hs : 1 < s) :
    ∀ᶠ y : ℝ in Filter.atTop,
      ∀ {Y H : ℕ},
        1 ≤ Y →
          1 ≤ H →
          y ^ s ≤ Real.log Y →
          Real.log H ≤ C * y → (2 * (Y : ℝ) * H) ≤ (Y : ℝ) ^ (13 / 12 : ℝ) := by
  have hs' : 0 < s - 1 := sub_pos.mpr hs
  have he := (tendsto_rpow_atTop hs').eventually_ge_atTop (12 * (1 + max 0 C))
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ), he] with y hy he Y H hY hH hys hHlog
  have hy₀ := zero_lt_one.trans_le hy
  have hY₀ : (0 : ℝ) < (Y : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_one.trans_le hY)
  have hH₀ : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_one.trans_le hH)
  have hp : 12 * (1 + max 0 C) * y ≤ y ^ s := by
    refine (mul_le_mul_of_nonneg_right he hy₀.le).trans_eq ?_
    calc
      _ = y ^ (s - 1) * y ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hy₀, sub_add_cancel]
  have hlog : Real.log (2 * (H : ℝ)) ≤ (1 + max 0 C) * y := by
    rw [Real.log_mul (by norm_num only) hH₀.ne']
    have h₂ := Real.log_le_sub_one_of_pos (by norm_num only : (0 : ℝ) < 2)
    have hC := mul_le_mul_of_nonneg_right (le_max_right 0 C) hy₀.le
    linarith only [hHlog, h₂, hC, hy]
  calc
    _ = (Y : ℝ) * (2 * (H : ℝ)) := by ring
    _ ≤ (Y : ℝ) * (Y : ℝ) ^ (1 / 12 : ℝ) := by
      apply mul_le_mul_of_nonneg_left _ hY₀.le
      rw [Real.rpow_def_of_pos hY₀, ← Real.exp_log (mul_pos zero_lt_two hH₀)]
      apply Real.exp_le_exp.mpr
      have h := hp.trans hys
      linarith only [h, hlog]
    _ = _ := by
      calc
        _ = (Y : ℝ) ^ (1 : ℝ) * (Y : ℝ) ^ (1 / 12 : ℝ) := by rw [Real.rpow_one]
        _ = _ := by
          rw [← Real.rpow_add hY₀]; norm_num only

/-- A modulus set of size at most `Y^(1/3)` and an ambient endpoint at
most `Y^(13/12)` give a power saving for the GRH progression error sum. -/
private theorem grh_sieve_error_le {Y X M : ℝ} (hY : 1 ≤ Y) (hYX : Y ≤ X)
    (hX : X ≤ Y ^ (13 / 12 : ℝ)) (hMY : M ≤ Y ^ (1 / 3 : ℝ)) :
    M * (2 * grhPrimeCountError X) ≤ 128 * Y ^ (7 / 8 : ℝ) * Real.log Y ^ 2 := by
  have hY₀ := zero_lt_one.trans_le hY
  have hX₀ := hY₀.trans_le hYX
  have hs : Real.sqrt X ≤ Y ^ (13 / 24 : ℝ) := by
    refine (Real.sqrt_le_sqrt hX).trans_eq ?_
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hY₀.le]
    norm_num only
  have hl : Real.log X ≤ 2 * Real.log Y := by
    have h := Real.log_le_log hX₀ hX
    rw [Real.log_rpow hY₀] at h
    linarith only [h, Real.log_nonneg hY]
  have hxlog : 0 ≤ Real.log X := Real.log_nonneg (hY.trans hYX)
  have hm : M * Real.sqrt X ≤ Y ^ (7 / 8 : ℝ) := by
    refine (mul_le_mul hMY hs (Real.sqrt_nonneg X) (Real.rpow_nonneg hY₀.le _)).trans_eq ?_
    rw [← Real.rpow_add hY₀]
    norm_num only
  have hsq := pow_le_pow_left₀ hxlog hl 2
  dsimp only [grhPrimeCountError]
  calc
    _ = 32 * (M * Real.sqrt X) * Real.log X ^ 2 := by ring
    _ ≤ 32 * Y ^ (7 / 8 : ℝ) * (2 * Real.log Y) ^ 2 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hm (by norm_num only)) hsq (sq_nonneg _)
        (mul_nonneg (by norm_num only) (Real.rpow_nonneg hY₀.le _))
    _ = _ := by ring

/-- Absorb the logarithmic factors of the GRH budget into the power saving.
The bound is uniform in the ambient endpoint and number of parameter moduli. -/
private theorem eventually_grh_sieve_budget (n : ℕ) :
    ∀ᶠ Y : ℝ in Filter.atTop,
      ∀ {X M : ℝ},
        Y ≤ X →
          X ≤ Y ^ (13 / 12 : ℝ) →
          M ≤ Y ^ (1 / 3 : ℝ) → M * (2 * grhPrimeCountError X) ≤ Y / Real.log Y ^ n := by
  filter_upwards [Filter.eventually_gt_atTop (1 : ℝ),
    Analysis.eventually_mul_one_add_log_pow_lt_rpow (C := 128) (by norm_num only)
      (by norm_num only : (0 : ℝ) < 1 / 8) (n + 2)] with
    Y hY hlog X M hYX hX hMY
  have hY₀ := zero_lt_one.trans hY
  have hlog₀ := Real.log_pos hY
  refine (grh_sieve_error_le hY.le hYX hX hMY).trans ((le_div_iff₀ (pow_pos hlog₀ _)).mpr ?_)
  have hm : Real.log Y ^ (n + 2) ≤ (1 + Real.log Y) ^ (n + 2) :=
    pow_le_pow_left₀ hlog₀.le (le_add_of_nonneg_left zero_le_one) _
  calc
    _ = Y ^ (7 / 8 : ℝ) * (128 * Real.log Y ^ (n + 2)) := by
      rw [pow_add]; ring
    _ ≤ Y ^ (7 / 8 : ℝ) * (128 * (1 + Real.log Y) ^ (n + 2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm (by norm_num only))
        (Real.rpow_nonneg hY₀.le _)
    _ ≤ Y ^ (7 / 8 : ℝ) * Y ^ (1 / 8 : ℝ) :=
      mul_le_mul_of_nonneg_left hlog.le (Real.rpow_nonneg hY₀.le _)
    _ = Y := by
      rw [← Real.rpow_add hY₀, show (7 / 8 : ℝ) + 1 / 8 = 1 by norm_num only, Real.rpow_one]

/-- Convert the lower prime-count main term on a length-`A * Y`
interval to the sieve scale after normalization by `φ(A)/A`.
The slope in the interval length cancels the density normalization. -/
private theorem grh_sieve_main_ge {u v X Y : ℝ} {A : ℕ} (hu : 2 ≤ u) (huv : u ≤ v) (hv : v ≤ X)
    (hY : 1 < Y) (hA : 0 < A) (hLen : v - u = A * Y) (hlog : Real.log X ≤ 2 * Real.log Y) :
    Y / (2 * Real.log Y) ≤
      (A.totient : ℝ) / (A : ℝ) * ((∫ t in u..v, (Real.log t)⁻¹) / (A.totient : ℝ)) := by
  have hA₀ : (0 : ℝ) < A := Nat.cast_pos.mpr hA
  have hφ : (0 : ℝ) < A.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hA)
  have hlog₀ := Real.log_pos (one_lt_two.trans_le (hu.trans (huv.trans hv)))
  have hI := log_integral_ge_length hu huv hv
  calc
    _ ≤ Y / Real.log X := by exact div_le_div_of_nonneg_left (zero_lt_one.trans hY).le hlog₀ hlog
    _ = (v - u) / Real.log X / (A : ℝ) := by
      rw [hLen, mul_div_assoc, mul_comm (A : ℝ), mul_div_cancel_right₀ _ hA₀.ne']
    _ ≤ (∫ t in u..v, (Real.log t)⁻¹) / (A : ℝ) := div_le_div_of_nonneg_right hI hA₀.le
    _ = _ := by rw [div_mul_div_comm, mul_comm (A : ℝ), mul_div_mul_left _ _ hφ.ne']

/-- Under GRH, the prime count of one primitive affine form on `[Y,2*Y)`,
normalized by `φ(A)/A`, is at least `Y / (4 * log Y)`. The total residue-class error
for positive parameter moduli through `Y^(1/3)` is at most `Y / log Y ^ n`.
The bounds hold uniformly for large `y` when `log Y ≥ y^s`, `s > 1`, and
`log H ≤ C * y` bounds the slopes by `H`. Each chosen residue maps to a
reduced class of its affine progression modulus. -/
public theorem larsen_sieve_density_of_GRH (hG : GRH.GeneralizedRiemannHypothesis) (n : ℕ) {s C : ℝ}
    (hs : 1 < s) :
    ∀ᶠ y : ℝ in Filter.atTop,
      ∀ {Y H : ℕ},
        1 ≤ Y →
          1 ≤ H →
            y ^ s ≤ Real.log Y →
              Real.log H ≤ C * y →
                ∀ {A B : ℕ} (D : Finset ℕ),
                  0 < A →
                    A ≤ H →
                      B ≤ A →
                        B.Coprime A →
                          (∀ d ∈ D, 0 < d ∧ (d : ℝ) ≤ (Y : ℝ) ^ (1 / 3 : ℝ)) →
                            ∀ r : ℕ → ℕ,
                              (∀ d ∈ D, (A * r d + B).Coprime (A * d)) →
                                let N : ℝ :=
                                  (((Finset.Ico Y (2 * Y)).filter
                                        (fun t ↦ (A * t + B).Prime)).card :
                                    ℝ)
                                (Y : ℝ) / (4 * Real.log Y) ≤ ((A.totient : ℝ) / (A : ℝ)) * N ∧
                                  (∑ d ∈ D,
                                      |(((Finset.Ico Y (2 * Y)).filter
                                                (fun t ↦
                                                  (A * t + B).Prime ∧ t % d = r d % d)).card :
                                            ℝ) -
                                          ((A.totient : ℝ) / ((A * d).totient : ℝ)) * N|) ≤
                                    (Y : ℝ) / Real.log Y ^ n := by
  obtain ⟨Y₀, hb⟩ := Filter.eventually_atTop.mp (eventually_grh_sieve_budget n)
  obtain ⟨Y₀', hb'⟩ := Filter.eventually_atTop.mp (eventually_grh_sieve_budget 2)
  let b := max (2 ^ 25 : ℝ) (max Y₀ Y₀')
  have ht := Real.tendsto_exp_atTop.comp (tendsto_rpow_atTop (zero_lt_one.trans hs))
  filter_upwards [grh_sieve_endpoint_le (C := C) hs, ht.eventually_ge_atTop b] with y hscale hy Y H
    hY hH hys hlogH A B D hA hAH hB hBA hD r hr
  have hYpos : (0 : ℝ) < (Y : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_one.trans_le hY)
  have hbY : b ≤ (Y : ℝ) := hy.trans ((Real.exp_le_exp.mpr hys).trans_eq (Real.exp_log hYpos))
  have hYbig : (2 : ℕ) ^ 25 ≤ Y := by exact_mod_cast (le_max_left _ _).trans hbY
  have hY₁ : (1 : ℝ) < (Y : ℝ) := by exact_mod_cast (by decide : 1 < 2 ^ 25).trans_le hYbig
  have hlog₂ : (2 : ℝ) ≤ Real.log Y := by
    have h := Real.log_le_log (by norm_num only : (0 : ℝ) < 2 ^ 25) (le_max_left _ _ |>.trans hbY)
    rw [Real.log_pow, Nat.cast_ofNat] at h
    linarith only [h, Real.log_two_gt_d9]
  let X : ℝ := 2 * Y * H
  have hYX : (Y : ℝ) ≤ X := by
    calc
      _ = 1 * (Y : ℝ) * 1 := by rw [one_mul, mul_one]
      _ ≤ _ :=
        mul_le_mul (mul_le_mul_of_nonneg_right one_le_two hYpos.le) (Nat.one_le_cast.mpr hH)
          (by norm_num only) (mul_nonneg zero_le_two hYpos.le)
  have hX := hscale hY hH hys hlogH
  have hlogX : Real.log X ≤ 2 * Real.log Y := by
    have h := Real.log_le_log (hYpos.trans_le hYX) hX
    rw [Real.log_rpow hYpos] at h
    linarith only [h, Real.log_nonneg hY₁.le]
  have hY₂ : Y ≤ 2 * Y := Nat.le_mul_of_pos_left _ (by decide)
  have h₂Y := hY.trans hY₂
  have hdY (d : ℕ) (hd : d ∈ D) : d ≤ Y - 1 := by
    have h :=
      (hD d hd).2.trans_lt
        ((Real.rpow_lt_rpow_of_exponent_lt hY₁ (by norm_num only : (1 / 3 : ℝ) < 1)).trans_eq
          (Real.rpow_one _))
    exact Nat.le_sub_one_of_lt (Nat.cast_lt.mp h)
  have hM : (D.card : ℝ) ≤ (Y : ℝ) ^ (1 / 3 : ℝ) := by
    have he : D ⊆ Finset.Icc 1 ⌊(Y : ℝ) ^ (1 / 3 : ℝ)⌋₊ := fun d hd ↦
      Finset.mem_Icc.mpr ⟨(hD d hd).1, Nat.le_floor ((hD d hd).2)⟩
    have hk := Finset.card_le_card he
    rw [Nat.card_Icc, Nat.add_sub_cancel] at hk
    exact (Nat.cast_le.mpr hk).trans (Nat.floor_le (Real.rpow_nonneg hYpos.le _))
  have hhigh : (2 : ℕ) ^ 24 ≤ Y - 1 :=
    Nat.le_sub_of_add_le ((by decide : 2 ^ 24 + 1 ≤ 2 ^ 25).trans hYbig)
  have hAu : A ≤ A * (Y - 1) + B :=
    (Nat.le_mul_of_pos_right A ((by decide : 0 < 2 ^ 24).trans_le hhigh)).trans
      (Nat.le_add_right _ _)
  have hL : (2 : ℝ) ^ 24 ≤ (A * (Y - 1) + B : ℕ) := by
    exact_mod_cast hhigh.trans ((Nat.le_mul_of_pos_left _ hA).trans (Nat.le_add_right _ _))
  have hU : ((A * (2 * Y - 1) + B : ℕ) : ℝ) ≤ X := by
    have h : A * (2 * Y - 1) + B ≤ 2 * Y * H := by
      calc
        _ ≤ A * (2 * Y - 1) + A := Nat.add_le_add_left hB _
        _ = A * (2 * Y) := by rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel h₂Y]
        _ ≤ 2 * Y * H := (Nat.mul_le_mul_right _ hAH).trans_eq (Nat.mul_comm H _)
    simpa only [Nat.cast_mul, Nat.cast_ofNat, X] using (Nat.cast_le.mpr h : (_ : ℝ) ≤ _)
  have hLU := Nat.sub_le_sub_right hY₂ 1
  have hi : Finset.Ico Y (2 * Y) = Finset.Ioc (Y - 1) (2 * Y - 1) := by
    rw [← Finset.Ico_add_one_add_one_eq_Ioc, Nat.sub_add_cancel hY, Nat.sub_add_cancel h₂Y]
  have haff :=
    larsen_affine_counts_of_GRH hG D hA hLU hL hU hAu hBA
      (fun d hd ↦ ⟨(hD d hd).1, (Nat.mul_le_mul_left _ (hdY d hd)).trans (Nat.le_add_right _ _)⟩) r
      hr
  rw [hi]
  refine
    ⟨?_,
      haff.2.trans (hb (Y : ℝ) ((le_max_left _ _).trans ((le_max_right _ _).trans hbY)) hYX hX hM)⟩
  have hLen : (((A * (2 * Y - 1) + B : ℕ) : ℝ) - ((A * (Y - 1) + B : ℕ) : ℝ)) = (A : ℝ) * Y := by
    rw [show 2 * Y - 1 = Y - 1 + Y by rw [two_mul, Nat.add_sub_assoc hY, add_comm Y], Nat.mul_add]
    push_cast only [Nat.cast_add, Nat.cast_mul]
    ring
  have hmain :=
    grh_sieve_main_ge ((by norm_num only : (2 : ℝ) ≤ 2 ^ 24).trans hL)
      (Nat.cast_le.mpr (Nat.add_le_add_right (Nat.mul_le_mul_left A hLU) B)) hU hY₁ hA hLen hlogX
  have hK :=
    hb' (Y : ℝ) ((le_max_right _ _).trans ((le_max_right _ _).trans hbY)) hYX hX (M := 1)
      (Real.one_le_rpow hY₁.le (by norm_num only : (0 : ℝ) ≤ 1 / 3))
  rw [one_mul] at hK
  have hK' : grhPrimeCountError X ≤ (Y : ℝ) / (4 * Real.log Y) := by
    have hlog := Real.log_pos hY₁
    have hden : 2 * Real.log Y ≤ Real.log Y ^ 2 := by
      nlinarith only [mul_nonneg hlog.le (sub_nonneg.mpr hlog₂)]
    have h := hK.trans (div_le_div_of_nonneg_left hYpos.le (mul_pos zero_lt_two hlog) hden)
    calc
      _ ≤ ((Y : ℝ) / (2 * Real.log Y)) / 2 := (le_div_iff₀ zero_lt_two).mpr (by rwa [mul_comm])
      _ = _ := by ring
  have hmain' : (Y : ℝ) / (2 * Real.log Y) = 2 * ((Y : ℝ) / (4 * Real.log Y)) := by ring
  have hA₀ : (0 : ℝ) < A := Nat.cast_pos.mpr hA
  have hw : 0 ≤ (A.totient : ℝ) / (A : ℝ) := div_nonneg (Nat.cast_nonneg _) hA₀.le
  have hw₁ : (A.totient : ℝ) / (A : ℝ) ≤ 1 :=
    (div_le_one₀ hA₀).mpr (Nat.cast_le.mpr (Nat.totient_le A))
  have hE : 0 ≤ grhPrimeCountError X := by
    exact mul_nonneg (mul_nonneg (by norm_num only) (Real.sqrt_nonneg _)) (sq_nonneg _)
  have hsmall := (mul_le_of_le_one_left hE hw₁).trans hK'
  have hlow := mul_le_mul_of_nonneg_left haff.1 hw
  rw [mul_sub] at hlow
  linarith only [hmain, hmain', hsmall, hlow]

/-- Under GRH, the primes of one primitive affine form on `[Y,2*Y)` number
at least `Y / (4 * log Y)`, and the total normalized residue-class error
for positive parameter moduli through `Y^(1/3)` is at most `Y / log Y ^ n`.
The bounds hold uniformly for large `y` when `log Y ≥ y^s`, `s > 1`, and
`log H ≤ C * y` bounds the slopes by `H`. Each chosen residue maps to a
reduced class of its affine progression modulus. -/
public theorem larsen_sieve_counts_of_GRH (hG : GRH.GeneralizedRiemannHypothesis) (n : ℕ) {s C : ℝ}
    (hs : 1 < s) :
    ∀ᶠ y : ℝ in Filter.atTop,
      ∀ {Y H : ℕ},
        1 ≤ Y →
          1 ≤ H →
            y ^ s ≤ Real.log Y →
              Real.log H ≤ C * y →
                ∀ {A B : ℕ} (D : Finset ℕ),
                  0 < A →
                    A ≤ H →
                      B ≤ A →
                        B.Coprime A →
                          (∀ d ∈ D, 0 < d ∧ (d : ℝ) ≤ (Y : ℝ) ^ (1 / 3 : ℝ)) →
                            ∀ r : ℕ → ℕ,
                              (∀ d ∈ D, (A * r d + B).Coprime (A * d)) →
                                let N : ℝ :=
                                  (((Finset.Ico Y (2 * Y)).filter
                                        (fun t ↦ (A * t + B).Prime)).card :
                                    ℝ)
                                (Y : ℝ) / (4 * Real.log Y) ≤ N ∧
                                  (∑ d ∈ D,
                                      |(((Finset.Ico Y (2 * Y)).filter
                                                (fun t ↦
                                                  (A * t + B).Prime ∧ t % d = r d % d)).card :
                                            ℝ) -
                                          ((A.totient : ℝ) / ((A * d).totient : ℝ)) * N|) ≤
                                    (Y : ℝ) / Real.log Y ^ n := by
  filter_upwards [larsen_sieve_density_of_GRH hG n (C := C) hs] with y h Y H hY hH hys hlogH A B D
    hA hAH hB hBA hD r hr
  obtain ⟨hc, he⟩ := h hY hH hys hlogH D hA hAH hB hBA hD r hr
  have hw : (A.totient : ℝ) / (A : ℝ) ≤ 1 :=
    (div_le_one₀ (Nat.cast_pos.mpr hA)).mpr (Nat.cast_le.mpr (Nat.totient_le A))
  exact ⟨hc.trans (mul_le_of_le_one_left (Nat.cast_nonneg _) hw), he⟩

end PseudoPrime.AnalyticNumberTheory.AGP
