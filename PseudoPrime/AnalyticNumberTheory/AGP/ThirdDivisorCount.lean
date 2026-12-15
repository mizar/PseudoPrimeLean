/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.AGP.PrimeProductBounds
public import PseudoPrime.AnalyticNumberTheory.AGP.SeedCoefficientBounds
public import PseudoPrime.AnalyticNumberTheory.AGP.DistributionErrorTransfer
import PseudoPrime.AnalyticNumberTheory.AGP.ExceptionalModuli
public import PseudoPrime.AnalyticNumberTheory.AGP.ShiftedProgressionAverage
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.NumberTheory.LSeries.WeakPNT
public import Mathlib.Order.SuccPred.Archimedean

/-! # Binomial lower bound for one-third divisor selection -/

public section

namespace PseudoPrime.AnalyticNumberTheory.AGP

/-- The adjacent weights in the binomial expansion of `(1 + 2)^n`
satisfy the cross-multiplied ratio, without any division in the naturals. -/
private theorem third_weight_step {n j : ℕ} (hj : j < n) :
    (2 : ℕ) ^ (n - (j + 1)) * n.choose (j + 1) * (2 * (j + 1)) =
      2 ^ (n - j) * n.choose j * (n - j) := by
  have he : n - j = n - (j + 1) + 1 := by
    rw [← Nat.sub_sub, Nat.sub_add_cancel (Nat.sub_pos_of_lt hj)]
  calc
    _ = (2 ^ (n - (j + 1)) * 2) * (n.choose (j + 1) * (j + 1)) := by ring
    _ = (2 ^ (n - (j + 1)) * 2) * (n.choose j * (n - j)) := by rw [Nat.choose_succ_right_eq]
    _ = _ := by
      rw [show (2 : ℕ) ^ (n - j) = 2 ^ (n - (j + 1)) * 2 by rw [he, pow_succ]]
      ring

/-- Suppose adjacent weights satisfy a cross-multiplied recurrence with decreasing
factor `r` and positive scale `b`. If `b * c = r c` and `c ≤ n`, each weight up to
`n` is bounded by the weight at `c`. Compare neighbors on each side of `c` to
locate both binomial maxima without dividing by a possibly zero weight. -/
private theorem weight_le_peak {n c b : ℕ} (w r : ℕ → ℕ) (hb : 0 < b) (hc : c ≤ n) (hr : Antitone r)
    (he : b * c = r c) (step : ∀ k < n, w (k + 1) * (b * (k + 1)) = w k * r k) {j : ℕ}
    (hj : j ≤ n) : w j ≤ w c := by
  have ha : MonotoneOn w (Set.Iic c) := by
    apply monotoneOn_of_le_succ Set.ordConnected_Iic
    intro k _ hk hk'
    have h : b * (k + 1) ≤ r k := (Nat.mul_le_mul_left b hk').trans (he.le.trans (hr hk))
    exact
      Nat.le_of_mul_le_mul_right
        ((Nat.mul_le_mul_left (w k) h).trans_eq (step k (Nat.le_trans hk' hc)).symm)
        (Nat.mul_pos hb (Nat.succ_pos k))
  have hd : AntitoneOn w (Set.Icc c n) := by
    apply antitoneOn_of_succ_le Set.ordConnected_Icc
    intro k _ hk hk'
    have h : r k ≤ b * (k + 1) := (hr hk.1).trans (he.ge.trans (Nat.mul_le_mul_left b hk'.1))
    exact
      Nat.le_of_mul_le_mul_right ((step k hk'.2).trans_le (Nat.mul_le_mul_left (w k) h))
        (Nat.mul_pos hb (Nat.succ_pos k))
  rcases le_total j c with h | h
  · exact ha (Set.mem_Iic.mpr h) (Set.mem_Iic.mpr le_rfl) h
  · exact hd ⟨le_rfl, hc⟩ ⟨h, hj⟩ h

/-- Among the weighted binomial coefficients for `(1 + 2)^(3*m)`, the
coefficient at index `m` is maximal. The adjacent weights are increasing
up to that index and decreasing thereafter. -/
private theorem third_weight_le (m j : ℕ) (hj : j ≤ 3 * m) :
    (2 : ℕ) ^ (3 * m - j) * (3 * m).choose j ≤ 2 ^ (3 * m - m) * (3 * m).choose m := by
  let w := fun k : ℕ ↦ 2 ^ (3 * m - k) * (3 * m).choose k
  apply
    weight_le_peak (c := m) w (fun k ↦ 3 * m - k) (by decide : 0 < 2)
      (by linarith only [Nat.zero_le m]) (fun _ _ h ↦ Nat.sub_le_sub_left h _) _ _ hj
  · exact (Nat.sub_eq_of_eq_add (by ring : 3 * m = 2 * m + m)).symm
  · exact fun _ h ↦ third_weight_step h

/-- Selecting `m` factors from `3*m` has the explicit binomial lower
bound (20.10). Expand `(1 + 2)^(3*m)` and bound all terms by the term at
index `m`. -/
theorem third_choose_lower (m : ℕ) : 27 ^ m ≤ (3 * m + 1) * 4 ^ m * (3 * m).choose m := by
  have hsum := add_pow (1 : ℕ) 2 (3 * m)
  norm_num only [Nat.reduceAdd, one_pow, one_mul, Nat.cast_id] at hsum
  have hbound :
    (∑ j ∈ Finset.range (3 * m + 1), 2 ^ (3 * m - j) * (3 * m).choose j) ≤
      ∑ _j ∈ Finset.range (3 * m + 1), 2 ^ (3 * m - m) * (3 * m).choose m :=
    Finset.sum_le_sum (fun j hj => third_weight_le m j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
  rw [← hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hbound
  have hp : (2 : ℕ) ^ (3 * m - m) = 4 ^ m := by
    rw [Nat.sub_eq_of_eq_add (by ring : 3 * m = 2 * m + m), pow_mul]
    rfl
  rw [hp] at hbound
  rw [show (27 : ℕ) = 3 ^ 3 by decide, ← pow_mul, mul_assoc]
  exact hbound

/-- Products of a fixed number of primes from the full primorial give
distinct divisors below the corresponding power of the prime cutoff. -/
theorem choose_le_primorial_power_count (z m : ℕ) :
    (Nat.primeCounting z).choose m ≤
      (restrictedDivisors ((NumberTheory.PrimeProducts.primeSetLE z).prod id) (z ^ m)).card := by
  let P := NumberTheory.PrimeProducts.primeSetLE z
  have hsub : fixedPrimeFactorProducts z m ⊆ restrictedDivisors (P.prod id) (z ^ m) := by
    intro d hd
    obtain ⟨U, hU, rfl⟩ := Finset.mem_image.mp hd
    have hUP : U ⊆ P := (Finset.mem_powersetCard.mp hU).1
    exact
      (mem_restrictedDivisors (NumberTheory.PrimeProducts.primeProductLE_pos z).ne').mpr
        ⟨Finset.prod_dvd_prod_of_subset U P id hUP, fixedPrimeFactorProducts_le_primePower hd⟩
  have hc := Finset.card_le_card hsub
  rw [fixedPrimeFactorProducts_card] at hc
  exact hc

/-- The j-th summand of the binomial expansion with weights a and b. -/
private def binomialWeight (a b n j : ℕ) : ℕ :=
  a ^ j * b ^ (n - j) * n.choose j

/-- Consecutive weights satisfy the binomial recurrence after clearing denominators. -/
private theorem binomialWeight_step (a b : ℕ) {n j : ℕ} (hj : j < n) :
    binomialWeight a b n (j + 1) * (b * (j + 1)) = binomialWeight a b n j * (a * (n - j)) := by
  have hpow : b ^ (n - j) = b ^ (n - (j + 1)) * b := by
    rw [← pow_succ, Nat.sub_succ]
    exact congrArg (b ^ ·) (Nat.succ_pred_eq_of_pos (Nat.sub_pos_of_lt hj)).symm
  unfold binomialWeight
  rw [pow_succ, hpow]
  calc
    _ = (a ^ j * a * (b ^ (n - (j + 1)) * b)) * (n.choose (j + 1) * (j + 1)) := by ring
    _ = _ := by
      rw [Nat.choose_succ_right_eq]; ring

/-- In the expansion at n = a + b, the weight at index a dominates all terms. -/
private theorem binomialWeight_le_peak {a b : ℕ} (hb : 0 < b) {j : ℕ} (hj : j ≤ a + b) :
    binomialWeight a b (a + b) j ≤ binomialWeight a b (a + b) a := by
  let n := a + b
  let w := binomialWeight a b n
  have hup : MonotoneOn w (Set.Iic a) := by
    apply monotoneOn_of_le_succ Set.ordConnected_Iic
    intro i _ _ hi
    change i + 1 ≤ a at hi
    have hin : i < n := hi.trans (Nat.le_add_right a b)
    have he := Nat.sub_add_cancel hin.le
    change n - i + i = a + b at he
    have hbi : b ≤ n - i := by linarith only [hi, he]
    have hm := Nat.mul_le_mul hi hbi
    rw [Nat.mul_comm (i + 1) b] at hm
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hb (Nat.succ_pos i))
    exact (Nat.mul_le_mul_left (w i) hm).trans_eq (binomialWeight_step a b hin).symm
  have hdown : AntitoneOn w (Set.Icc a n) := by
    apply antitoneOn_of_succ_le Set.ordConnected_Icc
    intro i _ hi hn
    have hai : a ≤ i := hi.1
    have hin : i < n := hn.2
    have he := Nat.sub_add_cancel hin.le
    change n - i + i = a + b at he
    have hbi : n - i ≤ b := by linarith only [hai, he]
    have hm := Nat.mul_le_mul (hai.trans (Nat.le_succ i)) hbi
    rw [Nat.mul_comm (i + 1) b] at hm
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hb (Nat.succ_pos i))
    exact (binomialWeight_step a b hin).trans_le (Nat.mul_le_mul_left (w i) hm)
  rcases le_total j a with h | h
  · exact hup (Set.mem_Iic.mpr h) (Set.mem_Iic.mpr (le_refl a)) h
  · exact hdown ⟨le_rfl, Nat.le_add_right a b⟩ ⟨h, hj⟩ h

/-- For any split into a selected and b omitted primes, the central weighted binomial
term is at least the mean of the a+b+1 terms. -/
theorem split_choose_lower (a b : ℕ) (hb : 0 < b) :
    (a + b) ^ (a + b) ≤ (a + b + 1) * (a ^ a * b ^ b * (a + b).choose a) := by
  have hsum := add_pow a b (a + b)
  have h :=
    Finset.sum_le_sum (s := Finset.range (a + b + 1)) fun j hj =>
      binomialWeight_le_peak (a := a) hb (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
  simp only [binomialWeight, Nat.add_sub_cancel_left, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, Nat.cast_id] at h
  simpa only [hsum, Nat.cast_id] using h

/-- The logarithm of the binomial count for any positive split is at least the entropy
main term minus the logarithm of the number of possible subset sizes. -/
theorem log_choose_ge_seedEntropy {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    let n := a + b
    (n : ℝ) * seedEntropy ((a : ℝ) / n) - Real.log ((n : ℝ) + 1) ≤ Real.log (n.choose a) := by
  intro n
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (ha.trans_le (Nat.le_add_right a b))
  have hnp : (n : ℝ) = a + b := Nat.cast_add a b
  have hac := Nat.cast_pos (α := ℝ).mpr ha
  have hbc := Nat.cast_pos (α := ℝ).mpr hb
  have hchoose := Nat.cast_pos (α := ℝ).mpr (Nat.choose_pos (Nat.le_add_right a b))
  have h := Nat.cast_le (α := ℝ).mpr (split_choose_lower a b hb)
  change ((n ^ n : ℕ) : ℝ) ≤ (((n + 1) * (a ^ a * b ^ b * n.choose a) : ℕ) : ℝ) at h
  simp only [Nat.cast_pow, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at h
  have hh := Real.log_le_log (pow_pos hn n) h
  rw [Real.log_pow,
    Real.log_mul (by linarith only [hn] : (n : ℝ) + 1 ≠ 0)
      (mul_pos (mul_pos (pow_pos hac _) (pow_pos hbc _)) hchoose).ne',
    Real.log_mul (mul_pos (pow_pos hac _) (pow_pos hbc _)).ne' hchoose.ne',
    Real.log_mul (pow_pos hac _).ne' (pow_pos hbc _).ne', Real.log_pow, Real.log_pow] at hh
  have hr : 1 - (a : ℝ) / n = (b : ℝ) / n := by
    apply (eq_div_iff hn.ne').mpr
    rw [sub_mul, one_mul, div_mul_cancel₀ _ hn.ne']
    linarith only [hnp]
  unfold seedEntropy
  rw [hr, Real.log_div hac.ne' hn.ne', Real.log_div hbc.ne' hn.ne']
  have he (u v : ℝ) : (n : ℝ) * (u / n * v) = u * v := by
    rw [← mul_assoc, mul_comm (n : ℝ), div_mul_cancel₀ _ hn.ne']
  rw [mul_neg, mul_add, he, he]
  nlinarith only [hh, congrArg (· * Real.log (n : ℝ)) hnp]

/-- Selecting a primes from a+b available primes below z supplies primorial divisors
up to z^a with the entropy lower bound for that exact selected fraction. -/
theorem log_primorial_divisors_ge_entropy {a b z : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hz : a + b ≤ Nat.primeCounting z) :
    let n := a + b
    (n : ℝ) * seedEntropy ((a : ℝ) / n) - Real.log ((n : ℝ) + 1) ≤
      Real.log
        ((restrictedDivisors ((NumberTheory.PrimeProducts.primeSetLE z).prod id) (z ^ a)).card :
          ℝ) := by
  have h := (Nat.choose_le_choose a hz).trans (choose_le_primorial_power_count z a)
  exact
    (log_choose_ge_seedEntropy ha hb).trans
      (Real.log_le_log (Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_add_right a b)))
        (Nat.cast_le.mpr h))

/-- Rounding a fixed retained fraction down to an integer still gives every exponential
growth rate strictly below its entropy for all sufficiently large populations. -/
theorem eventually_choose_of_entropy {r a : ℝ} (hr : 0 < r) (hr₁ : r < 1) (ha : a < seedEntropy r) :
    ∀ᶠ n : ℕ in Filter.atTop, Real.exp (a * n) ≤ ((n.choose ⌊r * n⌋₊ : ℕ) : ℝ) := by
  obtain ⟨b, hab, hb⟩ := exists_between ha
  have hcont : ContinuousAt seedEntropy r := by
    unfold seedEntropy
    fun_prop (disch :=
      first
      | exact hr.ne'
      | exact (sub_pos.mpr hr₁).ne')
  have ht := (tendsto_nat_floor_mul_div_atTop hr.le).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have he := (hcont.tendsto.comp ht).eventually_const_lt hb
  have hl := Real.isLittleO_log_id_atTop.bound (half_pos (sub_pos.mpr hab))
  have ht' : Filter.Tendsto (fun n : ℕ => (n : ℝ) + 1) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hm := (tendsto_natCast_atTop_atTop.const_mul_atTop hr).eventually_ge_atTop (1 : ℝ)
  filter_upwards [he, ht'.eventually hl, hm, Filter.eventually_ge_atTop (1 : ℕ)] with n he hl hm hn
  let k := ⌊r * n⌋₊
  have hn₁ := Nat.one_le_cast (α := ℝ) |>.mpr hn
  have hk : 0 < k := Nat.le_floor (by simpa only [Nat.cast_one] using hm : ((1 : ℕ) : ℝ) ≤ r * n)
  have hkn : k < n :=
    (Nat.floor_lt (mul_nonneg hr.le (Nat.cast_nonneg n))).mpr
      (mul_lt_of_lt_one_left (Nat.cast_pos.mpr hn) hr₁)
  have h := log_choose_ge_seedEntropy hk (Nat.sub_pos_of_lt hkn)
  dsimp only at h
  rw [Nat.add_sub_of_le hkn.le] at h
  change b < seedEntropy ((k : ℝ) / n) at he
  simp only [id_eq, Real.norm_eq_abs,
    abs_of_nonneg (Real.log_nonneg (show 1 ≤ (n : ℝ) + 1 by linarith only [hn₁])),
    abs_of_nonneg (show 0 ≤ (n : ℝ) + 1 by linarith only [hn₁])] at hl
  have hcost :=
    mul_le_mul_of_nonneg_left (show (n : ℝ) + 1 ≤ 2 * n by linarith only [hn₁])
      (half_pos (sub_pos.mpr hab)).le
  apply (Real.le_log_iff_exp_le (Nat.cast_pos.mpr (Nat.choose_pos hkn.le))).mp
  linarith only [h, hl, hcost, mul_le_mul_of_nonneg_left he.le (Nat.cast_nonneg n)]

/-- Selecting a fixed fraction of the primes up to `z` gives exponentially many primorial
divisors below the corresponding power of `z`, at every rate below the binary entropy. -/
theorem eventually_primorial_count_of_entropy {r a : ℝ} (hr : 0 < r) (hr₁ : r < 1)
    (ha : a < seedEntropy r) :
    ∀ᶠ z : ℕ in Filter.atTop,
      Real.exp (a * Nat.primeCounting z) ≤
        ((restrictedDivisors ((NumberTheory.PrimeProducts.primeSetLE z).prod id)
              (z ^ ⌊r * (Nat.primeCounting z : ℝ)⌋₊)).card :
          ℝ) := by
  filter_upwards [Nat.tendsto_primeCounting.eventually
      (eventually_choose_of_entropy hr hr₁ ha)] with
    z hz
  exact hz.trans (Nat.cast_le.mpr (choose_le_primorial_power_count z _))

/-- If there are at least `3*m` primes up to `z`, the restricted divisors
of the full primorial with size at most `z^m` satisfy the one-third
binomial count. Distinct products of `m` primes are counted once. -/
theorem third_primorial_divisor_lower {z m : ℕ} (hm : 3 * m ≤ Nat.primeCounting z) :
    27 ^ m ≤
      (3 * m + 1) * 4 ^ m *
        (restrictedDivisors ((NumberTheory.PrimeProducts.primeSetLE z).prod id) (z ^ m)).card := by
  have hc := (Nat.choose_le_choose m hm).trans (choose_le_primorial_power_count z m)
  exact (third_choose_lower m).trans (Nat.mul_le_mul_left _ hc)

/-- The logarithm of the divisor count is at least the one-third entropy
term, minus the logarithm of the number of terms in the binomial expansion.
A larger divisor cutoff preserves the bound. -/
theorem third_primorial_log_lower {z m a : ℕ} (hm : 3 * m ≤ Nat.primeCounting z) (ha : z ^ m ≤ a) :
    let N := (NumberTheory.PrimeProducts.primeSetLE z).prod id
    (m : ℝ) * Real.log (27 / 4) - Real.log (3 * (m : ℝ) + 1) ≤
      Real.log ((restrictedDivisors N a).card : ℝ) := by
  let N := (NumberTheory.PrimeProducts.primeSetLE z).prod id
  let K := (restrictedDivisors N a).card
  have hN := (NumberTheory.PrimeProducts.primeProductLE_pos z).ne'
  have hs : restrictedDivisors N (z ^ m) ⊆ restrictedDivisors N a := by
    intro d hd
    obtain ⟨hdN, hdle⟩ := (mem_restrictedDivisors hN).mp hd
    exact (mem_restrictedDivisors hN).mpr ⟨hdN, hdle.trans ha⟩
  have h :=
    (third_primorial_divisor_lower hm).trans (Nat.mul_le_mul_left _ (Finset.card_le_card hs))
  have hK : 0 < K := by
    by_contra! hzero
    have hz := Nat.eq_zero_of_le_zero hzero
    have hh : 27 ^ m ≤ (3 * m + 1) * 4 ^ m * K := h
    rw [hz, mul_zero] at hh
    exact (Nat.not_le_of_gt (Nat.pow_pos (by decide : 0 < 27))) hh
  have hR : (27 : ℝ) ^ m ≤ (3 * (m : ℝ) + 1) * (4 : ℝ) ^ m * (K : ℝ) := by exact_mod_cast h
  have hP : 0 < 3 * (m : ℝ) + 1 := by linarith only [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have h4 := pow_pos (by norm_num only : (0 : ℝ) < 4) m
  have hl := Real.log_le_log (pow_pos (by norm_num only : (0 : ℝ) < 27) m) hR
  rw [Real.log_mul (mul_pos hP h4).ne' (Nat.cast_pos.mpr hK).ne', Real.log_mul hP.ne' h4.ne',
    Real.log_pow, Real.log_pow] at hl
  rw [Real.log_div (by norm_num only) (by norm_num only), mul_sub]
  linarith only [hl]

/-- With the canonical choice `m = π(z)/3`, the selected divisor size and
its logarithmic count are expressed using only the prime counting function. -/
theorem third_primorial_log_floor (z : ℕ) :
    let m := Nat.primeCounting z / 3
    let N := (NumberTheory.PrimeProducts.primeSetLE z).prod id
    (m : ℝ) * Real.log (27 / 4) - Real.log (3 * (m : ℝ) + 1) ≤
      Real.log ((restrictedDivisors N (z ^ m)).card : ℝ) := by
  apply third_primorial_log_lower _ le_rfl
  exact Nat.mul_div_le _ _

/-- At a real cutoff with distribution exponent `83/200`, the
logarithmic scale condition places the one-third products below the cutoff.
Their count retains the explicit logarithmic lower bound. -/
theorem third_divisor_log_at_83_200 {z m : ℕ} {X : ℝ} (hz : 0 < z) (hX : 0 < X)
    (hm : 3 * m ≤ Nat.primeCounting z)
    (hscale : (m : ℝ) * Real.log z ≤ (83 / 200 : ℝ) * Real.log X) :
    let N := (NumberTheory.PrimeProducts.primeSetLE z).prod id
    (m : ℝ) * Real.log (27 / 4) - Real.log (3 * (m : ℝ) + 1) ≤
      Real.log ((restrictedDivisors N ⌊X ^ (83 / 200 : ℝ)⌋₊).card : ℝ) := by
  have hz' : (0 : ℝ) < z := Nat.cast_pos.mpr hz
  have he := Real.exp_le_exp.mpr hscale
  rw [← Real.log_pow, Real.exp_log (pow_pos hz' m), mul_comm (83 / 200 : ℝ), ←
    Real.rpow_def_of_pos hX] at he
  have hcut : z ^ m ≤ ⌊X ^ (83 / 200 : ℝ)⌋₊ := by
    apply Nat.le_floor
    simpa only [Nat.cast_pow] using he
  exact third_primorial_log_lower hm hcut

/-- The prime number theorem in the normalized form used for controlling
the logarithm of the one-third divisor products. -/
theorem tendsto_prime_count_log_ratio :
    Filter.Tendsto (fun z : ℕ ↦ (Nat.primeCounting z : ℝ) * Real.log z / (z : ℝ)) Filter.atTop
      (nhds 1) := by
  have hne : ∀ᶠ x : ℝ in Filter.atTop, x / Real.log x ≠ 0 := by
    filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with x hx
    exact (div_pos (zero_lt_one.trans hx) (Real.log_pos hx)).ne'
  have h := (Asymptotics.isEquivalent_iff_tendsto_one hne).mp Nat.isEquivalent_primeCounting
  have hn := h.comp tendsto_natCast_atTop_atTop
  simpa only [Function.comp_def, Pi.div_apply, Nat.floor_natCast, div_div_eq_mul_div] using hn

/-- The normalized prime number theorem bounds the logarithmic product
scale from above and below with arbitrary positive slack. -/
theorem eventually_prime_count_log_window {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ z : ℕ in Filter.atTop,
      (1 - ε) * (z : ℝ) ≤ (Nat.primeCounting z : ℝ) * Real.log z ∧
        (Nat.primeCounting z : ℝ) * Real.log z ≤ (1 + ε) * (z : ℝ) := by
  have h := tendsto_prime_count_log_ratio
  have hlo := h.eventually (eventually_gt_nhds (show 1 - ε < (1 : ℝ) by linarith only [hε]))
  have hhi := h.eventually (eventually_lt_nhds (show (1 : ℝ) < 1 + ε by linarith only [hε]))
  filter_upwards [hlo, hhi, Filter.eventually_ge_atTop (1 : ℕ)] with z hl hh hz
  have hp : 0 < (z : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_one.trans_le hz)
  exact ⟨((lt_div_iff₀ hp).mp hl).le, ((div_lt_iff₀ hp).mp hh).le⟩

/-- The prime number theorem supplies an eventual upper bound for
`π(z) * log z` on natural inputs, with an arbitrarily small positive slack. -/
theorem eventually_prime_count_log_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ z : ℕ in Filter.atTop, (Nat.primeCounting z : ℝ) * Real.log z ≤ (1 + ε) * (z : ℝ) := by
  filter_upwards [eventually_prime_count_log_window hε] with z hz
  exact hz.2

/-- At every exponential cutoff with coefficient strictly above the selected fraction,
the prime number theorem puts all selected products below the cutoff. Their count
therefore achieves every exponential rate below the entropy, measured per prime. -/
theorem eventually_entropy_divisors {r a c : ℝ} (hr : 0 < r) (hr₁ : r < 1) (ha : a < seedEntropy r)
    (hc : r < c) :
    ∀ᶠ z : ℕ in Filter.atTop,
      Real.exp (a * Nat.primeCounting z) ≤
        ((restrictedDivisors ((NumberTheory.PrimeProducts.primeSetLE z).prod id)
              ⌊Real.exp (c * z)⌋₊).card :
          ℝ) := by
  have hε : 0 < (c - r) / r := div_pos (sub_pos.mpr hc) hr
  filter_upwards [eventually_primorial_count_of_entropy hr hr₁ ha, eventually_prime_count_log_le hε,
    Filter.eventually_ge_atTop (1 : ℕ)] with z h hπ hz
  let k := ⌊r * (Nat.primeCounting z : ℝ)⌋₊
  have hz₁ : (1 : ℝ) ≤ z := Nat.one_le_cast.mpr hz
  have hk := Nat.floor_le (mul_nonneg hr.le (Nat.cast_nonneg (Nat.primeCounting z)))
  have heq : r * (1 + (c - r) / r) = c := by
    rw [mul_add, mul_one, mul_comm r ((c - r) / r), div_mul_cancel₀ _ hr.ne']
    ring
  have hsize : (k : ℝ) * Real.log z ≤ c * z :=
    calc
      _ ≤ (r * Nat.primeCounting z) * Real.log z :=
        mul_le_mul_of_nonneg_right hk (Real.log_nonneg hz₁)
      _ = r * (Nat.primeCounting z * Real.log z) := mul_assoc _ _ _
      _ ≤ r * ((1 + (c - r) / r) * z) := mul_le_mul_of_nonneg_left hπ hr.le
      _ = c * z := by rw [← mul_assoc, heq]
  have hpow := Real.exp_le_exp.mpr hsize
  rw [← Real.log_pow, Real.exp_log (pow_pos (zero_lt_one.trans_le hz₁) k)] at hpow
  have hcut : z ^ k ≤ ⌊Real.exp (c * z)⌋₊ := Nat.le_floor (by simpa only [Nat.cast_pow] using hpow)
  have hN := (NumberTheory.PrimeProducts.primeProductLE_pos z).ne'
  apply h.trans (Nat.cast_le.mpr (Finset.card_le_card ?_))
  intro d hd
  obtain ⟨hdN, hdk⟩ := (mem_restrictedDivisors hN).mp hd
  exact (mem_restrictedDivisors hN).mpr ⟨hdN, hdk.trans hcut⟩

/-- For every rate below the entropy of the selected fraction, the logarithmic divisor
count exceeds that rate times `z / log z` at any exponential cutoff above the fraction.
The normalized prime number theorem absorbs the gap to an intermediate entropy rate. -/
theorem eventually_entropy_divisor_log {r a c : ℝ} (hr : 0 < r) (hr₁ : r < 1)
    (ha : a < seedEntropy r) (hc : r < c) :
    ∀ᶠ z : ℕ in Filter.atTop,
      a * ((z : ℝ) / Real.log z) ≤
        Real.log
          ((restrictedDivisors ((NumberTheory.PrimeProducts.primeSetLE z).prod id)
                ⌊Real.exp (c * z)⌋₊).card :
            ℝ) := by
  obtain ⟨b, hab, hb⟩ := exists_between ha
  have ht := tendsto_prime_count_log_ratio.const_mul b
  rw [mul_one] at ht
  filter_upwards [ht.eventually_const_lt hab, eventually_entropy_divisors hr hr₁ hb hc,
    Filter.eventually_gt_atTop (1 : ℕ)] with z hratio hcard hz
  have hlog := Real.log_pos (Nat.one_lt_cast.mpr hz : (1 : ℝ) < z)
  have hz' : (0 : ℝ) < z := Nat.cast_pos.mpr (Nat.zero_lt_one.trans hz)
  change a < b * ((Nat.primeCounting z : ℝ) * Real.log z / z) at hratio
  rw [← mul_div_assoc, ← mul_assoc] at hratio
  have hscale := (lt_div_iff₀ hz').mp hratio
  rw [← mul_div_assoc]
  exact
    ((div_lt_iff₀ hlog).mpr hscale).le.trans
      ((Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le hcard)).mpr hcard)

/-- At distribution exponent `θ`, a positive slack in the seed scale `r / θ + η`
suffices for every divisor entropy rate below `seedEntropy r`. -/
theorem eventually_seed_divisor_entropy {r a θ η : ℝ} (hr : 0 < r) (hr₁ : r < 1)
    (ha : a < seedEntropy r) (hθ : 0 < θ) (hη : 0 < η) :
    ∀ᶠ z : ℕ in Filter.atTop,
      let X := Real.exp ((r / θ + η) * (z : ℝ))
      a * ((z : ℝ) / Real.log z) ≤
        Real.log
          ((restrictedDivisors ((NumberTheory.PrimeProducts.primeSetLE z).prod id) ⌊X ^ θ⌋₊).card :
            ℝ) := by
  have hc : r < (r / θ + η) * θ := by
    rw [add_mul, div_mul_cancel₀ _ hθ.ne']
    exact lt_add_of_pos_right _ (mul_pos hη hθ)
  filter_upwards [eventually_entropy_divisor_log hr hr₁ ha hc] with z hz
  dsimp only
  rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, mul_right_comm]
  exact hz

/-- Any strict gap between the target divisor rate and binary entropy leaves a positive
margin at the chosen distribution exponent, uniformly for sufficiently large cutoffs. -/
theorem exists_seed_divisor_margin {r b θ η : ℝ} (hr : 0 < r) (hr₁ : r < 1) (hb : b < seedEntropy r)
    (hθ : 0 < θ) (hη : 0 < η) :
    ∃ δ : ℝ,
      0 < δ ∧
        ∀ᶠ z : ℕ in Filter.atTop,
          let X := Real.exp ((r / θ + η) * (z : ℝ))
          (b + δ) * ((z : ℝ) / Real.log z) <
            Real.log
              ((restrictedDivisors ((NumberTheory.PrimeProducts.primeSetLE z).prod id)
                    ⌊X ^ θ⌋₊).card :
                ℝ) := by
  obtain ⟨a, hba, ha⟩ := exists_between hb
  obtain ⟨d, hbd, hda⟩ := exists_between hba
  refine ⟨d - b, sub_pos.mpr hbd, ?_⟩
  filter_upwards [eventually_seed_divisor_entropy hr hr₁ ha hθ hη,
    Filter.eventually_gt_atTop (1 : ℕ)] with z h hz
  have hz' : (1 : ℝ) < z := Nat.one_lt_cast.mpr hz
  have hp := div_pos (zero_lt_one.trans hz') (Real.log_pos hz')
  exact (mul_lt_mul_of_pos_right (show b + (d - b) < a by linarith only [hda]) hp).trans_le h

/-- Above the limiting coefficient for a retained fraction, one distribution exponent
and seed scale satisfy both the size budget and a positive divisor-count margin. -/
theorem exists_seed_scale_with_margin {r θ₀ A : ℝ} (hr : 0 < r) (hr' : r < 1 / 2) (hθ : 0 < θ₀)
    (hθ' : θ₀ ≤ 1) (hA : (1 + (1 - θ₀) * (r / θ₀)) / seedEntropy r < A) :
    ∃ θ η K δ : ℝ,
      0 < θ ∧
        θ < θ₀ ∧
          0 < η ∧
            0 < K ∧
              0 < δ ∧
                (1 + (1 - θ) * (r / θ + η)) * K < A ∧
                  ∀ᶠ z : ℕ in Filter.atTop,
                    let X := Real.exp ((r / θ + η) * (z : ℝ))
                    (1 / K + δ) * ((z : ℝ) / Real.log z) <
                      Real.log
                        ((restrictedDivisors ((NumberTheory.PrimeProducts.primeSetLE z).prod id)
                              ⌊X ^ θ⌋₊).card :
                          ℝ) := by
  obtain ⟨θ, α, η, K, ht, ht', hα, hα', hη, hlow, hhigh⟩ := exists_seed_parameters hr hr' hθ hθ' hA
  have hr₁ : r < 1 := by linarith only [hr']
  have he : 0 < seedEntropy r := by
    unfold seedEntropy
    exact
      neg_pos.mpr
        (add_neg (mul_neg_of_pos_of_neg hr (Real.log_neg hr hr₁))
          (mul_neg_of_pos_of_neg (sub_pos.mpr hr₁)
            (Real.log_neg (sub_pos.mpr hr₁) (by linarith only [hr]))))
  have hK := pos_of_mul_pos_right (zero_lt_one.trans hlow) (mul_pos hα he).le
  have hb := ((div_lt_iff₀ hK).mpr hlow).trans (mul_lt_of_lt_one_left he hα')
  obtain ⟨δ, hδ, hm⟩ := exists_seed_divisor_margin hr hr₁ hb ht hη
  exact ⟨θ, η, K, δ, ht, ht', hη, hK, hδ, hhigh, hm⟩

/-- For every positive slack in the exponential seed scale, all sufficiently
large natural cutoffs admit the one-third products at distribution exponent
`83/200`. The prime number theorem controls the logarithmic size of each product. -/
theorem eventually_third_divisor_log {η : ℝ} (hη : 0 < η) :
    ∀ᶠ z : ℕ in Filter.atTop,
      let m := Nat.primeCounting z / 3
      let N := (NumberTheory.PrimeProducts.primeSetLE z).prod id
      let X := Real.exp ((200 / 249 + η) * (z : ℝ))
      (m : ℝ) * Real.log (27 / 4) - Real.log (3 * (m : ℝ) + 1) ≤
        Real.log ((restrictedDivisors N ⌊X ^ (83 / 200 : ℝ)⌋₊).card : ℝ) := by
  have hε : 0 < (249 / 200 : ℝ) * η := mul_pos (by norm_num only) hη
  filter_upwards [eventually_prime_count_log_le hε, Filter.eventually_ge_atTop (2 : ℕ)] with z
    hcount hz
  have hm : 3 * (Nat.primeCounting z / 3) ≤ Nat.primeCounting z := Nat.mul_div_le _ _
  have hzpos : 0 < z := Nat.zero_lt_two.trans_le hz
  have hlog : 0 ≤ Real.log (z : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (le_trans (by decide : 1 ≤ 2) hz))
  have hmc : 3 * ((Nat.primeCounting z / 3 : ℕ) : ℝ) ≤ (Nat.primeCounting z : ℝ) := by
    exact_mod_cast hm
  apply third_divisor_log_at_83_200 hzpos (Real.exp_pos _) hm
  rw [Real.log_exp]
  nlinarith only [mul_le_mul_of_nonneg_right hmc hlog, hcount]

/-- Squared logarithms are eventually smaller than any positive linear
multiple of the natural input. This absorbs the floor and binomial losses. -/
private theorem eventually_log_sq_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ z : ℕ in Filter.atTop, Real.log (z : ℝ) ^ 2 ≤ ε * (z : ℝ) := by
  have h := (isLittleO_log_rpow_rpow_atTop (s := 1) 2 (by norm_num only)).tendsto_div_nhds_zero
  have hn := h.comp tendsto_natCast_atTop_atTop
  have he := hn.eventually (eventually_lt_nhds hε)
  filter_upwards [he, Filter.eventually_ge_atTop (1 : ℕ)] with z hz h₁
  have hh : Real.log (z : ℝ) ^ 2 / (z : ℝ) < ε := by
    simpa only [Function.comp_apply, Real.rpow_one, ← Real.rpow_natCast, Nat.cast_ofNat] using hz
  exact ((div_lt_iff₀ (Nat.cast_pos.mpr (Nat.zero_lt_one.trans_le h₁))).mp hh).le

/-- A weighted prime-count lower bound gives the entropy bound at the
same scale when the squared logarithm controls the rounding and log losses. -/
private theorem floor_entropy_at {k : ℕ} (hk0 : 0 < k) {a δ : ℝ} (ha : 0 < a) {z : ℕ} (hz : 4 ≤ z)
    (hc : (1 - δ / (2 * a)) * (z : ℝ) ≤ (Nat.primeCounting z : ℝ) * Real.log z)
    (herror : Real.log z ^ 2 ≤ (δ / (2 * ((k : ℝ) * a + 2))) * z) :
    let m := Nat.primeCounting z / k
    (a - δ) * ((z : ℝ) / Real.log z) ≤
      ((k : ℝ) * (m : ℝ)) * a - Real.log ((k : ℝ) * (m : ℝ) + 1) := by
  let ε := δ / (2 * a)
  let κ := (k : ℝ) * a + 2
  have hk : 0 < κ :=
    add_pos_of_nonneg_of_pos (mul_nonneg (Nat.cast_nonneg k) ha.le) (by norm_num only)
  have heq : a * ε = δ / 2 := by
    dsimp only [ε]
    rw [← div_div, mul_comm a, div_mul_cancel₀ _ ha.ne']
  have hq : κ * (δ / (2 * κ)) = δ / 2 := by rw [← div_div, mul_comm κ, div_mul_cancel₀ _ hk.ne']
  let m := Nat.primeCounting z / k
  let l := Real.log (z : ℝ)
  have hp : (0 : ℝ) < l := Real.log_pos (Nat.one_lt_cast.mpr ((by decide : 1 < 4).trans_le hz))
  have hdecomp : k * m + Nat.primeCounting z % k = Nat.primeCounting z := Nat.div_add_mod _ _
  have hm : (Nat.primeCounting z : ℝ) ≤ (k : ℝ) * (m : ℝ) + k := by
    have hr := Nat.mod_lt (Nat.primeCounting z) hk0
    exact_mod_cast hdecomp.ge.trans (Nat.add_le_add_left hr.le (k * m))
  have hπ : Nat.primeCounting z ≤ z + 1 := by
    rw [← Nat.primesLE_card_eq_primeCounting, Nat.primesLE_eq_filter_range]
    exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
  have hmz : (k : ℝ) * (m : ℝ) + 1 ≤ (z : ℝ) + 2 := by
    exact_mod_cast
      (Nat.succ_le_succ ((Nat.mul_div_le (Nat.primeCounting z) k).trans hπ) : k * m + 1 ≤ z + 2)
  have hzR : (2 : ℝ) ≤ z := by exact_mod_cast (by decide : 2 ≤ 4).trans hz
  have hOne : 1 ≤ l := by
    have hz4 : (4 : ℝ) ≤ z := by exact_mod_cast hz
    have h4 := Real.log_le_log (by norm_num only : (0 : ℝ) < 4) hz4
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num only, Real.log_pow] at h4
    norm_num only [Nat.cast_ofNat] at h4
    change 1 ≤ Real.log (z : ℝ)
    linarith only [h4, Real.log_two_gt_d9]
  have hzPow : (z : ℝ) + 2 ≤ (z : ℝ) ^ 2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hzR) (add_nonneg (Nat.cast_nonneg z) zero_le_one)]
  have hlog : Real.log ((k : ℝ) * (m : ℝ) + 1) ≤ 2 * l := by
    have hpos : 0 < (k : ℝ) * (m : ℝ) + 1 :=
      add_pos_of_nonneg_of_pos (mul_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg m)) zero_lt_one
    have hb := Real.log_le_log hpos (hmz.trans hzPow)
    rwa [Real.log_pow, Nat.cast_ofNat] at hb
  have hm' : (1 - ε) * (z : ℝ) ≤ ((k : ℝ) * (m : ℝ) + (k : ℝ)) * l :=
    hc.trans (mul_le_mul_of_nonneg_right hm hp.le)
  have hmain := mul_le_mul_of_nonneg_left hm' ha.le
  have herr := mul_le_mul_of_nonneg_left herror hk.le
  rw [← mul_assoc, hq] at herr
  have hlog' := mul_le_mul_of_nonneg_right hlog hp.le
  change (a - δ) * ((z : ℝ) / l) ≤ _
  rw [← mul_div_assoc, div_le_iff₀ hp]
  have hmain' : a * (z : ℝ) - δ / 2 * (z : ℝ) ≤ a * (((k : ℝ) * (m : ℝ) + (k : ℝ)) * l) := by
    calc
      _ = a * ((1 - ε) * (z : ℝ)) := by
        rw [← heq]; ring
      _ ≤ _ := hmain
  change κ * (l ^ 2) ≤ δ / 2 * (z : ℝ) at herr
  dsimp only [κ] at herr
  have hLoss : (k : ℝ) * a * l ≤ (k : ℝ) * a * l ^ 2 :=
    mul_le_mul_of_nonneg_left (by simpa only [pow_two] using le_mul_of_one_le_right hp.le hOne)
      (mul_nonneg (Nat.cast_nonneg k) ha.le)
  nlinarith only [hmain', herr, hlog', hLoss]

/-- Removing the floor and binomial prefactor loses an arbitrarily small
fraction of the logarithmic count on the prime number theorem scale. -/
private theorem eventually_floor_entropy {k : ℕ} (hk0 : 0 < k) {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ) :
    ∀ᶠ z : ℕ in Filter.atTop,
      let m := Nat.primeCounting z / k
      (a - δ) * ((z : ℝ) / Real.log z) ≤
        ((k : ℝ) * (m : ℝ)) * a - Real.log ((k : ℝ) * (m : ℝ) + 1) := by
  have he : 0 < δ / (2 * a) := div_pos hδ (mul_pos (by norm_num only) ha)
  have hk : 0 < (k : ℝ) * a + 2 :=
    add_pos_of_nonneg_of_pos (mul_nonneg (Nat.cast_nonneg k) ha.le) (by norm_num only)
  filter_upwards [eventually_prime_count_log_window he,
    eventually_log_sq_le (div_pos hδ (mul_pos (by norm_num only : (0 : ℝ) < 2) hk)),
    Filter.eventually_ge_atTop (4 : ℕ)] with z hc herror hz
  exact floor_entropy_at hk0 ha hz hc.1 herror

/-- At exponent `83/200`, the one-third selection supplies the full entropy
coefficient as an eventual lower bound with arbitrary positive slack.
The floor loss and the binomial prefactor contribute only squared-logarithmic
errors after normalization by the input over its logarithm. -/
theorem eventually_third_entropy_lower {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) :
    ∀ᶠ z : ℕ in Filter.atTop,
      let N := (NumberTheory.PrimeProducts.primeSetLE z).prod id
      let X := Real.exp ((200 / 249 + η) * (z : ℝ))
      (Real.log (27 / 4) / 3 - δ) * ((z : ℝ) / Real.log z) ≤
        Real.log ((restrictedDivisors N ⌊X ^ (83 / 200 : ℝ)⌋₊).card : ℝ) := by
  have ha : 0 < Real.log (27 / 4) / 3 :=
    div_pos (Real.log_pos (by norm_num only)) (by norm_num only)
  filter_upwards [eventually_floor_entropy (k := 3) (by decide) ha hδ,
    eventually_third_divisor_log hη] with z hFloor hDiv
  let m := Nat.primeCounting z / 3
  have he : (3 * (m : ℝ)) * (Real.log (27 / 4) / 3) = (m : ℝ) * Real.log (27 / 4) := by ring
  change _ ≤ (3 * (m : ℝ)) * (Real.log (27 / 4) / 3) - _ at hFloor
  rw [he] at hFloor
  exact hFloor.trans hDiv

/-- The one-third divisor count at exponent `83/200` exceeds the
coefficient-2.31 target with an additional logarithmic margin of
`z/(10000 log z)`, by the rational lower bound on binary entropy. -/
theorem eventually_third_margin_231 :
    ∀ᶠ z : ℕ in Filter.atTop,
      let N := (NumberTheory.PrimeProducts.primeSetLE z).prod id
      let X := Real.exp ((200 / 249 + 1 / 100000) * (z : ℝ))
      let β := 1 + (1 - 83 / 200) * ((1 / 3) / (83 / 200) + 1 / 100000)
      (β / (231 / 100) + 1 / 10000) * ((z : ℝ) / Real.log z) <
        Real.log ((restrictedDivisors N ⌊X ^ (83 / 200 : ℝ)⌋₊).card : ℝ) := by
  let H := seedEntropy (1 / 3)
  have hH : 0 < H := (by norm_num only : (0 : ℝ) < 1273 / 2000).trans seedEntropy_third_lower
  have hδ : 0 < H / 10000 := div_pos hH (by norm_num only)
  filter_upwards [eventually_third_entropy_lower (η := 1 / 100000) (by norm_num only) hδ,
    Filter.eventually_ge_atTop (2 : ℕ)] with z h hz
  have hz' : (1 : ℝ) < z := Nat.one_lt_cast.mpr hz
  have hratio : 0 < (z : ℝ) / Real.log z := div_pos (zero_lt_one.trans hz') (Real.log_pos hz')
  have hcoef :
    (1 + (1 - 83 / 200) * ((1 / 3) / (83 / 200) + 1 / 100000)) / (231 / 100) + 1 / 10000 <
      (9999 / 10000) * H := by
    exact
      (by norm_num only : _ < (9999 / 10000 : ℝ) * (1273 / 2000)).trans_le
        (mul_le_mul_of_nonneg_left seedEntropy_third_lower.le (by norm_num only))
  have he : Real.log (27 / 4) / 3 - H / 10000 = (9999 / 10000) * H := by
    rw [← seedEntropy_third]
    change H - H / 10000 = _
    ring
  rw [he] at h
  exact (mul_lt_mul_of_pos_right hcoef hratio).trans_le h

/-- At the fixed scale for coefficient `2.31`, the logarithmic divisor count
eventually exceeds the required rational multiple of `z / log z`.
The strict inequality uses the certified entropy margin. -/
theorem eventually_third_count_231 :
    ∀ᶠ z : ℕ in Filter.atTop,
      let N := (NumberTheory.PrimeProducts.primeSetLE z).prod id
      let X := Real.exp ((200 / 249 + 1 / 100000) * (z : ℝ))
      let β := 1 + (1 - 83 / 200) * ((1 / 3) / (83 / 200) + 1 / 100000)
      (β / (231 / 100)) * ((z : ℝ) / Real.log z) <
        Real.log ((restrictedDivisors N ⌊X ^ (83 / 200 : ℝ)⌋₊).card : ℝ) := by
  filter_upwards [eventually_third_margin_231, Filter.eventually_ge_atTop (2 : ℕ)] with z h hz
  have hz' : (1 : ℝ) < z := by exact_mod_cast (Nat.one_lt_two.trans_le hz)
  exact
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by norm_num only))
          (div_nonneg (Nat.cast_nonneg z) (Real.log_pos hz').le)).trans_lt
      h

/-- Any fixed exceptional cardinality has logarithmic cost below every positive
multiple of the normalized primorial scale for sufficiently large cutoffs. -/
theorem eventually_exception_cost_le (D : ℕ) {δ : ℝ} (hδ₀ : 0 < δ) :
    ∀ᶠ z : ℕ in Filter.atTop,
      ∀ E : Finset ℕ, E.card ≤ D → Real.log (2 ^ E.card : ℝ) ≤ δ * ((z : ℝ) / Real.log z) := by
  let C : ℝ := (D : ℝ) + 1
  have hC : 0 < C := add_pos_of_nonneg_of_pos (Nat.cast_nonneg D) zero_lt_one
  have hδ : 0 < δ / C := div_pos hδ₀ hC
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (1 : ℝ)
  filter_upwards [eventually_log_sq_le hδ, hlog] with z hsq hl
  intro E hE
  change 1 ≤ Real.log z at hl
  have hL := zero_lt_one.trans_le hl
  have hbudget : C ≤ δ * ((z : ℝ) / Real.log z) := by
    rw [← mul_div_assoc, le_div_iff₀ hL]
    have h := (le_self_pow₀ hl (by decide : 2 ≠ 0)).trans hsq
    rw [div_mul_eq_mul_div, le_div_iff₀ hC] at h
    exact (mul_comm _ _).le.trans h
  have hlog₂ : Real.log 2 ≤ 1 := by
    simpa only [show (2 : ℝ) - 1 = 1 by norm_num only] using
      Real.log_le_sub_one_of_pos (by norm_num only : (0 : ℝ) < 2)
  rw [Real.log_pow]
  have hc : (E.card : ℝ) ≤ D := by exact_mod_cast hE
  exact
    (mul_le_of_le_one_right (Nat.cast_nonneg _) hlog₂).trans
      (hc.trans ((le_add_of_nonneg_right zero_le_one).trans hbudget))

/-- A fixed exceptional cardinality eventually costs at most half the entropy margin. -/
theorem eventually_fixed_exception_cost (D : ℕ) :
    ∀ᶠ z : ℕ in Filter.atTop,
      ∀ E : Finset ℕ,
        E.card ≤ D → Real.log (2 ^ E.card : ℝ) ≤ (1 / 20000 : ℝ) * ((z : ℝ) / Real.log z) := by
  exact eventually_exception_cost_le D (by norm_num only)

/-- Removing exceptional factors preserves the one-third divisor mass whenever their
logarithmic cost fits in half the entropy margin at the current scale. -/
theorem eventually_third_mass_of_cost :
    ∀ᶠ z : ℕ in Filter.atTop,
      let N := (NumberTheory.PrimeProducts.primeSetLE z).prod id
      let X := Real.exp ((200 / 249 + 1 / 100000) * (z : ℝ))
      let β := 1 + (1 - 83 / 200) * ((1 / 3) / (83 / 200) + 1 / 100000)
      ∀ E : Finset ℕ,
        Real.log (2 ^ E.card : ℝ) ≤ (1 / 20000 : ℝ) * ((z : ℝ) / Real.log z) →
          Real.exp ((β / (231 / 100) + 1 / 20000) * ((z : ℝ) / Real.log z)) <
            (restrictedDivisors (exceptionalFreePartForModulus N E 1)
                ⌊X ^ (83 / 200 : ℝ)⌋₊).card := by
  filter_upwards [eventually_third_margin_231, Filter.eventually_ge_atTop (2 : ℕ)] with z hm hz
  dsimp only at hm ⊢
  intro E hcost
  let N := (NumberTheory.PrimeProducts.primeSetLE z).prod id
  let X := Real.exp ((200 / 249 + 1 / 100000) * (z : ℝ))
  let Y := ⌊X ^ (83 / 200 : ℝ)⌋₊
  have hL := Real.log_nonneg (Nat.one_le_cast.mpr (Nat.le_trans (by decide : 1 ≤ 2) hz))
  have hloss :
    ((restrictedDivisors N Y).card : ℝ) ≤
      (2 : ℝ) ^ E.card * (restrictedDivisors (exceptionalFreePartForModulus N E 1) Y).card := by
    exact_mod_cast
      restrictedDivisors_exceptional_loss N E 1 Y
        (NumberTheory.PrimeProducts.primeProductLE_pos z).ne'
        (NumberTheory.PrimeProducts.primeProductLE_data z).1
  have hcard : 0 < ((restrictedDivisors N Y).card : ℝ) := by
    apply lt_of_le_of_ne (Nat.cast_nonneg _)
    intro he
    rw [show (restrictedDivisors N Y).card = _ from rfl, ← he, Real.log_zero] at hm
    exact (not_lt_of_ge (mul_nonneg (by norm_num only) (div_nonneg (Nat.cast_nonneg z) hL))) hm
  have he := Real.exp_lt_exp.mpr hm
  rw [Real.exp_log hcard] at he
  have htwo : (0 : ℝ) < 2 ^ E.card := pow_pos (by norm_num only) _
  apply lt_of_mul_lt_mul_left _ htwo.le
  rw [← Real.exp_log htwo, ← Real.exp_add, Real.exp_log htwo]
  apply lt_of_le_of_lt (Real.exp_le_exp.mpr ?_) (he.trans_le hloss)
  linarith only [hcost]

/-- For any fixed bound on the number of exceptional moduli, deleting
their selected prime factors preserves half the coefficient-2.31 margin.
The discarded factor `2^D` fits into the other half as `z/log z` grows. -/
theorem eventually_third_exceptional_mass (D : ℕ) :
    ∀ᶠ z : ℕ in Filter.atTop,
      let N := (NumberTheory.PrimeProducts.primeSetLE z).prod id
      let X := Real.exp ((200 / 249 + 1 / 100000) * (z : ℝ))
      let β := 1 + (1 - 83 / 200) * ((1 / 3) / (83 / 200) + 1 / 100000)
      ∀ E : Finset ℕ,
        E.card ≤ D →
          Real.exp ((β / (231 / 100) + 1 / 20000) * ((z : ℝ) / Real.log z)) <
            (restrictedDivisors (exceptionalFreePartForModulus N E 1)
                ⌊X ^ (83 / 200 : ℝ)⌋₊).card := by
  filter_upwards [eventually_third_mass_of_cost, eventually_fixed_exception_cost D] with z hm hc
  exact fun E hE ↦ hm E (hc E hE)

/-- After deleting exceptional moduli, a pointwise theta lower bound on
the remaining one-third divisors yields more than `T` primes at one
quotient. The entropy margin absorbs the cost of removing log weights. -/
theorem eventually_third_seed_primes_above :
    ∀ᶠ z : ℕ in Filter.atTop,
      let N := (NumberTheory.PrimeProducts.primeSetLE z).prod id
      let X := Real.exp ((200 / 249 + 1 / 100000) * (z : ℝ))
      let β := 1 + (1 - 83 / 200) * ((1 / 3) / (83 / 200) + 1 / 100000)
      ∀ E : Finset ℕ,
        Real.log (2 ^ E.card : ℝ) ≤ (1 / 20000 : ℝ) * ((z : ℝ) / Real.log z) →
          (∀ e ∈ E, 1 < e) →
          ∀ q : ℕ,
            (q : ℝ) + 1 ≤ Real.exp ((β / (231 / 100) + 1 / 40000) * (z / Real.log z)) →
              (∀ d : ℕ,
                q < d →
                  d ∣ N →
                  (d : ℝ) ≤ X ^ (83 / 200 : ℝ) →
                  (∀ e ∈ E, ¬e ∣ d) →
                  X ^ (1 - 83 / 200 : ℝ) / 2 ≤
                    thetaInProgressionReal ((d : ℝ) * X ^ (1 - 83 / 200 : ℝ)) d 1) →
              ∀ T : ℕ,
                (T : ℝ) ≤ Real.exp ((β / (231 / 100) + 1 / 40000) * (z / Real.log z)) →
                  ∃ k : ℕ,
                    0 < k ∧
                      k ≤ ⌈X ^ (1 - 83 / 200 : ℝ)⌉₊ ∧
                      ∃ P : Finset ℕ,
                        T < P.card ∧
                          ∀ p ∈ P, Nat.Prime p ∧ p ≤ ⌊X⌋₊ ∧ ∃ d, q < d ∧ d ∣ N ∧ p = d * k + 1 := by
  filter_upwards [eventually_third_mass_of_cost,
    eventually_log_sq_le (ε := 1 / 80000) (by norm_num only),
    Filter.eventually_ge_atTop (4 : ℕ)] with z hmass hsq hz
  dsimp only at hmass ⊢
  intro E hE he q hq hθ T hT
  let N := (NumberTheory.PrimeProducts.primeSetLE z).prod id
  let X := Real.exp ((200 / 249 + 1 / 100000) * (z : ℝ))
  let F := exceptionalFreePartForModulus N E 1
  let S := restrictedDivisors F ⌊X ^ (83 / 200 : ℝ)⌋₊
  have hz₄ : (4 : ℝ) ≤ z := by exact_mod_cast hz
  have hz₁ : (1 : ℝ) < z := (by norm_num only : (1 : ℝ) < 4).trans_le hz₄
  have hX : 1 < X := Real.one_lt_exp_iff.mpr (mul_pos (by norm_num only) (zero_lt_one.trans hz₁))
  have hL := Real.log_pos hz₁
  have hpow : 2 * Real.log z ≤ (1 / 40000 : ℝ) * ((z : ℝ) / Real.log z) := by
    rw [← mul_div_assoc, le_div_iff₀ hL]
    nlinarith only [hsq]
  have hloss : 4 * Real.log X + 1 ≤ Real.exp ((1 / 40000) * ((z : ℝ) / Real.log z)) := by
    calc
      _ ≤ (z : ℝ) ^ 2 := by
        rw [show Real.log X = _ from Real.log_exp _]
        nlinarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) z) (sub_nonneg.mpr hz₄), hz₄,
          Nat.cast_nonneg (α := ℝ) z]
      _ = Real.exp (2 * Real.log z) := by
        rw [two_mul, Real.exp_add, Real.exp_log (zero_lt_one.trans hz₁), pow_two]
      _ ≤ _ := Real.exp_le_exp.mpr hpow
  have hmargin : 4 * (T : ℝ) * Real.log X + (q + 1 : ℝ) < S.card := by
    let V :=
      Real.exp
        (((1 + (1 - 83 / 200) * ((1 / 3) / (83 / 200) + 1 / 100000)) / (231 / 100) + 1 / 40000) *
          ((z : ℝ) / Real.log z))
    have h₁ :=
      mul_le_mul_of_nonneg_right hT
        (mul_nonneg (by norm_num only : (0 : ℝ) ≤ 4) (Real.log_pos hX).le)
    have ha : 4 * (T : ℝ) * Real.log X + (q + 1 : ℝ) ≤ V * (4 * Real.log X + 1) := by
      change (T : ℝ) * (4 * Real.log X) ≤ V * (4 * Real.log X) at h₁
      change (q : ℝ) + 1 ≤ V at hq
      linarith only [h₁, hq]
    refine (ha.trans (mul_le_mul_of_nonneg_left hloss (Real.exp_pos _).le)).trans_lt ?_
    dsimp only [V]
    rw [← Real.exp_add]
    exact
      (Real.exp_le_exp.mpr
            (by
              ring_nf; exact le_rfl)).trans_lt
        (hmass E hE)
  have hN := (NumberTheory.PrimeProducts.primeProductLE_pos z).ne'
  have hsqN := (NumberTheory.PrimeProducts.primeProductLE_data z).1
  have hF := exceptionalFreePartForModulus_properties N E 1 hN hsqN
  have hS (d : ℕ) (hd : d ∈ S) := (mem_restrictedDivisors hF.1.ne_zero).mp hd
  have hbounds (d : ℕ) (hd : d ∈ S) : 0 < d ∧ (d : ℝ) ≤ X ^ (83 / 200 : ℝ) :=
    ⟨Nat.pos_of_dvd_of_pos (hS d hd).1 (Nat.pos_of_ne_zero hF.1.ne_zero),
      (show (d : ℝ) ≤ (⌊X ^ (83 / 200 : ℝ)⌋₊ : ℕ) by exact_mod_cast (hS d hd).2).trans
        (Nat.floor_le (Real.rpow_nonneg (Real.exp_pos _).le _))⟩
  have havoid (d : ℕ) (hd : d ∈ S) : ∀ e ∈ E, ¬e ∣ d := by
    simpa only [mul_one] using
      exceptionalFreePartForModulus_divisors_avoid N E 1 hN hsqN he
        (fun e hm h ↦ (not_le_of_gt (he e hm)) (Nat.le_of_dvd Nat.one_pos h))
        (Nat.coprime_one_right N) d (hS d hd).1
  obtain ⟨k, hk, hkX, P, hP, hp⟩ :=
    seed_primes_of_divisor_theta (by norm_num only) hX (largeRestrictedDivisors F _ q) T
      (fun d hd ↦ hbounds d (Finset.mem_filter.mp hd).1)
      (fun d hd ↦
        hθ d (Finset.mem_filter.mp hd).2 ((hS d (Finset.mem_filter.mp hd).1).1.trans hF.2.2.1)
          (hbounds d (Finset.mem_filter.mp hd).1).2 (havoid d (Finset.mem_filter.mp hd).1))
      (by
        have h := restrictedDivisors_card_sub_threshold_le_large F ⌊X ^ (83 / 200 : ℝ)⌋₊ q
        have hn := Nat.sub_le_iff_le_add.mp h
        change S.card ≤ _ at hn
        have hr := (Nat.cast_le (α := ℝ)).mpr hn
        simp only [Nat.cast_add, Nat.cast_one] at hr
        linarith only [hr, hmargin])
  refine ⟨k, hk, hkX, P, hP, fun p hm ↦ ?_⟩
  obtain ⟨hpp, hpx, d, hd, heq⟩ := hp p hm
  exact
    ⟨hpp, hpx, d, (Finset.mem_filter.mp hd).2, (hS d (Finset.mem_filter.mp hd).1).1.trans hF.2.2.1,
      heq⟩

/-- Specialize the large-divisor seed supply to a zero lower cutoff. -/
theorem eventually_third_seed_primes_of_cost :
    ∀ᶠ z : ℕ in Filter.atTop,
      let N := (NumberTheory.PrimeProducts.primeSetLE z).prod id
      let X := Real.exp ((200 / 249 + 1 / 100000) * (z : ℝ))
      let β := 1 + (1 - 83 / 200) * ((1 / 3) / (83 / 200) + 1 / 100000)
      ∀ E : Finset ℕ,
        Real.log (2 ^ E.card : ℝ) ≤ (1 / 20000 : ℝ) * ((z : ℝ) / Real.log z) →
          (∀ e ∈ E, 1 < e) →
          (∀ d : ℕ,
            0 < d →
              (d : ℝ) ≤ X ^ (83 / 200 : ℝ) →
              (∀ e ∈ E, ¬e ∣ d) →
              X ^ (1 - 83 / 200 : ℝ) / 2 ≤
                thetaInProgressionReal ((d : ℝ) * X ^ (1 - 83 / 200 : ℝ)) d 1) →
          ∀ T : ℕ,
            (T : ℝ) ≤ Real.exp ((β / (231 / 100) + 1 / 40000) * (z / Real.log z)) →
              ∃ k : ℕ,
                0 < k ∧
                  k ≤ ⌈X ^ (1 - 83 / 200 : ℝ)⌉₊ ∧
                  ∃ P : Finset ℕ,
                    T < P.card ∧ ∀ p ∈ P, Nat.Prime p ∧ p ≤ ⌊X⌋₊ ∧ ∃ d, d ∣ N ∧ p = d * k + 1 := by
  filter_upwards [eventually_third_seed_primes_above, Filter.eventually_ge_atTop (2 : ℕ)] with z hz
    htwo
  dsimp only at hz ⊢
  intro E hc he hθ T hT
  have hzpos : 1 ≤ (z : ℝ) := Nat.one_le_cast.mpr (Nat.le_trans (by decide : 1 ≤ 2) htwo)
  obtain ⟨k, hk, hK, P, hP, h⟩ :=
    hz E hc he 0
      (by
        rw [Nat.cast_zero, zero_add]
        exact
          Real.one_le_exp
            (mul_nonneg (by norm_num only)
              (div_nonneg (Nat.cast_nonneg z) (Real.log_nonneg hzpos))))
      (fun d hd _ ↦ hθ d hd) T hT
  refine ⟨k, hk, hK, P, hP, fun p hp ↦ ?_⟩
  obtain ⟨hpr, hpx, d, _, hd, heq⟩ := h p hp
  exact ⟨hpr, hpx, d, hd, heq⟩

/-- After deleting exceptional moduli, a pointwise theta lower bound on
the remaining one-third divisors yields more than `T` primes at one
quotient. The entropy margin absorbs the cost of removing log weights. -/
theorem eventually_third_seed_primes (D : ℕ) :
    ∀ᶠ z : ℕ in Filter.atTop,
      let N := (NumberTheory.PrimeProducts.primeSetLE z).prod id
      let X := Real.exp ((200 / 249 + 1 / 100000) * (z : ℝ))
      let β := 1 + (1 - 83 / 200) * ((1 / 3) / (83 / 200) + 1 / 100000)
      ∀ E : Finset ℕ,
        E.card ≤ D →
          (∀ e ∈ E, 1 < e) →
          (∀ d : ℕ,
            0 < d →
              (d : ℝ) ≤ X ^ (83 / 200 : ℝ) →
              (∀ e ∈ E, ¬e ∣ d) →
              X ^ (1 - 83 / 200 : ℝ) / 2 ≤
                thetaInProgressionReal ((d : ℝ) * X ^ (1 - 83 / 200 : ℝ)) d 1) →
          ∀ T : ℕ,
            (T : ℝ) ≤ Real.exp ((β / (231 / 100) + 1 / 40000) * (z / Real.log z)) →
              ∃ k : ℕ,
                0 < k ∧
                  k ≤ ⌈X ^ (1 - 83 / 200 : ℝ)⌉₊ ∧
                  ∃ P : Finset ℕ,
                    T < P.card ∧ ∀ p ∈ P, Nat.Prime p ∧ p ≤ ⌊X⌋₊ ∧ ∃ d, d ∣ N ∧ p = d * k + 1 := by
  filter_upwards [eventually_third_seed_primes_of_cost, eventually_fixed_exception_cost D] with z hp
    hc
  exact fun E hE ↦ hp E (hc E hE)

/-- Adjacent weighted coefficients in the expansion of `(3 + 5)^n`
satisfy the cross-multiplied ratio. -/
private theorem eighth_weight_step {n j : ℕ} (hj : j < n) :
    (3 : ℕ) ^ (j + 1) * 5 ^ (n - (j + 1)) * n.choose (j + 1) * (5 * (j + 1)) =
      3 ^ j * 5 ^ (n - j) * n.choose j * (3 * (n - j)) := by
  have h5 : (5 : ℕ) ^ (n - j) = 5 ^ (n - (j + 1)) * 5 := by
    have he : n - j = n - (j + 1) + 1 := by
      rw [← Nat.sub_sub, Nat.sub_add_cancel (Nat.sub_pos_of_lt hj)]
    rw [he, pow_succ]
  rw [pow_succ, h5]
  calc
    _ = (3 ^ j * 3 * (5 ^ (n - (j + 1)) * 5)) * (n.choose (j + 1) * (j + 1)) := by ring
    _ = (3 ^ j * 3 * (5 ^ (n - (j + 1)) * 5)) * (n.choose j * (n - j)) := by
      rw [Nat.choose_succ_right_eq]
    _ = _ := by ring

/-- The maximum of the weighted binomial entries of `(3 + 5)^(8*m)`
occurs at index `3*m`. -/
private theorem eighth_weight_le (m j : ℕ) (hj : j ≤ 8 * m) :
    (3 : ℕ) ^ j * 5 ^ (8 * m - j) * (8 * m).choose j ≤
      3 ^ (3 * m) * 5 ^ (8 * m - 3 * m) * (8 * m).choose (3 * m) := by
  let w := fun k : ℕ ↦ 3 ^ k * 5 ^ (8 * m - k) * (8 * m).choose k
  apply
    weight_le_peak (c := 3 * m) w (fun k ↦ 3 * (8 * m - k)) (by decide : 0 < 5)
      (by linarith only [Nat.zero_le m])
      (fun _ _ h ↦ Nat.mul_le_mul_left _ (Nat.sub_le_sub_left h _)) _ _ hj
  · rw [Nat.sub_eq_of_eq_add (by ring : 8 * m = 5 * m + 3 * m)]
    ring
  · exact fun _ h ↦ eighth_weight_step h

/-- The weighted binomial maximum gives the explicit count used by the
three-eighths selection. -/
theorem three_eighths_choose_lower (m : ℕ) :
    8 ^ (8 * m) ≤ (8 * m + 1) * (3 ^ 3 * 5 ^ 5) ^ m * (8 * m).choose (3 * m) := by
  have hsum := add_pow (3 : ℕ) 5 (8 * m)
  norm_num only [Nat.reduceAdd, Nat.cast_id] at hsum
  have hbound :
    (∑ j ∈ Finset.range (8 * m + 1), 3 ^ j * 5 ^ (8 * m - j) * (8 * m).choose j) ≤
      ∑ _j ∈ Finset.range (8 * m + 1), 3 ^ (3 * m) * 5 ^ (8 * m - 3 * m) * (8 * m).choose (3 * m) :=
    Finset.sum_le_sum
      (fun j hj => eighth_weight_le m j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
  rw [← hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hbound
  have he : (3 : ℕ) ^ (3 * m) * 5 ^ (8 * m - 3 * m) = (3 ^ 3 * 5 ^ 5) ^ m := by
    rw [Nat.sub_eq_of_eq_add (by ring : 8 * m = 5 * m + 3 * m), pow_mul 3 3, pow_mul 5 5, mul_pow]
  rw [he, ← mul_assoc] at hbound
  exact hbound

/-- The three-eighths count applies to the full primorial at the cutoff
`z^(3*m)` whenever at least `8*m` primes are available. -/
theorem three_eighths_divisor_lower {z m : ℕ} (hm : 8 * m ≤ Nat.primeCounting z) :
    let N := (NumberTheory.PrimeProducts.primeSetLE z).prod id
    8 ^ (8 * m) ≤
      (8 * m + 1) * (3 ^ 3 * 5 ^ 5) ^ m * (restrictedDivisors N (z ^ (3 * m))).card := by
  have hc := (Nat.choose_le_choose (3 * m) hm).trans (choose_le_primorial_power_count z (3 * m))
  exact (three_eighths_choose_lower m).trans (Nat.mul_le_mul_left _ hc)

/-- The three-eighths entropy bounds the logarithmic divisor count after
subtracting the logarithm of the number of binomial terms. -/
theorem three_eighths_divisor_log_lower {z m a : ℕ} (hm : 8 * m ≤ Nat.primeCounting z)
    (ha : z ^ (3 * m) ≤ a) :
    let N := (NumberTheory.PrimeProducts.primeSetLE z).prod id
    (8 * (m : ℝ)) * seedEntropy (3 / 8) - Real.log (8 * (m : ℝ) + 1) ≤
      Real.log ((restrictedDivisors N a).card : ℝ) := by
  let N := (NumberTheory.PrimeProducts.primeSetLE z).prod id
  let K := (restrictedDivisors N a).card
  have hN := (NumberTheory.PrimeProducts.primeProductLE_pos z).ne'
  have hs : restrictedDivisors N (z ^ (3 * m)) ⊆ restrictedDivisors N a := by
    intro d hd
    obtain ⟨hdN, hdle⟩ := (mem_restrictedDivisors hN).mp hd
    exact (mem_restrictedDivisors hN).mpr ⟨hdN, hdle.trans ha⟩
  have h := (three_eighths_divisor_lower hm).trans (Nat.mul_le_mul_left _ (Finset.card_le_card hs))
  have hK : 0 < K := by
    by_contra! hzero
    have hz := Nat.eq_zero_of_le_zero hzero
    have hh : 8 ^ (8 * m) ≤ (8 * m + 1) * (3 ^ 3 * 5 ^ 5) ^ m * K := h
    rw [hz, mul_zero] at hh
    exact (Nat.not_le_of_gt (Nat.pow_pos (by decide : 0 < 8))) hh
  have hR : (8 : ℝ) ^ (8 * m) ≤ (8 * (m : ℝ) + 1) * ((3 : ℝ) ^ 3 * (5 : ℝ) ^ 5) ^ m * (K : ℝ) := by
    exact_mod_cast h
  have hP : 0 < 8 * (m : ℝ) + 1 := by linarith only [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have h3 : 0 < (3 : ℝ) ^ 3 := pow_pos (by norm_num only) _
  have h5 : 0 < (5 : ℝ) ^ 5 := pow_pos (by norm_num only) _
  have hpow := pow_pos (mul_pos h3 h5) m
  have hl := Real.log_le_log (pow_pos (by norm_num only : (0 : ℝ) < 8) (8 * m)) hR
  rw [Real.log_mul (mul_pos hP hpow).ne' (Nat.cast_pos.mpr hK).ne', Real.log_mul hP.ne' hpow.ne',
    Real.log_pow, Real.log_pow, Real.log_mul h3.ne' h5.ne', Real.log_pow, Real.log_pow] at hl
  have h8 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num only, Real.log_pow]
    norm_num only [Nat.cast_ofNat]
  rw [h8] at hl
  push_cast at hl
  rw [seedEntropy_three_eighths_eq]
  change _ ≤ Real.log (K : ℝ)
  linarith only [hl]

/-- Given an upper bound on the weighted prime count at `z ≥ 2`, place all
three-eighths products within the cutoff and count them using entropy. -/
theorem three_eighths_divisors_at {η : ℝ} {z : ℕ} (hz : 2 ≤ z)
    (hcount : (Nat.primeCounting z : ℝ) * Real.log z ≤ (1 + (4999 / 3750) * η) * z) :
    let m := Nat.primeCounting z / 8
    let N := (NumberTheory.PrimeProducts.primeSetLE z).prod id
    let X := Real.exp ((3750 / 4999 + η) * (z : ℝ))
    (8 * (m : ℝ)) * seedEntropy (3 / 8) - Real.log (8 * (m : ℝ) + 1) ≤
      Real.log ((restrictedDivisors N ⌊X ^ (4999 / 10000 : ℝ)⌋₊).card : ℝ) := by
  let m := Nat.primeCounting z / 8
  have hm : 8 * m ≤ Nat.primeCounting z := Nat.mul_div_le _ _
  have hzpos : (0 : ℝ) < z := Nat.cast_pos.mpr (Nat.zero_lt_two.trans_le hz)
  have hlog : 0 ≤ Real.log (z : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (le_trans (by decide : 1 ≤ 2) hz))
  have hmc : 8 * (m : ℝ) ≤ (Nat.primeCounting z : ℝ) := by exact_mod_cast hm
  let X := Real.exp ((3750 / 4999 + η) * (z : ℝ))
  have hX : 0 < X := Real.exp_pos _
  have hscale : (3 * (m : ℝ)) * Real.log z ≤ Real.log X * (4999 / 10000) := by
    dsimp only [X]
    rw [Real.log_exp]
    nlinarith only [mul_le_mul_of_nonneg_right hmc hlog, hcount]
  have he := Real.exp_le_exp.mpr hscale
  rw [← Real.rpow_def_of_pos hX] at he
  have hleft : Real.exp (3 * (m : ℝ) * Real.log z) = ((z : ℝ) ^ (3 * m)) := by
    have h := Real.exp_log (pow_pos hzpos (3 * m))
    simpa only [Real.log_pow, Nat.cast_mul, Nat.cast_ofNat] using h
  rw [hleft] at he
  have hcut : z ^ (3 * m) ≤ ⌊X ^ (4999 / 10000 : ℝ)⌋₊ := by
    apply Nat.le_floor
    simpa only [Nat.cast_pow] using he
  exact three_eighths_divisor_log_lower hm hcut

/-- At the GRH branch's chosen distribution exponent, any positive excess
in the exponential scale eventually fits the three-eighths products below
the divisor cutoff. The estimate concerns the finite divisors. -/
theorem eventually_three_eighths_divisors {η : ℝ} (hη : 0 < η) :
    ∀ᶠ z : ℕ in Filter.atTop,
      let m := Nat.primeCounting z / 8
      let N := (NumberTheory.PrimeProducts.primeSetLE z).prod id
      let X := Real.exp ((3750 / 4999 + η) * (z : ℝ))
      (8 * (m : ℝ)) * seedEntropy (3 / 8) - Real.log (8 * (m : ℝ) + 1) ≤
        Real.log ((restrictedDivisors N ⌊X ^ (4999 / 10000 : ℝ)⌋₊).card : ℝ) := by
  have hε : 0 < (4999 / 3750 : ℝ) * η := mul_pos (by norm_num only) hη
  filter_upwards [eventually_prime_count_log_le hε, Filter.eventually_ge_atTop (2 : ℕ)] with z
    hcount hz
  exact three_eighths_divisors_at hz hcount

/-- At a fixed primorial scale, combine the weighted prime-count window and
the logarithmic error budget to obtain the three-eighths divisor entropy bound. -/
theorem eighths_entropy_at {η δ : ℝ} {z : ℕ} (hz : 4 ≤ z)
    (hupper : (Nat.primeCounting z : ℝ) * Real.log z ≤ (1 + (4999 / 3750) * η) * z)
    (hlower :
      (1 - δ / (2 * seedEntropy (3 / 8))) * (z : ℝ) ≤ (Nat.primeCounting z : ℝ) * Real.log z)
    (herror : Real.log z ^ 2 ≤ (δ / (2 * (8 * seedEntropy (3 / 8) + 2))) * z) :
    let N := (NumberTheory.PrimeProducts.primeSetLE z).prod id
    let X := Real.exp ((3750 / 4999 + η) * (z : ℝ))
    (seedEntropy (3 / 8) - δ) * ((z : ℝ) / Real.log z) ≤
      Real.log ((restrictedDivisors N ⌊X ^ (4999 / 10000 : ℝ)⌋₊).card : ℝ) := by
  have hH := (by norm_num only : (0 : ℝ) < 1323 / 2000).trans seedEntropy_three_eighths
  exact
    (floor_entropy_at (k := 8) (by decide) hH hz hlower herror).trans
      (three_eighths_divisors_at ((by decide : 2 ≤ 4).trans hz) hupper)

/-- For the three-eighths selection, the logarithmic count achieves the
entropy coefficient up to arbitrary positive slack at the scale for
distribution exponent `4999/10000`. -/
theorem eventually_eighths_entropy_lower {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) :
    ∀ᶠ z : ℕ in Filter.atTop,
      let N := (NumberTheory.PrimeProducts.primeSetLE z).prod id
      let X := Real.exp ((3750 / 4999 + η) * (z : ℝ))
      (seedEntropy (3 / 8) - δ) * ((z : ℝ) / Real.log z) ≤
        Real.log ((restrictedDivisors N ⌊X ^ (4999 / 10000 : ℝ)⌋₊).card : ℝ) := by
  let H := seedEntropy (3 / 8)
  have hH : 0 < H := (by norm_num only : (0 : ℝ) < 1323 / 2000).trans seedEntropy_three_eighths
  have hlower : 0 < δ / (2 * H) := div_pos hδ (mul_pos (by norm_num only) hH)
  have hupper : 0 < (4999 / 3750 : ℝ) * η := mul_pos (by norm_num only) hη
  have hdenom : 0 < 2 * (8 * H + 2) := by linarith only [hH]
  filter_upwards [eventually_prime_count_log_window hlower, eventually_prime_count_log_le hupper,
    eventually_log_sq_le (div_pos hδ hdenom), Filter.eventually_ge_atTop (4 : ℕ)] with z hlo hhi
    herr hz
  exact eighths_entropy_at hz hhi hlo.1 herr

/-- At a fixed scale above one, convert the three-eighths entropy estimate
with relative slack one part in one hundred thousand to the seed-prime margin. -/
theorem eighths_count_margin_at {z : ℕ} (hz : 2 ≤ z)
    (h :
      let N := (NumberTheory.PrimeProducts.primeSetLE z).prod id
      let X := Real.exp ((3750 / 4999 + 1 / 100000) * (z : ℝ))
      (seedEntropy (3 / 8) - seedEntropy (3 / 8) / 100000) * ((z : ℝ) / Real.log z) ≤
        Real.log ((restrictedDivisors N ⌊X ^ (4999 / 10000 : ℝ)⌋₊).card : ℝ)) :
    let N := (NumberTheory.PrimeProducts.primeSetLE z).prod id
    let X := Real.exp ((3750 / 4999 + 1 / 100000) * (z : ℝ))
    let β := 1 + (1 - 4999 / 10000) * ((3 / 8) / (4999 / 10000) + 1 / 100000)
    (β / (52 / 25) + 1 / 10000) * ((z : ℝ) / Real.log z) <
      Real.log ((restrictedDivisors N ⌊X ^ (4999 / 10000 : ℝ)⌋₊).card : ℝ) := by
  let H := seedEntropy (3 / 8)
  have hz' : (1 : ℝ) < z := by exact_mod_cast (Nat.one_lt_two.trans_le hz)
  have hratio : 0 < (z : ℝ) / Real.log z := div_pos (zero_lt_one.trans hz') (Real.log_pos hz')
  have hcoef :
    (1 + (1 - 4999 / 10000) * ((3 / 8) / (4999 / 10000) + 1 / 100000)) / (52 / 25) + 1 / 10000 <
      (99999 / 100000) * H := by
    change _ < (99999 / 100000) * seedEntropy (3 / 8)
    linarith only [seedEntropy_three_eighths]
  have he : H - H / 100000 = (99999 / 100000) * H := by ring
  change (H - H / 100000) * _ ≤ _ at h
  rw [he] at h
  exact (mul_lt_mul_of_pos_right hcoef hratio).trans_le h

/-- A strict rational margin in the entropy comparison pays for the
logarithmic loss in collecting seed primes at a shared quotient. -/
private theorem eventually_eighths_count_margin :
    ∀ᶠ z : ℕ in Filter.atTop,
      let N := (NumberTheory.PrimeProducts.primeSetLE z).prod id
      let X := Real.exp ((3750 / 4999 + 1 / 100000) * (z : ℝ))
      let β := 1 + (1 - 4999 / 10000) * ((3 / 8) / (4999 / 10000) + 1 / 100000)
      (β / (52 / 25) + 1 / 10000) * ((z : ℝ) / Real.log z) <
        Real.log ((restrictedDivisors N ⌊X ^ (4999 / 10000 : ℝ)⌋₊).card : ℝ) := by
  let H := seedEntropy (3 / 8)
  have hH : 0 < H := (by norm_num only : (0 : ℝ) < 1323 / 2000).trans seedEntropy_three_eighths
  have hδ : 0 < H / 100000 := div_pos hH (by norm_num only)
  filter_upwards [eventually_eighths_entropy_lower (η := 1 / 100000) (by norm_num only) hδ,
    Filter.eventually_ge_atTop (2 : ℕ)] with z h hz
  exact eighths_count_margin_at hz h

/-- The coefficient `2.08` has enough logarithmic divisor mass on the
three-eighths scale. This counts divisors ahead of the analytic prime supply. -/
theorem eventually_eighths_count_208 :
    ∀ᶠ z : ℕ in Filter.atTop,
      let N := (NumberTheory.PrimeProducts.primeSetLE z).prod id
      let X := Real.exp ((3750 / 4999 + 1 / 100000) * (z : ℝ))
      let β := 1 + (1 - 4999 / 10000) * ((3 / 8) / (4999 / 10000) + 1 / 100000)
      (β / (52 / 25)) * ((z : ℝ) / Real.log z) <
        Real.log ((restrictedDivisors N ⌊X ^ (4999 / 10000 : ℝ)⌋₊).card : ℝ) := by
  filter_upwards [eventually_eighths_count_margin, Filter.eventually_ge_atTop (2 : ℕ)] with z h hz
  have hz' : (1 : ℝ) < z := Nat.one_lt_cast.mpr hz
  exact
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by norm_num only))
          (div_nonneg (Nat.cast_nonneg z) (Real.log_pos hz').le)).trans_lt
      h

/-- At exponential seed scale, any positive surplus in the divisor exponent
absorbs the logarithmic weight in the prime-count averaging inequality. -/
theorem eventually_seed_log_loss (c : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ z : ℕ in Filter.atTop,
      4 * Real.log (Real.exp (c * (z : ℝ))) ≤ Real.exp (δ * ((z : ℝ) / Real.log z)) := by
  filter_upwards [eventually_log_sq_le (half_pos hδ),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (4 * c),
    Filter.eventually_gt_atTop (1 : ℕ)] with z hsq hc hz
  have hz' : (1 : ℝ) < z := Nat.one_lt_cast.mpr hz
  have hlog := Real.log_pos hz'
  have hpow : 2 * Real.log z ≤ δ * ((z : ℝ) / Real.log z) := by
    rw [← mul_div_assoc]
    apply (le_div_iff₀ hlog).mpr
    nlinarith only [hsq]
  rw [Real.log_exp, ← mul_assoc]
  calc
    _ ≤ (z : ℝ) * z := mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg z)
    _ = Real.exp (2 * Real.log z) := by
      rw [two_mul, Real.exp_add, Real.exp_log (zero_lt_one.trans hz')]
    _ ≤ _ := Real.exp_le_exp.mpr hpow

/-- Every positive rate below the selection entropy survives the logarithmic loss
in the shared-quotient prime estimate, uniformly over the requested prime count. -/
theorem eventually_seed_weighted_count {r b θ η : ℝ} (hr : 0 < r) (hr₁ : r < 1) (hb : 0 < b)
    (hbe : b < seedEntropy r) (hθ : 0 < θ) (hη : 0 < η) :
    ∀ᶠ z : ℕ in Filter.atTop,
      let X := Real.exp ((r / θ + η) * (z : ℝ))
      ∀ T : ℕ,
        (T : ℝ) ≤ Real.exp (b * ((z : ℝ) / Real.log z)) →
          4 * (T : ℝ) * Real.log X <
            ((restrictedDivisors ((NumberTheory.PrimeProducts.primeSetLE z).prod id)
                  ⌊X ^ θ⌋₊).card :
              ℝ) := by
  obtain ⟨δ, hδ, hm⟩ := exists_seed_divisor_margin hr hr₁ hbe hθ hη
  filter_upwards [hm, eventually_seed_log_loss (r / θ + η) hδ,
    Filter.eventually_gt_atTop (1 : ℕ)] with z hm hl hz
  dsimp only at hm ⊢
  intro T hT
  have hz' : (1 : ℝ) < z := Nat.one_lt_cast.mpr hz
  have hp := div_pos (zero_lt_one.trans hz') (Real.log_pos hz')
  have hpos := (mul_pos (add_pos hb hδ) hp).trans hm
  have hc := (Real.log_pos_iff (Nat.cast_nonneg _)).mp hpos
  have he := Real.exp_lt_exp.mpr hm
  rw [add_mul, Real.exp_add, Real.exp_log (zero_lt_one.trans hc)] at he
  have hl₀ : 0 ≤ 4 * Real.log (Real.exp ((r / θ + η) * (z : ℝ))) := by
    rw [Real.log_exp]
    exact
      mul_nonneg (by norm_num only) (mul_nonneg (add_pos (div_pos hr hθ) hη).le (Nat.cast_nonneg z))
  rw [mul_comm (4 : ℝ) (T : ℝ), mul_assoc]
  exact (mul_le_mul hT hl hl₀ (Real.exp_pos _).le).trans_lt he

/-- A uniform progression theta lower bound at exponent θ supplies a shared quotient
for every target below the divisor entropy rate once its analytic cutoff is reached. -/
theorem eventually_shared_seed_primes {r b θ η Y : ℝ} (hr : 0 < r) (hr₁ : r < 1) (hb : 0 < b)
    (hbe : b < seedEntropy r) (hθ : 0 < θ) (hθ₁ : θ < 1) (hη : 0 < η)
    (hprog :
      ∀ y : ℝ,
        Y ≤ y →
          ∀ d a : ℕ,
            0 < d →
              (d : ℝ) ≤ y ^ θ →
              a.Coprime d → y / (2 * (d.totient : ℝ)) ≤ thetaInProgressionReal y d a) :
    ∀ᶠ z : ℕ in Filter.atTop,
      let X := Real.exp ((r / θ + η) * (z : ℝ))
      let N := (NumberTheory.PrimeProducts.primeSetLE z).prod id
      ∀ T : ℕ,
        (T : ℝ) ≤ Real.exp (b * ((z : ℝ) / Real.log z)) →
          ∃ k : ℕ,
            0 < k ∧
              k ≤ ⌈X ^ (1 - θ)⌉₊ ∧
              ∃ P : Finset ℕ,
                T < P.card ∧ ∀ p ∈ P, Nat.Prime p ∧ p ≤ ⌊X⌋₊ ∧ ∃ d, d ∣ N ∧ p = d * k + 1 := by
  have hc := mul_pos (add_pos (div_pos hr hθ) hη) (sub_pos.mpr hθ₁)
  have ht := Real.tendsto_exp_atTop.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hc)
  filter_upwards [eventually_seed_weighted_count hr hr₁ hb hbe hθ hη,
    Filter.eventually_gt_atTop (0 : ℕ), ht.eventually_ge_atTop Y] with z hm hz hY
  let X := Real.exp ((r / θ + η) * (z : ℝ))
  let N := (NumberTheory.PrimeProducts.primeSetLE z).prod id
  let D := restrictedDivisors N ⌊X ^ θ⌋₊
  have hN := (NumberTheory.PrimeProducts.primeProductLE_pos z).ne'
  have hd (d : ℕ) (h : d ∈ D) := (mem_restrictedDivisors hN).mp h
  have hX : 1 < X :=
    Real.one_lt_exp_iff.mpr (mul_pos (add_pos (div_pos hr hθ) hη) (Nat.cast_pos.mpr hz))
  have hcut : Y ≤ X ^ (1 - θ) := by
    rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, mul_right_comm]
    exact hY
  dsimp only
  intro T hT
  obtain ⟨k, hk, hkX, P, hP, hp⟩ :=
    seed_primes_of_card hθ₁ hX hcut hprog D T
      (fun d h =>
        ⟨Nat.pos_of_dvd_of_pos (hd d h).1 (Nat.pos_of_ne_zero hN),
          (Nat.cast_le.mpr (hd d h).2).trans
            (Nat.floor_le (Real.rpow_nonneg (Real.exp_pos _).le θ))⟩)
      (hm T hT)
  refine ⟨k, hk, hkX, P, hP, fun p h => ?_⟩
  obtain ⟨hprime, hle, d, hD, heq⟩ := hp p h
  exact ⟨hprime, hle, d, (hd d hD).1, heq⟩

/-- A cubic Taylor lower bound on the primorial scale absorbs the logarithmic
averaging loss once the logarithm of the scale is at least 240000. -/
private theorem eighths_log_loss_at {z : ℕ} (hz : 4 ≤ z) (hscale : 240000 ≤ Real.log z) :
    4 * Real.log (Real.exp ((3750 / 4999 + 1 / 100000) * (z : ℝ))) ≤
      Real.exp ((1 / 20000) * ((z : ℝ) / Real.log z)) := by
  have hz₄ : (4 : ℝ) ≤ z := by exact_mod_cast hz
  have hz₁ : (1 : ℝ) < z := (by norm_num only : (1 : ℝ) < 4).trans_le hz₄
  have hL := Real.log_pos hz₁
  have hTaylor := Real.pow_div_factorial_le_exp (Real.log z) hL.le 3
  norm_num only [Nat.factorial, Nat.cast_ofNat] at hTaylor
  rw [Real.exp_log (zero_lt_one.trans hz₁)] at hTaylor
  have hlog : Real.log z ^ 2 ≤ (1 / 40000 : ℝ) * z := by
    have h := mul_le_mul_of_nonneg_right hscale (sq_nonneg (Real.log z))
    nlinarith only [h, hTaylor]
  have hpow : 2 * Real.log z ≤ (1 / 20000) * ((z : ℝ) / Real.log z) := by
    rw [← mul_div_assoc]
    apply (le_div_iff₀ hL).mpr
    nlinarith only [hlog]
  calc
    _ ≤ (z : ℝ) ^ 2 := by
      rw [Real.log_exp]
      have hz₀ : (0 : ℝ) ≤ z := Nat.cast_nonneg z
      nlinarith only [mul_nonneg hz₀ (sub_nonneg.mpr hz₄), hz₀]
    _ = Real.exp (2 * Real.log z) := by
      rw [two_mul, Real.exp_add, Real.exp_log (zero_lt_one.trans hz₁), pow_two]
    _ ≤ _ := Real.exp_le_exp.mpr hpow

/-- Removing exceptional prime factors preserves every positive subentropy rate.
The exceptional set may vary with the scale; only its logarithmic cost is bounded. -/
theorem exists_exceptional_divisor_margin {r b θ η : ℝ} (hr : 0 < r) (hr₁ : r < 1) (hb : 0 < b)
    (he : b < seedEntropy r) (ht : 0 < θ) (hη : 0 < η) :
    ∃ δ : ℝ,
      0 < δ ∧
        ∀ᶠ z : ℕ in Filter.atTop,
          let w := (z : ℝ) / Real.log z
          let N := (NumberTheory.PrimeProducts.primeSetLE z).prod id
          let X := Real.exp ((r / θ + η) * (z : ℝ))
          ∀ E : Finset ℕ,
            Real.log (2 ^ E.card : ℝ) ≤ δ * w →
              Real.exp (b * w) <
                ((restrictedDivisors (exceptionalFreePartForModulus N E 1) ⌊X ^ θ⌋₊).card : ℝ) := by
  obtain ⟨δ, hδ, hm⟩ := exists_seed_divisor_margin hr hr₁ he ht hη
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hm, Filter.eventually_gt_atTop (1 : ℕ)] with z hm hz
  dsimp only at hm ⊢
  intro E hc
  let N := (NumberTheory.PrimeProducts.primeSetLE z).prod id
  let Y := ⌊Real.exp ((r / θ + η) * (z : ℝ)) ^ θ⌋₊
  let w := (z : ℝ) / Real.log z
  have hlog :=
    (mul_pos (add_pos hb hδ)
          (div_pos (Nat.cast_pos.mpr (Nat.zero_lt_one.trans hz))
            (Real.log_pos (Nat.one_lt_cast.mpr hz)))).trans
      hm
  have hp := zero_lt_one.trans ((Real.log_pos_iff (Nat.cast_nonneg _)).mp hlog)
  have hmass := Real.exp_lt_exp.mpr hm
  rw [Real.exp_log hp] at hmass
  have hl :
    ((restrictedDivisors N Y).card : ℝ) ≤
      (2 : ℝ) ^ E.card * (restrictedDivisors (exceptionalFreePartForModulus N E 1) Y).card := by
    exact_mod_cast
      restrictedDivisors_exceptional_loss N E 1 Y
        (NumberTheory.PrimeProducts.primeProductLE_pos z).ne'
        (NumberTheory.PrimeProducts.primeProductLE_data z).1
  have htwo : (0 : ℝ) < 2 ^ E.card := pow_pos (by norm_num only) _
  apply lt_of_mul_lt_mul_left _ htwo.le
  rw [← Real.exp_log htwo, ← Real.exp_add, Real.exp_log htwo]
  apply (Real.exp_le_exp.mpr ?_).trans_lt (hmass.trans_le hl)
  change Real.log (2 ^ E.card : ℝ) + b * w ≤ (b + δ) * w
  linarith only [hc]

/-- A bounded number of exceptional conductors and a lower divisor cutoff can
be paid for simultaneously while retaining every positive subentropy target rate. -/
theorem eventually_exceptional_seed_budget {r b θ η : ℝ} (hr : 0 < r) (hr₁ : r < 1) (hb : 0 < b)
    (he : b < seedEntropy r) (ht : 0 < θ) (hη : 0 < η) (D : ℕ) :
    ∀ᶠ z : ℕ in Filter.atTop,
      let w := (z : ℝ) / Real.log z
      let X := Real.exp ((r / θ + η) * (z : ℝ))
      let N := (NumberTheory.PrimeProducts.primeSetLE z).prod id
      ∀ E : Finset ℕ,
        E.card ≤ D →
          ∀ T q : ℕ,
            (T : ℝ) ≤ Real.exp (b * w) →
              (q : ℝ) + 1 ≤ Real.exp (b * w) →
              4 * (T : ℝ) * Real.log X + (q + 1 : ℝ) <
                ((restrictedDivisors (exceptionalFreePartForModulus N E 1) ⌊X ^ θ⌋₊).card : ℝ) := by
  obtain ⟨a, hba, ha⟩ := exists_between he
  obtain ⟨δ, hδ, hm⟩ := exists_exceptional_divisor_margin hr hr₁ (hb.trans hba) ha ht hη
  let ρ := r / θ + η
  filter_upwards [hm, eventually_exception_cost_le D hδ,
    eventually_seed_log_loss (ρ + 1) (sub_pos.mpr hba), Filter.eventually_ge_atTop (1 : ℕ)] with z
    hm hc hl hz
  dsimp only at hm ⊢
  intro E hE T q hT hq
  let w := (z : ℝ) / Real.log z
  have hz' := Nat.one_le_cast (α := ℝ) |>.mpr hz
  have hcost : 4 * (ρ * z) + 1 ≤ Real.exp ((a - b) * w) := by
    rw [Real.log_exp] at hl
    linarith only [hl, hz']
  rw [Real.log_exp]
  have hT' :=
    mul_le_mul_of_nonneg_right hT
      (show 0 ≤ 4 * (ρ * z) from
        mul_nonneg (by norm_num only)
          (mul_nonneg (add_pos (div_pos hr ht) hη).le (Nat.cast_nonneg z)))
  have hsum : 4 * (T : ℝ) * (ρ * z) + (q + 1 : ℝ) ≤ Real.exp (b * w) * (4 * (ρ * z) + 1) := by
    change (T : ℝ) * _ ≤ Real.exp (b * w) * _ at hT'
    change (q : ℝ) + 1 ≤ Real.exp (b * w) at hq
    linarith only [hT', hq]
  refine (hsum.trans (mul_le_mul_of_nonneg_left hcost (Real.exp_pos _).le)).trans_lt ?_
  rw [← Real.exp_add, show b * w + (a - b) * w = a * w by ring]
  exact hm E (hc E hE)

/-- Pointwise theta on the retained primorial divisors gives a common quotient at
every positive subentropy rate, even after bounded exceptions and a lower divisor cutoff. -/
theorem eventually_exceptional_seed_primes {r b θ η : ℝ} (hr : 0 < r) (hr₁ : r < 1) (hb : 0 < b)
    (hent : b < seedEntropy r) (ht : 0 < θ) (ht₁ : θ < 1) (hη : 0 < η) (D : ℕ) :
    ∀ᶠ z : ℕ in Filter.atTop,
      let w := (z : ℝ) / Real.log z
      let X := Real.exp ((r / θ + η) * (z : ℝ))
      let N := (NumberTheory.PrimeProducts.primeSetLE z).prod id
      ∀ E : Finset ℕ,
        E.card ≤ D →
          (∀ e ∈ E, 1 < e) →
          ∀ T q : ℕ,
            (T : ℝ) ≤ Real.exp (b * w) →
              (q : ℝ) + 1 ≤ Real.exp (b * w) →
              (∀ d : ℕ,
                q < d →
                  d ∣ N →
                  (d : ℝ) ≤ X ^ θ →
                  (∀ e ∈ E, ¬e ∣ d) →
                  X ^ (1 - θ) / 2 ≤ thetaInProgressionReal ((d : ℝ) * X ^ (1 - θ)) d 1) →
              ∃ k : ℕ,
                0 < k ∧
                  k ≤ ⌈X ^ (1 - θ)⌉₊ ∧
                  ∃ P : Finset ℕ,
                    T < P.card ∧
                      ∀ p ∈ P, Nat.Prime p ∧ p ≤ ⌊X⌋₊ ∧ ∃ d, q < d ∧ d ∣ N ∧ p = d * k + 1 := by
  filter_upwards [eventually_exceptional_seed_budget hr hr₁ hb hent ht hη D,
    Filter.eventually_gt_atTop (0 : ℕ)] with z hm hz
  dsimp only at hm ⊢
  intro E hE he T q hT hq hθ
  let N := (NumberTheory.PrimeProducts.primeSetLE z).prod id
  let X := Real.exp ((r / θ + η) * (z : ℝ))
  let F := exceptionalFreePartForModulus N E 1
  let S := restrictedDivisors F ⌊X ^ θ⌋₊
  have hX : 1 < X :=
    Real.one_lt_exp_iff.mpr (mul_pos (add_pos (div_pos hr ht) hη) (Nat.cast_pos.mpr hz))
  have hmargin : 4 * (T : ℝ) * Real.log X + (q + 1 : ℝ) < S.card := hm E hE T q hT hq
  have hN := (NumberTheory.PrimeProducts.primeProductLE_pos z).ne'
  have hsqN := (NumberTheory.PrimeProducts.primeProductLE_data z).1
  have hF := exceptionalFreePartForModulus_properties N E 1 hN hsqN
  have hS (d : ℕ) (hd : d ∈ S) := (mem_restrictedDivisors hF.1.ne_zero).mp hd
  have hbounds (d : ℕ) (hd : d ∈ S) : 0 < d ∧ (d : ℝ) ≤ X ^ θ :=
    ⟨Nat.pos_of_dvd_of_pos (hS d hd).1 (Nat.pos_of_ne_zero hF.1.ne_zero),
      (show (d : ℝ) ≤ (⌊X ^ θ⌋₊ : ℕ) by exact_mod_cast (hS d hd).2).trans
        (Nat.floor_le (Real.rpow_nonneg (Real.exp_pos _).le _))⟩
  have havoid (d : ℕ) (hd : d ∈ S) : ∀ e ∈ E, ¬e ∣ d := by
    simpa only [mul_one] using
      exceptionalFreePartForModulus_divisors_avoid N E 1 hN hsqN he
        (fun e hm h ↦ (not_le_of_gt (he e hm)) (Nat.le_of_dvd Nat.one_pos h))
        (Nat.coprime_one_right N) d (hS d hd).1
  obtain ⟨k, hk, hkX, P, hP, hp⟩ :=
    seed_primes_of_divisor_theta ht₁ hX (largeRestrictedDivisors F _ q) T
      (fun d hd ↦ hbounds d (Finset.mem_filter.mp hd).1)
      (fun d hd ↦
        hθ d (Finset.mem_filter.mp hd).2 ((hS d (Finset.mem_filter.mp hd).1).1.trans hF.2.2.1)
          (hbounds d (Finset.mem_filter.mp hd).1).2 (havoid d (Finset.mem_filter.mp hd).1))
      (by
        have h := restrictedDivisors_card_sub_threshold_le_large F ⌊X ^ θ⌋₊ q
        have hn := Nat.sub_le_iff_le_add.mp h
        change S.card ≤ _ at hn
        have hr := (Nat.cast_le (α := ℝ)).mpr hn
        simp only [Nat.cast_add, Nat.cast_one] at hr
        linarith only [hr, hmargin])
  refine ⟨k, hk, hkX, P, hP, fun p hm ↦ ?_⟩
  obtain ⟨hpp, hpx, d, hd, heq⟩ := hp p hm
  exact
    ⟨hpp, hpx, d, (Finset.mem_filter.mp hd).2, (hS d (Finset.mem_filter.mp hd).1).1.trans hF.2.2.1,
      heq⟩

/-- At a fixed primorial scale, combine divisor mass with the theta estimate
above its cutoff to find a single quotient supporting more than the target
number of seed primes. The entropy margin pays for removal of log weights. -/
theorem eighths_seed_primes_at {z : ℕ} (hz : 4 ≤ z) (hscale : 240000 ≤ Real.log z) {Y : ℝ}
    (hY : Y ≤ Real.exp ((3750 / 4999 + 1 / 100000) * (z : ℝ)) ^ (1 - 4999 / 10000 : ℝ))
    (hθ :
      ∀ y : ℝ,
        Y ≤ y →
          ∀ d a : ℕ,
            0 < d →
              (d : ℝ) ≤ y ^ (4999 / 10000 : ℝ) →
              a.Coprime d → y / (2 * (d.totient : ℝ)) ≤ thetaInProgressionReal y d a)
    (hcount :
        let N := (NumberTheory.PrimeProducts.primeSetLE z).prod id
        let X := Real.exp ((3750 / 4999 + 1 / 100000) * (z : ℝ))
        let β := 1 + (1 - 4999 / 10000) * ((3 / 8) / (4999 / 10000) + 1 / 100000)
        (β / (52 / 25) + 1 / 10000) * ((z : ℝ) / Real.log z) <
        Real.log ((restrictedDivisors N ⌊X ^ (4999 / 10000 : ℝ)⌋₊).card : ℝ)) :
      let N := (NumberTheory.PrimeProducts.primeSetLE z).prod id
      let X := Real.exp ((3750 / 4999 + 1 / 100000) * (z : ℝ))
      let β := 1 + (1 - 4999 / 10000) * ((3 / 8) / (4999 / 10000) + 1 / 100000)
      ∀ T : ℕ,
      (T : ℝ) ≤ Real.exp ((β / (52 / 25) + 1 / 20000) * (z / Real.log z)) →
        ∃ k : ℕ,
          0 < k ∧
            k ≤ ⌈X ^ (1 - 4999 / 10000 : ℝ)⌉₊ ∧
            ∃ P : Finset ℕ,
              T < P.card ∧ ∀ p ∈ P, Nat.Prime p ∧ p ≤ ⌊X⌋₊ ∧ ∃ d, d ∣ N ∧ p = d * k + 1 := by
  have hloss := eighths_log_loss_at hz hscale
  dsimp only at hcount ⊢
  intro T hT
  let X := Real.exp ((3750 / 4999 + 1 / 100000) * (z : ℝ))
  let N := (NumberTheory.PrimeProducts.primeSetLE z).prod id
  let D := restrictedDivisors N ⌊X ^ (4999 / 10000 : ℝ)⌋₊
  have hN := (NumberTheory.PrimeProducts.primeProductLE_pos z).ne'
  have hD (d : ℕ) (hd : d ∈ D) := (mem_restrictedDivisors hN).mp hd
  have hz₄ : (4 : ℝ) ≤ z := by exact_mod_cast hz
  have hz' : (1 : ℝ) < z := (by norm_num only : (1 : ℝ) < 4).trans_le hz₄
  have hX : 1 < X := Real.one_lt_exp_iff.mpr (mul_pos (by norm_num only) (zero_lt_one.trans hz'))
  have hseed := seed_primes_of_card (by norm_num only) hX hY hθ
  have hmass : (0 : ℝ) < D.card := by
    apply lt_of_le_of_ne (Nat.cast_nonneg _)
    intro he
    rw [← he, Real.log_zero] at hcount
    exact
      (not_lt_of_ge
          (mul_nonneg (by norm_num only) (div_nonneg (Nat.cast_nonneg z) (Real.log_pos hz').le)))
        hcount
  have hexp := Real.exp_lt_exp.mpr hcount
  rw [show (1 / 10000 : ℝ) = 1 / 20000 + 1 / 20000 by norm_num only, ← add_assoc] at hexp
  rw [add_mul, Real.exp_add, Real.exp_log hmass] at hexp
  have hlogX : 0 ≤ 4 * Real.log X := by
    dsimp only [X]
    rw [Real.log_exp]
    exact mul_nonneg (by norm_num only) (mul_nonneg (by norm_num only) (Nat.cast_nonneg z))
  have hmargin : 4 * (T : ℝ) * Real.log X < D.card := by
    rw [mul_comm (4 : ℝ) (T : ℝ), mul_assoc]
    exact (mul_le_mul hT hloss hlogX (Real.exp_pos _).le).trans_lt hexp
  obtain ⟨k, hk, hkX, P, hP, hp⟩ :=
    hseed D T
      (fun d hd =>
        ⟨Nat.pos_of_dvd_of_pos (hD d hd).1 (Nat.pos_of_ne_zero hN),
          (show (d : ℝ) ≤ _ by exact_mod_cast (hD d hd).2).trans
            (Nat.floor_le (Real.rpow_nonneg (Real.exp_pos _).le _))⟩)
      hmargin
  refine ⟨k, hk, hkX, P, hP, fun p h => ?_⟩
  obtain ⟨hprime, hle, d, hd, heq⟩ := hp p h
  exact ⟨hprime, hle, d, (hD d hd).1, heq⟩

/-- At the three-eighths primorial scale, a uniform theta estimate at
exponent `4999/10000` yields a single quotient supporting more than `T`
seed primes for every `T` up to the exponential target for coefficient
`2.08` with an additional `1/20000` in the exponent coefficient. Half the
reserved entropy margin absorbs the logarithmic averaging loss. -/
theorem eventually_eighths_seed_primes
    (hθ :
      ∀ᶠ y : ℝ in Filter.atTop,
        ∀ d a : ℕ,
          0 < d →
            (d : ℝ) ≤ y ^ (4999 / 10000 : ℝ) →
            a.Coprime d → y / (2 * (d.totient : ℝ)) ≤ thetaInProgressionReal y d a) :
    ∀ᶠ z : ℕ in Filter.atTop,
      let N := (NumberTheory.PrimeProducts.primeSetLE z).prod id
      let X := Real.exp ((3750 / 4999 + 1 / 100000) * (z : ℝ))
      let β := 1 + (1 - 4999 / 10000) * ((3 / 8) / (4999 / 10000) + 1 / 100000)
      ∀ T : ℕ,
        (T : ℝ) ≤ Real.exp ((β / (52 / 25) + 1 / 20000) * (z / Real.log z)) →
          ∃ k : ℕ,
            0 < k ∧
              k ≤ ⌈X ^ (1 - 4999 / 10000 : ℝ)⌉₊ ∧
              ∃ P : Finset ℕ,
                T < P.card ∧ ∀ p ∈ P, Nat.Prime p ∧ p ≤ ⌊X⌋₊ ∧ ∃ d, d ∣ N ∧ p = d * k + 1 := by
  obtain ⟨Y, hY⟩ := Filter.eventually_atTop.mp hθ
  have ht :
    Filter.Tendsto (fun z : ℕ => Real.exp ((3750 / 4999 + 1 / 100000) * (z : ℝ))) Filter.atTop
      Filter.atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num only))
  filter_upwards [eventually_eighths_count_margin,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (Filter.eventually_ge_atTop (240000 : ℝ)),
    ht.eventually
      ((tendsto_rpow_atTop (show (0 : ℝ) < 1 - 4999 / 10000 by norm_num only)).eventually_ge_atTop
        Y),
    Filter.eventually_ge_atTop (4 : ℕ)] with z hcount hscale hcut hz
  exact eighths_seed_primes_at hz hscale hcut hY hcount

/-- Given more than `t > 0` seed primes at a single quotient and at most
`t/2` primes at or below the cutoff `C*t`, retain at least half of a `t)-element
sample. Their product has reciprocal sum at most `1/C` and the required
Carmichael-function divisibility for the second stage. -/
theorem seed_modulus_at {C t N : ℕ} {X α : ℝ} (hC : 0 < C) (ht : 0 < t)
    (hcount : 2 * Nat.primeCounting (C * t) ≤ t)
    (hseed :
      ∃ k : ℕ,
        0 < k ∧
          k ≤ ⌈X ^ (1 - α)⌉₊ ∧
          ∃ P : Finset ℕ,
            t < P.card ∧ ∀ p ∈ P, Nat.Prime p ∧ p ≤ ⌊X⌋₊ ∧ ∃ d, d ∣ N ∧ p = d * k + 1) :
    ∃ k L : ℕ,
      0 < k ∧
        k ≤ ⌈X ^ (1 - α)⌉₊ ∧
        Squarefree L ∧
        t ≤ 2 * L.primeFactors.card ∧
        L.primeFactors.card ≤ t ∧
        (∑ p ∈ L.primeFactors, (p : ℝ)⁻¹) ≤ (C : ℝ)⁻¹ ∧
        ArithmeticFunction.carmichael L ∣ k * N ∧ ∀ p ∈ L.primeFactors, C * t < p ∧ p ≤ ⌊X⌋₊ := by
  obtain ⟨k, hk, hkX, P, hcard, hp⟩ := hseed
  obtain ⟨S, hSP, hS⟩ := Finset.exists_subset_card_eq (Nat.le_of_lt hcard)
  have hSpos : 0 < S.card := by
    rw [hS]; exact ht
  have hcount : 2 * Nat.primeCounting (C * S.card) ≤ S.card := by
    rw [hS]
    exact hcount
  let Q := S.filter (fun p => C * S.card < p)
  let L := Q.prod id
  obtain ⟨hsq, hfac, hrec, hlam, hhalf⟩ :=
    seed_prime_tail_auxiliary_modulus_data_of_cutoff S k _ C hC (fun p h => (hp p (hSP h)).1)
      (fun p h => (hp p (hSP h)).2.2) hSpos hcount
  change L.primeFactors = Q at hfac
  refine ⟨k, L, hk, hkX, hsq, ?_, ?_, hrec, hlam, ?_⟩
  · rw [hfac, ← hS]
    exact hhalf
  · rw [hfac, ← hS]
    exact Finset.card_filter_le _ _
  · intro p h
    rw [hfac] at h
    obtain ⟨hpS, hcut⟩ := Finset.mem_filter.mp h
    exact ⟨hS ▸ hcut, (hp p (hSP hpS)).2.1⟩

/-- Apply the seed trimming estimate at the three-eighths primorial scale. -/
theorem eighths_seed_modulus_at {C t z : ℕ} (hC : 0 < C) (ht : 0 < t)
    (hcount : 2 * Nat.primeCounting (C * t) ≤ t)
    (hseed :
      let N := (NumberTheory.PrimeProducts.primeSetLE z).prod id
      let X := Real.exp ((3750 / 4999 + 1 / 100000) * (z : ℝ))
        ∃ k : ℕ,
        0 < k ∧
          k ≤ ⌈X ^ (1 - 4999 / 10000 : ℝ)⌉₊ ∧
          ∃ P : Finset ℕ,
            t < P.card ∧ ∀ p ∈ P, Nat.Prime p ∧ p ≤ ⌊X⌋₊ ∧ ∃ d, d ∣ N ∧ p = d * k + 1) :
      let N := (NumberTheory.PrimeProducts.primeSetLE z).prod id
      let X := Real.exp ((3750 / 4999 + 1 / 100000) * (z : ℝ))
      ∃ k L : ℕ,
      0 < k ∧
        k ≤ ⌈X ^ (1 - 4999 / 10000 : ℝ)⌉₊ ∧
        Squarefree L ∧
        t ≤ 2 * L.primeFactors.card ∧
        L.primeFactors.card ≤ t ∧
        (∑ p ∈ L.primeFactors, (p : ℝ)⁻¹) ≤ (C : ℝ)⁻¹ ∧
        ArithmeticFunction.carmichael L ∣ k * N ∧ ∀ p ∈ L.primeFactors, C * t < p ∧ p ≤ ⌊X⌋₊ := by
  exact seed_modulus_at hC ht hcount hseed

/-- Turn the first-stage primes into a squarefree auxiliary modulus. For a
fixed positive cutoff multiplier `C`, sufficiently large seed sizes `t`
leave at least half their primes above `C * t`. Their product has small
reciprocal sum and Carmichael function dividing `k * N`. -/
theorem eventually_eighths_seed_modulus {C : ℕ} (hC : 0 < C)
    (hθ :
      ∀ᶠ y : ℝ in Filter.atTop,
        ∀ d a : ℕ,
          0 < d →
            (d : ℝ) ≤ y ^ (4999 / 10000 : ℝ) →
            a.Coprime d → y / (2 * (d.totient : ℝ)) ≤ thetaInProgressionReal y d a) :
    ∃ t₀ : ℕ,
      ∀ᶠ z : ℕ in Filter.atTop,
        let N := (NumberTheory.PrimeProducts.primeSetLE z).prod id
        let X := Real.exp ((3750 / 4999 + 1 / 100000) * (z : ℝ))
        let β := 1 + (1 - 4999 / 10000) * ((3 / 8) / (4999 / 10000) + 1 / 100000)
        ∀ t : ℕ,
          t₀ ≤ t →
            (t : ℝ) ≤ Real.exp ((β / (52 / 25) + 1 / 20000) * (z / Real.log z)) →
            ∃ k L : ℕ,
              0 < k ∧
                k ≤ ⌈X ^ (1 - 4999 / 10000 : ℝ)⌉₊ ∧
                Squarefree L ∧
                t ≤ 2 * L.primeFactors.card ∧
                L.primeFactors.card ≤ t ∧
                (∑ p ∈ L.primeFactors, (p : ℝ)⁻¹) ≤ (C : ℝ)⁻¹ ∧
                ArithmeticFunction.carmichael L ∣ k * N ∧
                ∀ p ∈ L.primeFactors, C * t < p ∧ p ≤ ⌊X⌋₊ := by
  obtain ⟨t₀, ht₀⟩ := Filter.eventually_atTop.mp (eventually_primeCounting_mul_le_half C hC)
  refine ⟨max 1 t₀, ?_⟩
  filter_upwards [eventually_eighths_seed_primes hθ] with z hseed
  dsimp only at hseed ⊢
  intro t ht htarget
  exact
    eighths_seed_modulus_at hC ((le_max_left 1 t₀).trans ht) (ht₀ t ((le_max_right 1 t₀).trans ht))
      (hseed t htarget)

/-- The cutoff exp((log z)^2) leaves enough one-third divisors: its floor plus
one eventually fits every positive exponential budget at scale z/log z. -/
theorem eventually_smooth_cutoff_le {a : ℝ} (ha : 0 < a) :
    ∀ᶠ z : ℕ in Filter.atTop,
      (⌊Real.exp (Real.log (z : ℝ) ^ 2)⌋₊ : ℝ) + 1 ≤ Real.exp (a * ((z : ℝ) / Real.log z)) := by
  have ht := (isLittleO_log_rpow_rpow_atTop (s := 1) 3 (by norm_num only)).tendsto_div_nhds_zero
  have hl := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (1 : ℝ)
  filter_upwards [(ht.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_lt_nhds (half_pos ha)),
    hl, Filter.eventually_ge_atTop (2 : ℕ)] with z hz hlog hz₂
  change 1 ≤ Real.log (z : ℝ) at hlog
  have hpos := zero_lt_one.trans_le hlog
  have hzpos : 1 < (z : ℝ) := by exact_mod_cast (show 1 < z from hz₂)
  have h₃ : Real.log (z : ℝ) ^ 3 / z < a / 2 := by
    simpa only [Function.comp_apply, Real.rpow_one, ← Real.rpow_natCast, Nat.cast_ofNat] using hz
  have he : Real.log (z : ℝ) ^ 2 + 1 ≤ a * ((z : ℝ) / Real.log z) := by
    rw [← mul_div_assoc, le_div_iff₀ hpos]
    nlinarith only [(div_lt_iff₀ (zero_lt_one.trans hzpos)).mp h₃,
      mul_nonneg hpos.le (sub_nonneg.mpr (one_le_pow₀ hlog (n := 2)))]
  have hu := Real.exp_pos (Real.log (z : ℝ) ^ 2)
  have h₁ := Real.add_one_le_exp (Real.log (z : ℝ) ^ 2)
  calc
    _ ≤ Real.exp (Real.log (z : ℝ) ^ 2) + 1 := add_le_add (Nat.floor_le hu.le) le_rfl
    _ ≤ Real.exp (Real.log (z : ℝ) ^ 2 + 1) := by
      rw [Real.exp_add]
      nlinarith only [h₁, sq_nonneg (Real.log (z : ℝ)),
        mul_le_mul_of_nonneg_left (Real.add_one_le_exp 1) hu.le]
    _ ≤ _ := Real.exp_le_exp.mpr he

/-- Above the logarithmic-square cutoff, every prime dividing a primorial divisor
has squared logarithm strictly below the logarithm of that divisor. -/
theorem primorial_factor_log_sq {z d p : ℕ}
    (hd : d ∣ (NumberTheory.PrimeProducts.primeSetLE z).prod id)
    (hcut : ⌊Real.exp (Real.log (z : ℝ) ^ 2)⌋₊ < d) (hp : p ∈ d.primeFactors) :
    Real.log (p : ℝ) ^ 2 < Real.log d := by
  have hpz := (NumberTheory.PrimeProducts.dvd_primeProductLE_iff.mp hd).2 p hp
  have hpos := (Nat.prime_of_mem_primeFactors hp).pos
  have he := Real.log_lt_log (Real.exp_pos _) ((Nat.floor_lt (Real.exp_pos _).le).mp hcut)
  rw [Real.log_exp] at he
  exact
    (pow_le_pow_left₀ (Real.log_nonneg (Nat.one_le_cast.mpr hpos))
          (Real.log_le_log (Nat.cast_pos.mpr hpos) (Nat.cast_le.mpr hpz)) 2).trans_lt
      he

/-- At a general distribution exponent, theta lower bounds on smooth primorial
divisors avoiding bounded exceptions suffice to construct a trimmed squarefree seed
modulus. The logarithmic-square cutoff fits every positive retained entropy rate. -/
theorem eventually_exceptional_seed_modulus {r b θ η : ℝ} {C : ℕ} (hC : 0 < C) (hr : 0 < r)
    (hr₁ : r < 1) (hb : 0 < b) (he : b < seedEntropy r) (ht : 0 < θ) (ht₁ : θ < 1) (hη : 0 < η)
    (D : ℕ) :
    ∃ t₀ : ℕ,
      ∀ᶠ z : ℕ in Filter.atTop,
        let X := Real.exp ((r / θ + η) * (z : ℝ))
        let N := (NumberTheory.PrimeProducts.primeSetLE z).prod id
        ∀ E : Finset ℕ,
          E.card ≤ D →
            (∀ e ∈ E, 1 < e) →
            (∀ d : ℕ,
              ⌊Real.exp (Real.log (z : ℝ) ^ 2)⌋₊ < d →
                d ∣ N →
                (∀ p ∈ d.primeFactors, Real.log (p : ℝ) ^ 2 < Real.log d) →
                (d : ℝ) ≤ X ^ θ →
                (∀ e ∈ E, ¬e ∣ d) →
                X ^ (1 - θ) / 2 ≤ thetaInProgressionReal ((d : ℝ) * X ^ (1 - θ)) d 1) →
            ∀ t : ℕ,
              t₀ ≤ t →
                (t : ℝ) ≤ Real.exp (b * (z / Real.log z)) →
                ∃ k L : ℕ,
                  0 < k ∧
                    k ≤ ⌈X ^ (1 - θ)⌉₊ ∧
                    Squarefree L ∧
                    t ≤ 2 * L.primeFactors.card ∧
                    L.primeFactors.card ≤ t ∧
                    (∑ p ∈ L.primeFactors, (p : ℝ)⁻¹) ≤ (C : ℝ)⁻¹ ∧
                    ArithmeticFunction.carmichael L ∣ k * N ∧
                    ∀ p ∈ L.primeFactors, C * t < p ∧ p ≤ ⌊X⌋₊ := by
  obtain ⟨t₀, ht₀⟩ := Filter.eventually_atTop.mp (eventually_primeCounting_mul_le_half C hC)
  refine ⟨max 1 t₀, ?_⟩
  filter_upwards [eventually_exceptional_seed_primes hr hr₁ hb he ht ht₁ hη D,
    eventually_smooth_cutoff_le hb] with z hp hq
  dsimp only at hp ⊢
  intro E hD hE hdist t hmin hT
  obtain ⟨k, hk, hkX, P, hP, hpr⟩ :=
    hp E hD hE t _ hT hq (fun d hd hdN => hdist d hd hdN (fun _ => primorial_factor_log_sq hdN hd))
  apply seed_modulus_at hC ((le_max_left 1 t₀).trans hmin) (ht₀ t ((le_max_right 1 t₀).trans hmin))
  refine ⟨k, hk, hkX, P, hP, fun p h => ?_⟩
  obtain ⟨hpp, hpx, d, _, hd, heq⟩ := hpr p h
  exact ⟨hpp, hpx, d, hd, heq⟩

/-- First-stage theta supply on the retained primorial divisors at scale z.
The exceptional conductors and lower divisor cutoff share the entropy budgets
used to extract many seed primes at a common quotient. -/
abbrev PrimorialDivisorTheta (z : ℕ) : Prop :=
  let N := (NumberTheory.PrimeProducts.primeSetLE z).prod id
  let X := Real.exp ((200 / 249 + 1 / 100000) * (z : ℝ))
  let β : ℝ := 1 + (1 - 83 / 200) * ((1 / 3) / (83 / 200) + 1 / 100000)
  ∃ (E : Finset ℕ) (q : ℕ),
    Real.log (2 ^ E.card : ℝ) ≤ (1 / 20000 : ℝ) * ((z : ℝ) / Real.log z) ∧
      (∀ e ∈ E, 1 < e) ∧
      (q : ℝ) + 1 ≤ Real.exp ((β / (231 / 100) + 1 / 40000) * (z / Real.log z)) ∧
      ∀ d : ℕ,
        q < d →
          d ∣ N →
          (∀ p ∈ d.primeFactors, Real.log (p : ℝ) ^ 2 < Real.log d) →
          (d : ℝ) ≤ X ^ (83 / 200 : ℝ) →
          (∀ e ∈ E, ¬e ∣ d) →
          X ^ (1 - 83 / 200 : ℝ) / 2 ≤ thetaInProgressionReal ((d : ℝ) * X ^ (1 - 83 / 200 : ℝ)) d 1

/-- At any natural scale, the first-stage theta input is equivalent to testing divisors
from the floor of the count budget onwards. Taking its predecessor realizes the largest
admissible cutoff, including when the budget is integral. -/
theorem primorialDivisorTheta_iff_floor (z : ℕ) :
    let N := (NumberTheory.PrimeProducts.primeSetLE z).prod id
    let X := Real.exp ((200 / 249 + 1 / 100000) * (z : ℝ))
    let β : ℝ := 1 + (1 - 83 / 200) * ((1 / 3) / (83 / 200) + 1 / 100000)
    let H := Real.exp ((β / (231 / 100) + 1 / 40000) * (z / Real.log z))
    PrimorialDivisorTheta z ↔
      ∃ E : Finset ℕ,
        Real.log (2 ^ E.card : ℝ) ≤ (1 / 20000 : ℝ) * ((z : ℝ) / Real.log z) ∧
          (∀ e ∈ E, 1 < e) ∧
          ∀ d : ℕ,
            ⌊H⌋₊ ≤ d →
              d ∣ N →
              (∀ p ∈ d.primeFactors, Real.log (p : ℝ) ^ 2 < Real.log d) →
              (d : ℝ) ≤ X ^ (83 / 200 : ℝ) →
              (∀ e ∈ E, ¬e ∣ d) →
              X ^ (1 - 83 / 200 : ℝ) / 2 ≤
                thetaInProgressionReal ((d : ℝ) * X ^ (1 - 83 / 200 : ℝ)) d 1 := by
  intro N X β H
  have hβ : 0 ≤ β / (231 / 100) + 1 / 40000 := by norm_num only [β]
  have hH : 1 ≤ H :=
    Real.one_le_exp (mul_nonneg hβ (div_nonneg (Nat.cast_nonneg z) (Real.log_natCast_nonneg z)))
  have hpos : 1 ≤ ⌊H⌋₊ := (Nat.le_floor (by exact_mod_cast hH))
  constructor
  · rintro ⟨E, q, hc, he, hq, hθ⟩
    have hle : q + 1 ≤ ⌊H⌋₊ := Nat.le_floor (by exact_mod_cast hq)
    exact ⟨E, hc, he, fun d hd ↦ hθ d (hle.trans hd)⟩
  · rintro ⟨E, hc, he, hθ⟩
    have hs : ⌊H⌋₊ - 1 + 1 = ⌊H⌋₊ := Nat.sub_add_cancel hpos
    refine ⟨E, ⌊H⌋₊ - 1, hc, he, ?_, fun d hd ↦ hθ d (hs ▸ hd)⟩
    have hb := Nat.floor_le (zero_le_one.trans hH)
    exact_mod_cast (show ((⌊H⌋₊ - 1 + 1 : ℕ) : ℝ) ≤ H by rwa [hs])

/-- At the one-third scale, any supplied theta lower bound outside the
bounded exceptional set gives a squarefree seed modulus. The retained
primes are above `C*t` and its Carmichael function divides `k*N`. -/
theorem eventually_third_seed_modulus {C : ℕ} (hC : 0 < C) :
    ∃ t₀ : ℕ,
      ∀ᶠ z : ℕ in Filter.atTop,
        let N := (NumberTheory.PrimeProducts.primeSetLE z).prod id
        let X := Real.exp ((200 / 249 + 1 / 100000) * (z : ℝ))
        let β := 1 + (1 - 83 / 200) * ((1 / 3) / (83 / 200) + 1 / 100000)
        PrimorialDivisorTheta z →
          ∀ t : ℕ,
            t₀ ≤ t →
              (t : ℝ) ≤ Real.exp ((β / (231 / 100) + 1 / 40000) * (z / Real.log z)) →
              ∃ k L : ℕ,
                0 < k ∧
                  k ≤ ⌈X ^ (1 - 83 / 200 : ℝ)⌉₊ ∧
                  Squarefree L ∧
                  t ≤ 2 * L.primeFactors.card ∧
                  L.primeFactors.card ≤ t ∧
                  (∑ p ∈ L.primeFactors, (p : ℝ)⁻¹) ≤ (C : ℝ)⁻¹ ∧
                  ArithmeticFunction.carmichael L ∣ k * N ∧
                  ∀ p ∈ L.primeFactors, C * t < p ∧ p ≤ ⌊X⌋₊ := by
  obtain ⟨t₀, ht₀⟩ := Filter.eventually_atTop.mp (eventually_primeCounting_mul_le_half C hC)
  refine ⟨max 1 t₀, ?_⟩
  let β : ℝ := 1 + (1 - 83 / 200) * ((1 / 3) / (83 / 200) + 1 / 100000)
  have ha : 0 < β / (231 / 100) + 1 / 40000 := by norm_num only [β]
  filter_upwards [eventually_third_seed_primes_above, eventually_smooth_cutoff_le ha] with z hseed
    hsmooth
  dsimp only at hseed ⊢
  rintro ⟨E, q, hE, he, hq, hθ⟩ t ht htarget
  let s := ⌊Real.exp (Real.log (z : ℝ) ^ 2)⌋₊
  have hbudget :
    ((max q s : ℕ) : ℝ) + 1 ≤ Real.exp ((β / (231 / 100) + 1 / 40000) * (z / Real.log z)) := by
    rcases le_total q s with h | h
    · rw [max_eq_right h]
      exact hsmooth
    · rw [max_eq_left h]
      exact hq
  obtain ⟨k, hk, hcut, P, hP, hp⟩ :=
    hseed E hE he (max q s) hbudget
      (fun d hqd hd ↦
        hθ d ((le_max_left q s).trans_lt hqd) hd
          (fun _ hp ↦ primorial_factor_log_sq hd ((le_max_right q s).trans_lt hqd) hp))
      t htarget
  apply seed_modulus_at hC ((le_max_left 1 t₀).trans ht) (ht₀ t ((le_max_right 1 t₀).trans ht))
  refine ⟨k, hk, hcut, P, hP, fun p hm ↦ ?_⟩
  obtain ⟨hpr, hpx, d, _, hd, heq⟩ := hp p hm
  exact ⟨hpr, hpx, d, hd, heq⟩

/-- The logarithm of the primorial at a natural scale equals its theta sum,
by expanding the logarithm of the product over the same set of primes. -/
theorem log_primorial_eq_theta (z : ℕ) :
    Real.log (((NumberTheory.PrimeProducts.primeSetLE z).prod id : ℕ) : ℝ) =
      Chebyshev.theta (z : ℝ) := by
  have hset : NumberTheory.PrimeProducts.primeSetLE z = (Finset.Ioc 0 z).filter Nat.Prime := by
    ext p
    simp only [NumberTheory.PrimeProducts.primeSetLE, Finset.mem_filter, Finset.mem_range,
      Finset.mem_Ioc, Nat.lt_succ_iff]
    exact ⟨fun hp => ⟨⟨hp.2.pos, hp.1⟩, hp.2⟩, fun hp => ⟨hp.1.2, hp.2⟩⟩
  rw [Nat.cast_prod, hset, Real.log_prod]
  · simp only [Chebyshev.theta, Nat.floor_natCast, id_eq]
  · intro p hp
    exact_mod_cast (Finset.mem_filter.mp hp).2.ne_zero

/-- By the theta form of the prime number theorem, the logarithm of the
primorial is eventually at most `(1 + ε) * z` for every positive `ε`. -/
theorem eventually_log_primorial_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ z : ℕ in Filter.atTop,
      Real.log (((NumberTheory.PrimeProducts.primeSetLE z).prod id : ℕ) : ℝ) ≤
        (1 + ε) * (z : ℝ) := by
  have ht := Chebyshev.tendsto_theta_div_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_lt_nhds (lt_add_of_pos_right 1 hε)),
    Filter.eventually_ge_atTop (1 : ℕ)] with z h hz
  have hz₀ : (0 : ℝ) < z := by exact_mod_cast (Nat.zero_lt_one.trans_le hz)
  rw [log_primorial_eq_theta]
  exact ((div_lt_iff₀ hz₀).mp h).le

/-- At a fixed primorial scale, a divisor of `k*N` has the stated logarithmic
bound when the primorial and quotient ceiling fit the two halves of the slack. -/
theorem seed_log_carmichael_at {ε ρ a : ℝ} (hε : 0 < ε) (hρ : 0 ≤ ρ) (ha : 0 ≤ a) {z : ℕ}
    (hz : 2 / ε ≤ (z : ℝ))
    (hN :
      Real.log (((NumberTheory.PrimeProducts.primeSetLE z).prod id : ℕ) : ℝ) ≤ (1 + ε / 2) * z) :
    let N := (NumberTheory.PrimeProducts.primeSetLE z).prod id
    let X := Real.exp (ρ * (z : ℝ))
    let β := 1 + a * ρ
    ∀ k L : ℕ,
      0 < k →
        k ≤ ⌈X ^ (a)⌉₊ →
        ArithmeticFunction.carmichael L ∣ k * N →
        Real.log (ArithmeticFunction.carmichael L : ℝ) ≤ (β + ε) * (z : ℝ) := by
  dsimp only
  intro k L hk hK hdvd
  let N := (NumberTheory.PrimeProducts.primeSetLE z).prod id
  let X := Real.exp (ρ * (z : ℝ))
  have hX : 1 ≤ X := Real.one_le_exp (mul_nonneg hρ (Nat.cast_nonneg z))
  have hu : 1 ≤ X ^ a := Real.one_le_rpow hX ha
  have hKr : (k : ℝ) ≤ 2 * X ^ a :=
    calc
      (k : ℝ) ≤ (⌈X ^ a⌉₊ : ℝ) := by exact_mod_cast hK
      _ ≤ X ^ a + 1 := (Nat.ceil_lt_add_one (zero_le_one.trans hu)).le
      _ ≤ 2 * X ^ a := by linarith only [hu]
  have hk₀ : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hN₀ : (0 : ℝ) < N := Nat.cast_pos.mpr (NumberTheory.PrimeProducts.primeProductLE_pos z)
  have hKN := Nat.mul_pos hk (NumberTheory.PrimeProducts.primeProductLE_pos z)
  have hlam : (0 : ℝ) < ArithmeticFunction.carmichael L :=
    Nat.cast_pos.mpr (Nat.pos_of_dvd_of_pos hdvd hKN)
  have hlog :=
    Real.log_le_log hlam
      (show (ArithmeticFunction.carmichael L : ℝ) ≤ ↑(k * N) by
        exact_mod_cast Nat.le_of_dvd hKN hdvd)
  have hlogK := Real.log_le_log hk₀ hKr
  rw [Nat.cast_mul, Real.log_mul hk₀.ne' hN₀.ne'] at hlog
  rw [Real.log_mul (by norm_num only) (zero_lt_one.trans_le hu).ne',
    Real.log_rpow (zero_lt_one.trans_le hX)] at hlogK
  have hlogX : Real.log X = ρ * (z : ℝ) := Real.log_exp _
  rw [hlogX] at hlogK
  have htwo : Real.log 2 ≤ 1 := by
    simpa only [show (2 : ℝ) - 1 = 1 by norm_num only] using
      Real.log_le_sub_one_of_pos (by norm_num only : (0 : ℝ) < 2)
  have hslack : 1 ≤ ε / 2 * (z : ℝ) := by
    have h := (div_le_iff₀ hε).mp hz
    nlinarith only [h]
  nlinarith only [hlog, hlogK, hN, htwo, hslack]

/-- Specialize the logarithmic Carmichael bound to the three-eighths scale. -/
theorem eighths_log_carmichael_at {ε : ℝ} (hε : 0 < ε) {z : ℕ} (hz : 2 / ε ≤ (z : ℝ))
    (hN :
      Real.log (((NumberTheory.PrimeProducts.primeSetLE z).prod id : ℕ) : ℝ) ≤ (1 + ε / 2) * z) :
    let N := (NumberTheory.PrimeProducts.primeSetLE z).prod id
    let X := Real.exp ((3750 / 4999 + 1 / 100000) * (z : ℝ))
    let β := 1 + (1 - 4999 / 10000) * ((3 / 8) / (4999 / 10000) + 1 / 100000)
    ∀ k L : ℕ,
      0 < k →
        k ≤ ⌈X ^ (1 - 4999 / 10000 : ℝ)⌉₊ →
        ArithmeticFunction.carmichael L ∣ k * N →
        Real.log (ArithmeticFunction.carmichael L : ℝ) ≤ (β + ε) * (z : ℝ) := by
  simpa only [show (3 / 8 : ℝ) / (4999 / 10000) = 3750 / 4999 by norm_num only] using
    seed_log_carmichael_at (ρ := 3750 / 4999 + 1 / 100000) (a := 1 - 4999 / 10000) hε
      (by norm_num only) (by norm_num only) hz hN

/-- The first-stage Carmichael function satisfies the logarithmic scale in
the second-stage concentration argument. The positive slack absorbs the
ceiling on the quotient and the primorial error. -/
theorem eventually_eighths_log_carmichael {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ z : ℕ in Filter.atTop,
      let N := (NumberTheory.PrimeProducts.primeSetLE z).prod id
      let X := Real.exp ((3750 / 4999 + 1 / 100000) * (z : ℝ))
      let β := 1 + (1 - 4999 / 10000) * ((3 / 8) / (4999 / 10000) + 1 / 100000)
      ∀ k L : ℕ,
        0 < k →
          k ≤ ⌈X ^ (1 - 4999 / 10000 : ℝ)⌉₊ →
          ArithmeticFunction.carmichael L ∣ k * N →
          Real.log (ArithmeticFunction.carmichael L : ℝ) ≤ (β + ε) * (z : ℝ) := by
  have hlarge := tendsto_natCast_atTop_atTop.eventually (Filter.eventually_ge_atTop (2 / ε))
  filter_upwards [eventually_log_primorial_le (half_pos hε), hlarge] with z hN hz
  exact eighths_log_carmichael_at hε hz hN

/-- At the one-third primorial scale, the primorial upper bound and the
rounded quotient bound give the logarithmic Carmichael bound with any positive slack. -/
theorem eventually_third_log_carmichael {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ z : ℕ in Filter.atTop,
      let N := (NumberTheory.PrimeProducts.primeSetLE z).prod id
      let X := Real.exp ((200 / 249 + 1 / 100000) * (z : ℝ))
      let β := 1 + (1 - 83 / 200) * ((1 / 3) / (83 / 200) + 1 / 100000)
      ∀ k L : ℕ,
        0 < k →
          k ≤ ⌈X ^ (1 - 83 / 200 : ℝ)⌉₊ →
          ArithmeticFunction.carmichael L ∣ k * N →
          Real.log (ArithmeticFunction.carmichael L : ℝ) ≤ (β + ε) * (z : ℝ) := by
  have hlarge := tendsto_natCast_atTop_atTop.eventually (Filter.eventually_ge_atTop (2 / ε))
  filter_upwards [eventually_log_primorial_le (half_pos hε), hlarge] with z hN hz
  simpa only [show (1 / 3 : ℝ) / (83 / 200) = 200 / 249 by norm_num only] using
    seed_log_carmichael_at (ρ := 200 / 249 + 1 / 100000) (a := 1 - 83 / 200) hε (by norm_num only)
      (by norm_num only) hz hN

/-- A logarithmic lower bound and a squared-logarithm upper bound allow the
linear factor and the exponential factor each half of the exponent budget. -/
private theorem linear_exp_le_at {b ε : ℝ} (hε : 0 < ε) {z : ℕ} (hz₁ : 1 ≤ z)
    (hz : max 1 (b / (ε / 2)) ≤ Real.log z) (hsq : Real.log z ^ 2 ≤ ε / 2 * (z : ℝ)) :
    (z : ℝ) * Real.exp (b * (z / Real.log z)) ≤ Real.exp (ε * (z : ℝ)) := by
  have hL := (le_max_left 1 (b / (ε / 2))).trans hz
  have hLpos := zero_lt_one.trans_le hL
  have hz₀ : (0 : ℝ) < z := Nat.cast_pos.mpr (Nat.zero_lt_one.trans_le hz₁)
  have hlin : Real.log z ≤ ε / 2 * (z : ℝ) := (le_self_pow₀ hL (by decide : 2 ≠ 0)).trans hsq
  have hcoef : b / Real.log z ≤ ε / 2 := by
    apply (div_le_iff₀ hLpos).mpr
    exact (div_le_iff₀ (half_pos hε)).mp ((le_max_right 1 _).trans hz) |>.trans_eq (mul_comm _ _)
  conv_lhs =>
    arg 1
    rw [← Real.exp_log hz₀]
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hmul : b * (z / Real.log z) ≤ ε / 2 * (z : ℝ) := by
    rw [← mul_div_assoc, ← div_mul_eq_mul_div]
    exact mul_le_mul_of_nonneg_right hcoef hz₀.le
  linarith only [hlin, hmul]

/-- A linear factor times `exp (b * z / log z)` is eventually at most
`exp (ε * z)` for every positive `ε`. The two factors each use half the
available exponent. -/
theorem eventually_linear_exp_le {b ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ z : ℕ in Filter.atTop,
      (z : ℝ) * Real.exp (b * (z / Real.log z)) ≤ Real.exp (ε * (z : ℝ)) := by
  have hlog :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (Filter.eventually_ge_atTop (max 1 (b / (ε / 2))))
  filter_upwards [hlog, eventually_log_sq_le (half_pos hε), Filter.eventually_ge_atTop (1 : ℕ)] with
    z hz hsq hz₁
  exact linear_exp_le_at hε hz₁ hz hsq

/-- Combine the two fixed-scale factor estimates for the second-stage concentration. -/
private theorem seed_carmichael_log_product {ε ρ a b : ℝ} {z : ℕ} (hρ : ρ ≤ 1)
    (hlam :
      let N := (NumberTheory.PrimeProducts.primeSetLE z).prod id
      let X := Real.exp (ρ * (z : ℝ))
      let β := 1 + a * ρ
      ∀ k L : ℕ,
        0 < k →
          k ≤ ⌈X ^ (a)⌉₊ →
          ArithmeticFunction.carmichael L ∣ k * N →
          Real.log (ArithmeticFunction.carmichael L : ℝ) ≤ (β + ε / 2) * (z : ℝ))
    (hsmall : (z : ℝ) * Real.exp (b * (z / Real.log z)) ≤ Real.exp (ε / 2 * (z : ℝ))) :
    let N := (NumberTheory.PrimeProducts.primeSetLE z).prod id
    let X := Real.exp (ρ * (z : ℝ))
    let β := 1 + a * ρ
    ∀ k L : ℕ,
      0 < k →
        k ≤ ⌈X ^ (a)⌉₊ →
        ArithmeticFunction.carmichael L ∣ k * N →
        Squarefree L →
        (L.primeFactors.card : ℝ) ≤ Real.exp (b * (z / Real.log z)) →
        (∀ p ∈ L.primeFactors, (p : ℝ) ≤ X) →
        (ArithmeticFunction.carmichael L : ℝ) * Real.log (L : ℝ) ≤
          Real.exp ((β + ε) * (z : ℝ)) := by
  dsimp only at hlam ⊢
  intro k L hk hkX hdvd hsq hcard hp
  let X := Real.exp (ρ * (z : ℝ))
  have hlogX : Real.log X ≤ (z : ℝ) := by
    dsimp only [X]
    rw [Real.log_exp]
    exact mul_le_of_le_one_left (Nat.cast_nonneg z) hρ
  have hL : Real.log (L : ℝ) ≤ (L.primeFactors.card : ℝ) * (z : ℝ) := by
    conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hsq, Nat.cast_prod]
    rw [Real.log_prod]
    · rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact
        Finset.sum_le_sum fun p h =>
          (Real.log_le_log (Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors h).pos) (hp p h)).trans
            hlogX
    · intro p h
      exact_mod_cast (Nat.prime_of_mem_primeFactors h).ne_zero
  have hlogBound :=
    hL.trans
      ((mul_le_mul_of_nonneg_right hcard (Nat.cast_nonneg z)).trans
        ((mul_comm _ (z : ℝ)).trans_le hsmall))
  have hpos : (0 : ℝ) < ArithmeticFunction.carmichael L := by
    exact
      Nat.cast_pos.mpr
        (Nat.pos_of_dvd_of_pos hdvd
          (Nat.mul_pos hk (NumberTheory.PrimeProducts.primeProductLE_pos z)))
  have hlamBound := (Real.log_le_iff_le_exp hpos).mp (hlam k L hk hkX hdvd)
  have hL₀ : 0 ≤ Real.log (L : ℝ) :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hsq.ne_zero)
  refine (mul_le_mul hlamBound hlogBound hL₀ (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  ring

/-- For any nonnegative seed scale and quotient exponent, the concentration factor
of a squarefree seed modulus fits every positive slack above the primorial and quotient
exponent. The entropy bound on the number of factors absorbs their logarithmic sizes. -/
theorem eventually_seed_concentration {ρ a b ε : ℝ} (hρ : 0 ≤ ρ) (ha : 0 ≤ a) (hε : 0 < ε) :
    ∀ᶠ z : ℕ in Filter.atTop,
      let N := (NumberTheory.PrimeProducts.primeSetLE z).prod id
      let X := Real.exp (ρ * (z : ℝ))
      ∀ k L : ℕ,
        0 < k →
          k ≤ ⌈X ^ a⌉₊ →
          ArithmeticFunction.carmichael L ∣ k * N →
          Squarefree L →
          (L.primeFactors.card : ℝ) ≤ Real.exp (b * (z / Real.log z)) →
          (∀ p ∈ L.primeFactors, (p : ℝ) ≤ X) →
          (ArithmeticFunction.carmichael L : ℝ) * Real.log (L : ℝ) ≤
            Real.exp ((1 + a * ρ + ε) * (z : ℝ)) := by
  filter_upwards [eventually_log_primorial_le (half_pos (half_pos hε)),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (2 / (ε / 2)),
    eventually_seed_log_loss (ρ / 4) zero_lt_one,
    eventually_linear_exp_le (b := b + 1) (half_pos hε), Filter.eventually_ge_atTop (1 : ℕ)] with z
    hN hz hl hs hz₁
  dsimp only
  intro k L hk hkX hd hsq hcard hp
  have hh := seed_log_carmichael_at (half_pos hε) hρ ha hz hN k L hk hkX hd
  have hpos :=
    Nat.cast_pos (α := ℝ) |>.mpr
      (Nat.pos_of_dvd_of_pos hd (Nat.mul_pos hk (NumberTheory.PrimeProducts.primeProductLE_pos z)))
  have hx := (Real.log_le_iff_le_exp hpos).mp hh
  rw [Real.log_exp, one_mul] at hl
  have hlog : ρ * (z : ℝ) ≤ Real.exp ((z : ℝ) / Real.log z) := by linarith only [hl]
  have hL : Real.log (L : ℝ) ≤ (L.primeFactors.card : ℝ) * (ρ * z) := by
    conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hsq, Nat.cast_prod]
    rw [Real.log_prod, ← nsmul_eq_mul, ← Finset.sum_const]
    · exact
        Finset.sum_le_sum fun p h =>
          (Real.log_le_log (Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors h).pos)
                (hp p h)).trans_eq
            (Real.log_exp _)
    · intro p h
      exact_mod_cast (Nat.prime_of_mem_primeFactors h).ne_zero
  have hprod := mul_le_mul hcard hlog (mul_nonneg hρ (Nat.cast_nonneg z)) (Real.exp_pos _).le
  rw [← Real.exp_add, ← add_one_mul] at hprod
  have hsmall := (le_mul_of_one_le_left (Real.exp_pos _).le (Nat.one_le_cast.mpr hz₁)).trans hs
  have hL₀ := Real.log_nonneg (Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr hsq.ne_zero))
  refine (mul_le_mul hx (hL.trans (hprod.trans hsmall)) hL₀ (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  ring

/-- At a fixed primorial scale, bound the seed product by its prime count
times the maximum log prime. Combine with the Carmichael value using the
primorial and logarithmic bounds that allocate half the slack to each factor. -/
theorem eighths_carmichael_log_product_at {ε : ℝ} (hε : 0 < ε) {z : ℕ} (hz₁ : 1 ≤ z)
    (hz : 2 / (ε / 2) ≤ (z : ℝ))
    (hN :
      Real.log (((NumberTheory.PrimeProducts.primeSetLE z).prod id : ℕ) : ℝ) ≤ (1 + ε / 2 / 2) * z)
    (hlog :
      max 1
          (((1 + (1 - 4999 / 10000) * ((3 / 8) / (4999 / 10000) + 1 / 100000)) / (52 / 25) +
              1 / 20000) /
            (ε / 2 / 2)) ≤
        Real.log z)
    (hsq : Real.log z ^ 2 ≤ ε / 2 / 2 * (z : ℝ)) :
    let N := (NumberTheory.PrimeProducts.primeSetLE z).prod id
    let X := Real.exp ((3750 / 4999 + 1 / 100000) * (z : ℝ))
    let β := 1 + (1 - 4999 / 10000) * ((3 / 8) / (4999 / 10000) + 1 / 100000)
    ∀ k L : ℕ,
      0 < k →
        k ≤ ⌈X ^ (1 - 4999 / 10000 : ℝ)⌉₊ →
        ArithmeticFunction.carmichael L ∣ k * N →
        Squarefree L →
        (L.primeFactors.card : ℝ) ≤ Real.exp ((β / (52 / 25) + 1 / 20000) * (z / Real.log z)) →
        (∀ p ∈ L.primeFactors, (p : ℝ) ≤ X) →
        (ArithmeticFunction.carmichael L : ℝ) * Real.log (L : ℝ) ≤
          Real.exp ((β + ε) * (z : ℝ)) := by
  have hlam := eighths_log_carmichael_at (half_pos hε) hz hN
  have hsmall := linear_exp_le_at (half_pos hε) hz₁ hlog hsq
  simp only [show (3 / 8 : ℝ) / (4999 / 10000) = 3750 / 4999 by norm_num only] at hlam hsmall ⊢
  exact
    seed_carmichael_log_product (ρ := 3750 / 4999 + 1 / 100000) (a := 1 - 4999 / 10000) (b :=
      (1 + (1 - 4999 / 10000) * (3750 / 4999 + 1 / 100000)) / (52 / 25) + 1 / 20000)
      (by norm_num only) hlam hsmall

/-- The seed modulus satisfies the combined bound needed by second-stage
concentration. The Carmichael function supplies the coefficient `β` and
the logarithm of the seed product is absorbed by arbitrary positive slack. -/
theorem eventually_eighths_carmichael_log_product {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ z : ℕ in Filter.atTop,
      let N := (NumberTheory.PrimeProducts.primeSetLE z).prod id
      let X := Real.exp ((3750 / 4999 + 1 / 100000) * (z : ℝ))
      let β := 1 + (1 - 4999 / 10000) * ((3 / 8) / (4999 / 10000) + 1 / 100000)
      ∀ k L : ℕ,
        0 < k →
          k ≤ ⌈X ^ (1 - 4999 / 10000 : ℝ)⌉₊ →
          ArithmeticFunction.carmichael L ∣ k * N →
          Squarefree L →
          (L.primeFactors.card : ℝ) ≤ Real.exp ((β / (52 / 25) + 1 / 20000) * (z / Real.log z)) →
          (∀ p ∈ L.primeFactors, (p : ℝ) ≤ X) →
          (ArithmeticFunction.carmichael L : ℝ) * Real.log (L : ℝ) ≤
            Real.exp ((β + ε) * (z : ℝ)) := by
  filter_upwards [eventually_eighths_log_carmichael (half_pos hε),
    eventually_linear_exp_le (b :=
      (1 + (1 - 4999 / 10000) * ((3 / 8) / (4999 / 10000) + 1 / 100000)) / (52 / 25) + 1 / 20000)
      (half_pos hε)] with
    z hlam hsmall
  simp only [show (3 / 8 : ℝ) / (4999 / 10000) = 3750 / 4999 by norm_num only] at hlam hsmall ⊢
  exact
    seed_carmichael_log_product (ρ := 3750 / 4999 + 1 / 100000) (a := 1 - 4999 / 10000) (b :=
      (1 + (1 - 4999 / 10000) * (3750 / 4999 + 1 / 100000)) / (52 / 25) + 1 / 20000)
      (by norm_num only) hlam hsmall

/-- For the one-third seed, combine the Carmichael-function estimate with
the bound on the number and size of its prime factors. The logarithm of
the product fits any positive additional exponent slack. -/
theorem eventually_third_carmichael_log_product {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ z : ℕ in Filter.atTop,
      let N := (NumberTheory.PrimeProducts.primeSetLE z).prod id
      let X := Real.exp ((200 / 249 + 1 / 100000) * (z : ℝ))
      let β := 1 + (1 - 83 / 200) * ((1 / 3) / (83 / 200) + 1 / 100000)
      ∀ k L : ℕ,
        0 < k →
          k ≤ ⌈X ^ (1 - 83 / 200 : ℝ)⌉₊ →
          ArithmeticFunction.carmichael L ∣ k * N →
          Squarefree L →
          (L.primeFactors.card : ℝ) ≤ Real.exp ((β / (231 / 100) + 1 / 40000) * (z / Real.log z)) →
          (∀ p ∈ L.primeFactors, (p : ℝ) ≤ X) →
          (ArithmeticFunction.carmichael L : ℝ) * Real.log (L : ℝ) ≤
            Real.exp ((β + ε) * (z : ℝ)) := by
  let β : ℝ := 1 + (1 - 83 / 200) * (200 / 249 + 1 / 100000)
  let b := β / (231 / 100) + 1 / 40000
  filter_upwards [eventually_third_log_carmichael (half_pos hε),
    eventually_linear_exp_le (b := b) (half_pos hε)] with z hlam hsmall
  simp only [show (1 / 3 : ℝ) / (83 / 200) = 200 / 249 by norm_num only] at hlam ⊢
  exact
    seed_carmichael_log_product (ρ := 200 / 249 + 1 / 100000) (a := 1 - 83 / 200) (b := b)
      (by norm_num only) hlam hsmall

/-- A squarefree modulus with all prime factors at most `x` supplies at
least `choose (ω L) s` divisors below `x ^ s`, by taking the products of
exactly `s` distinct prime factors. -/
theorem choose_le_seed_power_count {L x s : ℕ} (hsq : Squarefree L)
    (hbound : ∀ p ∈ L.primeFactors, p ≤ x) :
    L.primeFactors.card.choose s ≤ (restrictedDivisors L (x ^ s)).card := by
  let P := L.primeFactors
  have hsub :
    NumberTheory.PrimeProducts.fixedPrimeFactorProductsOf P s ⊆ restrictedDivisors L (x ^ s) := by
    intro d hd
    obtain ⟨U, hU, rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨hUP, hcard⟩ := Finset.mem_powersetCard.mp hU
    refine (mem_restrictedDivisors hsq.ne_zero).mpr ⟨?_, ?_⟩
    · exact
        (Finset.prod_dvd_prod_of_subset U P id hUP).trans
          (dvd_of_eq (Nat.prod_primeFactors_of_squarefree hsq))
    · rw [← hcard]
      exact Finset.prod_le_pow_card U id x (fun p hp => hbound p (hUP hp))
  rw [←
    NumberTheory.PrimeProducts.fixedPrimeFactorProductsOf_card P s
      (fun _ hp => Nat.prime_of_mem_primeFactors hp)]
  exact Finset.card_le_card hsub

/-- At a fixed primorial scale, combine the seed and concentration bounds.
Products of exactly `s` prime factors supply the second-stage divisor count. -/
theorem eighths_second_stage_data_at {C t z : ℕ} {ε : ℝ}
    (htX :
      let β := 1 + (1 - 4999 / 10000) * ((3 / 8) / (4999 / 10000) + 1 / 100000)
      (t : ℝ) ≤ Real.exp ((β / (52 / 25) + 1 / 20000) * (z / Real.log z)))
    (hseed :
      let N := (NumberTheory.PrimeProducts.primeSetLE z).prod id
      let X := Real.exp ((3750 / 4999 + 1 / 100000) * (z : ℝ))
      ∃ k L : ℕ,
        0 < k ∧
          k ≤ ⌈X ^ (1 - 4999 / 10000 : ℝ)⌉₊ ∧
          Squarefree L ∧
          t ≤ 2 * L.primeFactors.card ∧
          L.primeFactors.card ≤ t ∧
          (∑ p ∈ L.primeFactors, (p : ℝ)⁻¹) ≤ (C : ℝ)⁻¹ ∧
          ArithmeticFunction.carmichael L ∣ k * N ∧ ∀ p ∈ L.primeFactors, C * t < p ∧ p ≤ ⌊X⌋₊)
    (hconcentrate :
      let N := (NumberTheory.PrimeProducts.primeSetLE z).prod id
      let X := Real.exp ((3750 / 4999 + 1 / 100000) * (z : ℝ))
      let β := 1 + (1 - 4999 / 10000) * ((3 / 8) / (4999 / 10000) + 1 / 100000)
      ∀ k L : ℕ,
        0 < k →
          k ≤ ⌈X ^ (1 - 4999 / 10000 : ℝ)⌉₊ →
          ArithmeticFunction.carmichael L ∣ k * N →
          Squarefree L →
          (L.primeFactors.card : ℝ) ≤ Real.exp ((β / (52 / 25) + 1 / 20000) * (z / Real.log z)) →
          (∀ p ∈ L.primeFactors, (p : ℝ) ≤ X) →
          (ArithmeticFunction.carmichael L : ℝ) * Real.log (L : ℝ) ≤ Real.exp ((β + ε) * (z : ℝ))) :
      let X := Real.exp ((3750 / 4999 + 1 / 100000) * (z : ℝ))
      let β := 1 + (1 - 4999 / 10000) * ((3 / 8) / (4999 / 10000) + 1 / 100000)
      ∃ L : ℕ,
      Squarefree L ∧
        t ≤ 2 * L.primeFactors.card ∧
        L.primeFactors.card ≤ t ∧
        (∑ p ∈ L.primeFactors, (p : ℝ)⁻¹) ≤ (C : ℝ)⁻¹ ∧
        (ArithmeticFunction.carmichael L : ℝ) * Real.log (L : ℝ) ≤ Real.exp ((β + ε) * (z : ℝ)) ∧
        (∀ p ∈ L.primeFactors, C * t < p ∧ p ≤ ⌊X⌋₊) ∧
        ∀ s : ℕ, L.primeFactors.card.choose s ≤ (restrictedDivisors L (⌊X⌋₊ ^ s)).card := by
  obtain ⟨k, L, hk, hkX, hsq, hhalf, hcard, hrec, hlam, hp⟩ := hseed
  have hcardR : (L.primeFactors.card : ℝ) ≤ (t : ℝ) := by exact_mod_cast hcard
  have hprimes (p : ℕ) (hpL : p ∈ L.primeFactors) :
    (p : ℝ) ≤ Real.exp ((3750 / 4999 + 1 / 100000) * (z : ℝ)) :=
    (show (p : ℝ) ≤ _ by exact_mod_cast (hp p hpL).2).trans (Nat.floor_le (Real.exp_pos _).le)
  exact
    ⟨L, hsq, hhalf, hcard, hrec, hconcentrate k L hk hkX hlam hsq (hcardR.trans htX) hprimes, hp,
      fun _ => choose_le_seed_power_count hsq (fun p hpL => (hp p hpL).2)⟩

/-- Smooth-divisor theta supply with bounded first-stage exceptions yields a seed modulus
with concentration and fixed-factor divisor counts for the second-stage sieve. -/
theorem eventually_exceptional_second_stage {r b θ η ε : ℝ} {C : ℕ} (hC : 0 < C) (hr : 0 < r)
    (hr₁ : r < 1) (hb : 0 < b) (he : b < seedEntropy r) (ht : 0 < θ) (ht₁ : θ < 1) (hη : 0 < η)
    (hε : 0 < ε) (D : ℕ) :
    ∃ t₀ : ℕ,
      ∀ᶠ z : ℕ in Filter.atTop,
        let X := Real.exp ((r / θ + η) * (z : ℝ))
        let N := (NumberTheory.PrimeProducts.primeSetLE z).prod id
        ∀ E : Finset ℕ,
          E.card ≤ D →
            (∀ e ∈ E, 1 < e) →
            (∀ d : ℕ,
              ⌊Real.exp (Real.log (z : ℝ) ^ 2)⌋₊ < d →
                d ∣ N →
                (∀ p ∈ d.primeFactors, Real.log (p : ℝ) ^ 2 < Real.log d) →
                (d : ℝ) ≤ X ^ θ →
                (∀ e ∈ E, ¬e ∣ d) →
                X ^ (1 - θ) / 2 ≤ thetaInProgressionReal ((d : ℝ) * X ^ (1 - θ)) d 1) →
            ∀ t : ℕ,
              t₀ ≤ t →
                (t : ℝ) ≤ Real.exp (b * (z / Real.log z)) →
                ∃ L : ℕ,
                  Squarefree L ∧
                    t ≤ 2 * L.primeFactors.card ∧
                    L.primeFactors.card ≤ t ∧
                    (∑ p ∈ L.primeFactors, (p : ℝ)⁻¹) ≤ (C : ℝ)⁻¹ ∧
                    (ArithmeticFunction.carmichael L : ℝ) * Real.log (L : ℝ) ≤
                      Real.exp ((1 + (1 - θ) * (r / θ + η) + ε) * (z : ℝ)) ∧
                    (∀ p ∈ L.primeFactors, C * t < p ∧ p ≤ ⌊X⌋₊) ∧
                    ∀ s : ℕ,
                      L.primeFactors.card.choose s ≤ (restrictedDivisors L (⌊X⌋₊ ^ s)).card := by
  obtain ⟨t₀, hm⟩ := eventually_exceptional_seed_modulus hC hr hr₁ hb he ht ht₁ hη D
  refine ⟨t₀, ?_⟩
  filter_upwards [hm,
    eventually_seed_concentration (b := b) (add_pos (div_pos hr ht) hη).le (sub_nonneg.mpr ht₁.le)
      hε] with
    z hm hc
  dsimp only at hm hc ⊢
  intro E hD hE hdist t hmin hT
  obtain ⟨k, L, hk, hkX, hsq, hhalf, hcard, hrec, hd, hp⟩ := hm E hD hE hdist t hmin hT
  refine
    ⟨L, hsq, hhalf, hcard, hrec,
      hc k L hk hkX hd hsq ((Nat.cast_le.mpr hcard).trans hT)
        (fun p h => (Nat.cast_le.mpr (hp p h).2).trans (Nat.floor_le (Real.exp_pos _).le)),
      hp, ?_⟩
  exact fun s => choose_le_seed_power_count hsq (fun p h => (hp p h).2)

/-- The three-eighths seed yields, under the uniform theta input, a
squarefree modulus with both the concentration bound and enough small
fixed-factor divisors for the second-stage sieve. -/
theorem eventually_eighths_second_stage_data {C : ℕ} (hC : 0 < C) {ε : ℝ} (hε : 0 < ε)
    (hθ :
      ∀ᶠ y : ℝ in Filter.atTop,
        ∀ d a : ℕ,
          0 < d →
            (d : ℝ) ≤ y ^ (4999 / 10000 : ℝ) →
            a.Coprime d → y / (2 * (d.totient : ℝ)) ≤ thetaInProgressionReal y d a) :
    ∃ t₀ : ℕ,
      ∀ᶠ z : ℕ in Filter.atTop,
        let X := Real.exp ((3750 / 4999 + 1 / 100000) * (z : ℝ))
        let β := 1 + (1 - 4999 / 10000) * ((3 / 8) / (4999 / 10000) + 1 / 100000)
        ∀ t : ℕ,
          t₀ ≤ t →
            (t : ℝ) ≤ Real.exp ((β / (52 / 25) + 1 / 20000) * (z / Real.log z)) →
            ∃ L : ℕ,
              Squarefree L ∧
                t ≤ 2 * L.primeFactors.card ∧
                L.primeFactors.card ≤ t ∧
                (∑ p ∈ L.primeFactors, (p : ℝ)⁻¹) ≤ (C : ℝ)⁻¹ ∧
                (ArithmeticFunction.carmichael L : ℝ) * Real.log (L : ℝ) ≤
                  Real.exp ((β + ε) * (z : ℝ)) ∧
                (∀ p ∈ L.primeFactors, C * t < p ∧ p ≤ ⌊X⌋₊) ∧
                ∀ s : ℕ, L.primeFactors.card.choose s ≤ (restrictedDivisors L (⌊X⌋₊ ^ s)).card := by
  obtain ⟨t₀, hseed⟩ := eventually_eighths_seed_modulus hC hθ
  refine ⟨t₀, ?_⟩
  filter_upwards [hseed, eventually_eighths_carmichael_log_product hε] with z hz hconcentrate
  dsimp only at hz hconcentrate ⊢
  intro t ht htX
  exact eighths_second_stage_data_at htX (hz t ht htX) hconcentrate

/-- Combine the one-third seed construction and the concentration bound.
Products of a fixed number of its prime factors supply the second-stage
divisor family. Only the first-stage theta input remains an assumption. -/
theorem eventually_third_second_stage_data {C : ℕ} (hC : 0 < C) {ε : ℝ} (hε : 0 < ε) :
    ∃ t₀ : ℕ,
      ∀ᶠ z : ℕ in Filter.atTop,
        let X := Real.exp ((200 / 249 + 1 / 100000) * (z : ℝ))
        let β := 1 + (1 - 83 / 200) * ((1 / 3) / (83 / 200) + 1 / 100000)
        PrimorialDivisorTheta z →
          ∀ t : ℕ,
            t₀ ≤ t →
              (t : ℝ) ≤ Real.exp ((β / (231 / 100) + 1 / 40000) * (z / Real.log z)) →
              ∃ L : ℕ,
                Squarefree L ∧
                  t ≤ 2 * L.primeFactors.card ∧
                  L.primeFactors.card ≤ t ∧
                  (∑ p ∈ L.primeFactors, (p : ℝ)⁻¹) ≤ (C : ℝ)⁻¹ ∧
                  (ArithmeticFunction.carmichael L : ℝ) * Real.log (L : ℝ) ≤
                    Real.exp ((β + ε) * (z : ℝ)) ∧
                  (∀ p ∈ L.primeFactors, C * t < p ∧ p ≤ ⌊X⌋₊) ∧
                  ∀ s : ℕ,
                    L.primeFactors.card.choose s ≤ (restrictedDivisors L (⌊X⌋₊ ^ s)).card := by
  obtain ⟨t₀, hseed⟩ := eventually_third_seed_modulus hC
  refine ⟨t₀, ?_⟩
  filter_upwards [hseed, eventually_third_carmichael_log_product hε] with z hseed hconc
  dsimp only at hseed hconc ⊢
  intro hθ t ht htX
  obtain ⟨k, L, hk, hkX, hsq, hhalf, hcard, hrec, hlam, hp⟩ := hseed hθ t ht htX
  have hcardR : (L.primeFactors.card : ℝ) ≤ t := by exact_mod_cast hcard
  have hprimes (p : ℕ) (hpL : p ∈ L.primeFactors) :
    (p : ℝ) ≤ Real.exp ((200 / 249 + 1 / 100000) * (z : ℝ)) :=
    (show (p : ℝ) ≤ _ by exact_mod_cast (hp p hpL).2).trans (Nat.floor_le (Real.exp_pos _).le)
  exact
    ⟨L, hsq, hhalf, hcard, hrec, hconc k L hk hkX hlam hsq (hcardR.trans htX) hprimes, hp, fun _ ↦
      choose_le_seed_power_count hsq (fun p hpL ↦ (hp p hpL).2)⟩

/-- Round the square root of the seed prime cutoff up before taking the
fifth power. This includes all products of `s` seed primes in the `2/5`
divisor cutoff and costs at most `5 * s * log 2` in the logarithmic scale. -/
theorem fixed_factor_sieve_scale {x : ℕ} (hx : 0 < x) (s : ℕ) :
    let u := ⌈Real.sqrt (x : ℝ)⌉₊ ^ s
    x ^ s ≤ reliableProp15DivisorCutoff (u ^ 5) ∧
      Real.log ((u ^ 5 : ℕ) : ℝ) ≤ 5 * (s : ℝ) * (Real.log (x : ℝ) / 2 + Real.log 2) := by
  dsimp only
  let r := Real.sqrt (x : ℝ)
  let v := ⌈r⌉₊
  have hx₁ : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have hr : 1 ≤ r := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hx₁
  have hv : r ≤ (v : ℝ) := Nat.le_ceil r
  have hv₀ : 0 < v := Nat.one_le_ceil_iff.mpr (zero_lt_one.trans_le hr)
  have hsquare : x ≤ v ^ 2 := by
    have hs := pow_le_pow_left₀ (zero_le_one.trans hr) hv 2
    rw [Real.sq_sqrt (zero_le_one.trans hx₁)] at hs
    exact_mod_cast hs
  constructor
  · rw [prop15Cutoff_fifthPower_eq_square _ (pow_pos hv₀ _), pow_right_comm]
    exact Nat.pow_le_pow_left hsquare _
  · have hvBound : (v : ℝ) ≤ 2 * r :=
      (Nat.ceil_lt_add_one (zero_le_one.trans hr)).le.trans (by linarith only [hr])
    have hlog := Real.log_le_log (Nat.cast_pos.mpr hv₀) hvBound
    rw [Real.log_mul (by norm_num only) (zero_lt_one.trans_le hr).ne'] at hlog
    change Real.log (((v ^ s) ^ 5 : ℕ) : ℝ) ≤ _
    rw [Nat.cast_pow, Nat.cast_pow, Real.log_pow, Real.log_pow]
    dsimp only [r] at hlog
    rw [Real.log_sqrt (Nat.cast_nonneg x)] at hlog
    have hlog' : Real.log (v : ℝ) ≤ Real.log (x : ℝ) / 2 + Real.log 2 :=
      hlog.trans_eq (add_comm _ _)
    have h :=
      mul_le_mul_of_nonneg_left hlog'
        (mul_nonneg (by norm_num only : (0 : ℝ) ≤ 5) (Nat.cast_nonneg s))
    simpa only [Nat.cast_ofNat, mul_assoc] using h

/-- The rounded fifth-power scale includes the full fixed-factor family
in the Proposition 1.5 divisor set. This gives the binomial lower bound
before applying the second-stage exceptional-modulus exclusions. -/
theorem choose_le_fixed_factor_sieve {L x : ℕ} (hx : 0 < x) (hsq : Squarefree L)
    (hbound : ∀ p ∈ L.primeFactors, p ≤ x) (s : ℕ) :
    let u := ⌈Real.sqrt (x : ℝ)⌉₊ ^ s
    L.primeFactors.card.choose s ≤
      (restrictedDivisors L (reliableProp15DivisorCutoff (u ^ 5))).card := by
  dsimp only
  refine (choose_le_seed_power_count hsq hbound).trans (Finset.card_le_card ?_)
  intro d hd
  obtain ⟨hdL, hdx⟩ := (mem_restrictedDivisors hsq.ne_zero).mp hd
  exact (mem_restrictedDivisors hsq.ne_zero).mpr ⟨hdL, hdx.trans (fixed_factor_sieve_scale hx s).1⟩

/-- Remove one seed prime for each exceptional modulus that can occur in
the second-stage progression. The remaining fixed-factor family retains
the binomial lower bound with the reduced factor count. At most `q + 1`
additional divisors are lost by requiring a divisor greater than `q`. -/
theorem choose_le_exceptional_free_sieve {L x : ℕ} (hx : 0 < x) (hsq : Squarefree L)
    (hbound : ∀ p ∈ L.primeFactors, p ≤ x) (E : Finset ℕ) (m q s : ℕ) (hLm : Nat.Coprime L m)
    (hE : ∀ e ∈ E, 1 < e) (hEm : ∀ e ∈ E, ¬e ∣ m) :
    let u := ⌈Real.sqrt (x : ℝ)⌉₊ ^ s
    let D :=
      largeRestrictedDivisors (exceptionalFreePartForModulus L E m)
        (reliableProp15DivisorCutoff (u ^ 5)) q
    (L.primeFactors.card - E.card).choose s ≤ D.card + (q + 1) ∧
      ∀ d ∈ D, d ∣ L ∧ Nat.Coprime d m ∧ ∀ e ∈ E, ¬e ∣ d * m := by
  dsimp only
  let F := exceptionalFreePartForModulus L E m
  let Q := selectedExceptionalPrimeFactorsForModulus L E m
  have hF := exceptionalFreePartForModulus_properties L E m hsq.ne_zero hsq
  have hQ := selectedExceptionalFactors_card_le L E m
  have hQsubset := (selectedExceptionalFactors_properties L E m hsq.ne_zero).1
  have hcard : L.primeFactors.card - E.card ≤ F.primeFactors.card := by
    rw [hF.2.1, Finset.card_sdiff_of_subset hQsubset]
    exact Nat.sub_le_sub_left hQ _
  have hpF (p : ℕ) (hp : p ∈ F.primeFactors) : p ≤ x := by
    rw [hF.2.1] at hp
    exact hbound p (Finset.mem_sdiff.mp hp).1
  constructor
  · exact
      (Nat.choose_le_choose s hcard).trans
        ((choose_le_fixed_factor_sieve hx hF.1 hpF s).trans
          (Nat.sub_le_iff_le_add.mp (restrictedDivisors_card_sub_threshold_le_large F _ q)))
  · intro d hd
    have hdF := ((mem_largeRestrictedDivisors hF.1.ne_zero).mp hd).1
    have hdL := dvd_trans hdF hF.2.2.1
    exact
      ⟨hdL, Nat.Coprime.coprime_dvd_left hdL hLm,
        exceptionalFreePartForModulus_divisors_avoid L E m hsq.ne_zero hsq hE hEm hLm d hdF⟩

/-- A parameter congruent to two modulo four is even by reduction modulo two.
This excludes an odd endpoint and forces the coprime seed to be odd. -/
private theorem even_of_two_mod_four {k : ℕ} (hk : k % 4 = 2) : 2 ∣ k := by
  apply Nat.dvd_of_mod_eq_zero
  rw [← Nat.mod_mod_of_dvd k (by decide : 2 ∣ 4), hk]

/-- Parity forces a strict product bound at the endpoint of the second-stage ranges. -/
private theorem prime_pair_cutoff {d k u : ℕ} (hd : Odd d) (hk : k % 4 = 2) (hdle : d ≤ u ^ 2)
    (hkle : k ≤ u ^ 3) : d * k + 1 ≤ u ^ 5 := by
  have hkpos : 0 < k :=
    Nat.pos_of_ne_zero
      (fun h ↦ by
        subst k; contradiction)
  rw [show 5 = 2 + 3 by decide, pow_add]
  apply Nat.succ_le_of_lt
  by_cases he : Even u
  · have hne : d ≠ u ^ 2 := fun h ↦
      (Nat.not_even_iff_odd.mpr hd) (h ▸ he.pow_of_ne_zero (by decide))
    exact
      (Nat.mul_lt_mul_of_pos_right (lt_of_le_of_ne hdle hne) hkpos).trans_le
        (Nat.mul_le_mul_left _ hkle)
  · have ho : Odd (u ^ 3) := (Nat.not_even_iff_odd.mp he).pow
    have hne : k ≠ u ^ 3 := by
      intro h
      exact
        Nat.not_even_iff_odd.mpr (h ▸ ho : Odd k) (even_iff_two_dvd.mpr (even_of_two_mod_four hk))
    have hdpos := Nat.pos_of_ne_zero (fun h ↦ Nat.not_odd_zero (h ▸ hd : Odd (0 : ℕ)))
    exact
      (Nat.mul_lt_mul_of_pos_left (lt_of_le_of_ne hkle hne) hdpos).trans_le
        (Nat.mul_le_mul_right _ hdle)

/-- For an odd seed modulus, count only prime pairs on its divisors in (q,u²].
If their total exceeds the threshold over eligible multipliers, a single coprime
multiplier realizes the second-stage prime data at scale u. -/
theorem second_stage_of_large_divisor_pairs {L : ℕ} (u q T : ℕ) (K : Finset ℕ)
    (hK : K ⊆ (positiveCoprimeParameters L (u ^ 3)).filter (fun k ↦ k % 4 = 2))
    (h :
      K.card * T <
        ∑ d ∈ largeRestrictedDivisors L (u ^ 2) q,
          (K.filter (fun k ↦ Nat.Prime (d * k + 1))).card) :
    ∃ k ∈ positiveCoprimeParameters L (u ^ 3),
      ∃ P : Finset ℕ,
        T < P.card ∧
          ∀ p ∈ P,
            Nat.Prime p ∧
              p ≤ u ^ 5 ∧ p % 4 = 3 ∧ ∃ d, d ∣ L ∧ q < d ∧ d ≤ u ^ 2 ∧ p = d * k + 1 := by
  let D := largeRestrictedDivisors L (u ^ 2) q
  have hne : K.Nonempty := by
    by_contra! he
    simp only [he, Finset.filter_empty, Finset.card_empty, zero_mul, Finset.sum_const_zero,
      lt_self_iff_false] at h
  obtain ⟨k₀, hk₀⟩ := hne
  obtain ⟨hcop, hmod⟩ := Finset.mem_filter.mp (hK hk₀)
  have htwo : 2 ∣ k₀ := even_of_two_mod_four hmod
  have hL :=
    Nat.coprime_two_left.mp ((mem_positiveCoprimeParameters.mp hcop).2.2.coprime_dvd_left htwo)
  have hL₀ : L ≠ 0 := fun he ↦ Nat.not_odd_zero (he ▸ hL : Odd (0 : ℕ))
  have hmem (d : ℕ) (hd : d ∈ D) := (mem_largeRestrictedDivisors hL₀).mp hd
  have ho (d : ℕ) (hd : d ∈ D) : Odd d :=
    Nat.coprime_two_right.mp (hL.coprime_two_right.coprime_dvd_left (hmem d hd).1)
  obtain ⟨k, hk, P, hP, hp⟩ :=
    exists_primes_of_selected_parameters D K L u T ho hK
      (by
        apply h.trans_le (Finset.sum_le_sum ?_)
        intro d hd
        apply Finset.card_le_card
        intro k hk
        obtain ⟨hkK, hp⟩ := Finset.mem_filter.mp hk
        obtain ⟨hkop, hmod⟩ := Finset.mem_filter.mp (hK hkK)
        exact
          Finset.mem_filter.mpr
            ⟨hkK, hp,
              prime_pair_cutoff (ho d hd) hmod (hmem d hd).2.1
                (mem_positiveCoprimeParameters.mp hkop).2.1⟩)
  refine ⟨k, hk, P, hP, fun p hpp ↦ ?_⟩
  obtain ⟨hpr, hle, hmod, d, hd, he⟩ := hp p hpp
  exact ⟨hpr, hle, hmod, d, (hmem d hd).1, (hmem d hd).2.2, (hmem d hd).2.1, he⟩

/-- Apply the modulus-four sieve to the rounded fixed-factor scale. A
binomial count exceeding `16 * T * log (u^5) + q + 1` yields more than
`T` primes at one quotient coprime to the original seed modulus.
The theta input is required only on nonexceptional divisors above `q`. -/
theorem fixed_factor_second_stage_primes {L x : ℕ} (hx : 0 < x) (hsq : Squarefree L)
    (hbound : ∀ p ∈ L.primeFactors, p ≤ x) (hL4 : Nat.Coprime L 4) (E : Finset ℕ) (q s T : ℕ)
    (hE : ∀ e ∈ E, 1 < e) (hE4 : ∀ e ∈ E, ¬e ∣ 4)
    (hrec : (∑ r ∈ L.primeFactors, (r : ℝ)⁻¹) ≤ (1 / 60 : ℝ)) :
    let u := ⌈Real.sqrt (x : ℝ)⌉₊ ^ s
    2 ^ 56 ≤ u →
      x ≤ u →
      (∀ d : ℕ,
        d ∣ L →
          q < d →
          d ≤ u ^ 2 →
          (∀ e ∈ E, ¬e ∣ d * 4) →
          ∀ hd4 : Nat.Coprime d 4,
            ((d * u ^ 3 : ℕ) : ℝ) / (2 * ((d * 4).totient : ℝ)) ≤
              thetaInProgressionReal ((d * u ^ 3 : ℕ) : ℝ) (d * 4)
                (progressionCoprimeResidue d 4 3 hd4)) →
      16 * (T : ℝ) * Real.log ((u ^ 5 : ℕ) : ℝ) + (q + 1 : ℝ) <
        (((L.primeFactors.card - E.card).choose s : ℕ) : ℝ) →
      ∃ k ∈ positiveCoprimeParameters L (u ^ 3),
        ∃ P : Finset ℕ,
          T < P.card ∧
            ∀ p ∈ P,
              Nat.Prime p ∧
                p ≤ u ^ 5 ∧ p % 4 = 3 ∧ ∃ d, d ∣ L ∧ q < d ∧ d ≤ u ^ 2 ∧ p = d * k + 1 := by
  dsimp only
  let u := ⌈Real.sqrt (x : ℝ)⌉₊ ^ s
  let F := exceptionalFreePartForModulus L E 4
  let D := largeRestrictedDivisors F (reliableProp15DivisorCutoff (u ^ 5)) q
  intro hu hxu htheta hmargin
  have hu₀ : 0 < u := lt_of_lt_of_le (by norm_num only : 0 < (2 : ℕ) ^ 56) hu
  have hF := (exceptionalFreePartForModulus_properties L E 4 hsq.ne_zero hsq).1
  have hdata := choose_le_exceptional_free_sieve hx hsq hbound E 4 q s hL4 hE hE4
  have hmem (d : ℕ) (hd : d ∈ D) := (mem_largeRestrictedDivisors hF.ne_zero).mp hd
  have hpos (d : ℕ) (hd : d ∈ D) := Nat.zero_le q |>.trans_lt (hmem d hd).2.2
  have hcut (d : ℕ) (hd : d ∈ D) : d ≤ u ^ 2 :=
    (hmem d hd).2.1.trans_eq (prop15Cutoff_fifthPower_eq_square u hu₀)
  have hcountR :
    (((L.primeFactors.card - E.card).choose s : ℕ) : ℝ) ≤ (D.card : ℝ) + (q + 1 : ℝ) := by
    exact_mod_cast hdata.1
  have hcount : 16 * (T : ℝ) * Real.log ((u ^ 5 : ℕ) : ℝ) < D.card :=
    lt_of_add_lt_add_right (hmargin.trans_le hcountR)
  obtain ⟨k, hk, P, hP, hp⟩ :=
    exists_primes_of_shifted_average D hu (Nat.pos_of_ne_zero hsq.ne_zero) hL4
      (fun r h => (hbound r h).trans hxu) hrec
      (fun d hd => ⟨hpos d hd, (hdata.2 d hd).1, hcut d hd⟩)
      (fun d hd hd4 => htheta d (hdata.2 d hd).1 (hmem d hd).2.2 (hcut d hd) (hdata.2 d hd).2.2 hd4)
      hcount
  refine ⟨k, hk, P, hP, fun p h => ?_⟩
  obtain ⟨hprime, hle, hres, d, hd, heq⟩ := hp p h
  exact ⟨hprime, hle, hres, d, (hdata.2 d hd).1, (hmem d hd).2.2, hcut d hd, heq⟩

/-- Exponential bounds for the remaining factor count `M` and chosen size
`s` imply an exponential binomial lower bound. The gap between their
exponents pays for the factor of two in the elementary binomial estimate. -/
theorem exp_le_choose_of_exponent_gap {M s : ℕ} (hs : 0 < s) (hsize : 2 * s ≤ M) {a b c : ℝ}
    (hM : Real.exp a ≤ (M : ℝ)) (hsb : (s : ℝ) ≤ Real.exp b) (hgap : c + b + Real.log 2 ≤ a) :
    Real.exp (c * (s : ℝ)) ≤ (M.choose s : ℝ) := by
  let P := Finset.range M
  have hratio : ((M : ℝ) / (2 * (s : ℝ))) ^ s ≤ (M.choose s : ℝ) := by
    have h :=
      NumberTheory.PrimeProducts.fixedProducts_binomial_ratio_lower P s hs
        (by simpa only [P, Finset.card_range] using hsize)
    exact
      (by simpa only [P, Finset.card_range] using h :
            ((M : ℝ) / (2 * (s : ℝ))) ^ s ≤ (((M + 1 - s : ℕ) : ℝ) ^ s) / (s.factorial : ℝ)).trans
        (Nat.pow_le_choose (α := ℝ) s M)
  have hs₀ : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hden : 0 < 2 * (s : ℝ) := mul_pos (by norm_num only) hs₀
  have hbase : Real.exp c ≤ (M : ℝ) / (2 * (s : ℝ)) := by
    apply (le_div_iff₀ hden).mpr
    calc
      Real.exp c * (2 * (s : ℝ)) ≤ Real.exp c * (2 * Real.exp b) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsb (by norm_num only))
          (Real.exp_pos c).le
      _ = Real.exp (c + b + Real.log 2) := by
        rw [Real.exp_add, Real.exp_add, Real.exp_log (by norm_num only : (0 : ℝ) < 2)]
        ring
      _ ≤ _ := (Real.exp_le_exp.mpr hgap).trans hM
  rw [mul_comm c, Real.exp_natCast_mul]
  exact (pow_le_pow_left₀ (Real.exp_pos c).le hbase s).trans hratio

/-- When the squared logarithm fits the exponent gap at a fixed scale,
use the factor-count bounds to lower-bound the number of choices. -/
theorem choose_at_primorial_scale {a b c : ℝ} (hc : 0 ≤ c) {z : ℕ} (hz : 1 ≤ Real.log z)
    (hsq : Real.log z ^ 2 ≤ (a - (c + b)) * (z : ℝ)) :
    let w := (z : ℝ) / Real.log z
    ∀ M s : ℕ,
      0 < s →
        Real.exp (a * w) ≤ M →
        (s : ℝ) ≤ Real.exp (b * w) → Real.exp (c * w * (s : ℝ)) ≤ (M.choose s : ℝ) := by
  let δ := a - (c + b)
  dsimp only
  intro M s hs hM hsb
  have hL : 0 < Real.log z := zero_lt_one.trans_le hz
  have hδw : 1 ≤ δ * ((z : ℝ) / Real.log z) := by
    rw [← mul_div_assoc]
    exact
      (le_div_iff₀ hL).mpr
        (by
          rw [one_mul]
          exact (le_self_pow₀ hz (by decide : 2 ≠ 0)).trans hsq)
  have hlog₂ : Real.log 2 ≤ 1 := by
    simpa only [show (2 : ℝ) - 1 = 1 by norm_num only] using
      Real.log_le_sub_one_of_pos (by norm_num only : (0 : ℝ) < 2)
  have he :
    c * ((z : ℝ) / Real.log z) + b * ((z : ℝ) / Real.log z) + Real.log 2 ≤
      a * ((z : ℝ) / Real.log z) := by
    dsimp only [δ] at hδw
    linarith only [hδw, hlog₂]
  have hcw := mul_nonneg hc (div_nonneg (Nat.cast_nonneg z) hL.le)
  have he' : b * ((z : ℝ) / Real.log z) + Real.log 2 ≤ a * ((z : ℝ) / Real.log z) := by
    linarith only [he, hcw]
  have hsize : 2 * s ≤ M := by
    have h : (2 : ℝ) * (s : ℝ) ≤ (M : ℝ) :=
      calc
        _ ≤ 2 * Real.exp (b * ((z : ℝ) / Real.log z)) :=
          mul_le_mul_of_nonneg_left hsb (by norm_num only)
        _ = Real.exp (b * ((z : ℝ) / Real.log z) + Real.log 2) := by
          rw [Real.exp_add, Real.exp_log (by norm_num only : (0 : ℝ) < 2), mul_comm]
        _ ≤ _ := (Real.exp_le_exp.mpr he').trans hM
    exact_mod_cast h
  exact exp_le_choose_of_exponent_gap hs hsize hM hsb he

/-- On the primorial scale `w = z / log z`, a fixed positive gap
between the exponent for the available factors and that for the chosen
size yields a binomial lower bound with any strictly smaller positive gap. -/
theorem eventually_choose_at_primorial_scale {a b c : ℝ} (hc : 0 ≤ c) (hgap : c + b < a) :
    ∀ᶠ z : ℕ in Filter.atTop,
      let w := (z : ℝ) / Real.log z
      ∀ M s : ℕ,
        0 < s →
          Real.exp (a * w) ≤ M →
          (s : ℝ) ≤ Real.exp (b * w) → Real.exp (c * w * (s : ℝ)) ≤ (M.choose s : ℝ) := by
  let δ := a - (c + b)
  have hδ : 0 < δ := sub_pos.mpr hgap
  have hlog :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (Filter.eventually_ge_atTop (1 : ℝ))
  filter_upwards [hlog, eventually_log_sq_le hδ] with z hz hsq
  exact choose_at_primorial_scale hc hz hsq

/-- At a fixed scale, the squared-log budget and linear-exponential bound
let the fixed-factor binomial count absorb the two second-stage losses. -/
theorem fixed_factor_sieve_margin_at {a b B : ℝ} (hB : 0 ≤ B) {z : ℕ} (hz : 1 ≤ z)
    (hL : 1 ≤ Real.log z) (h50 : 50 < Real.exp (z : ℝ)) (hc : 0 ≤ (a - b) / 2)
    (hsq : Real.log z ^ 2 ≤ ((a - b) / 2 / (B + 2)) * (z : ℝ))
    (hgapSq : Real.log z ^ 2 ≤ (a - ((a - b) / 2 + b)) * (z : ℝ))
    (hgrowth : (z : ℝ) * Real.exp (b * (z / Real.log z)) ≤ Real.exp (z : ℝ)) :
    let w := (z : ℝ) / Real.log z
    ∀ M s T q : ℕ,
      z ≤ s →
        Real.exp (a * w) ≤ M →
        (s : ℝ) ≤ Real.exp (b * w) →
        (T : ℝ) ≤ Real.exp (B * s) →
        (q : ℝ) ≤ Real.exp (B * s) →
        ∀ ℓ : ℝ, ℓ ≤ 3 * (s : ℝ) * z → 16 * (T : ℝ) * ℓ + (q + 1 : ℝ) < (M.choose s : ℝ) := by
  let c := (a - b) / 2
  have hchoose := choose_at_primorial_scale hc hL hgapSq
  dsimp only at hchoose ⊢
  intro M s T q hzs hM hsb hT hq ℓ hℓ
  have hzR : 0 ≤ (z : ℝ) := Nat.cast_nonneg z
  have hlogPos : 0 < Real.log z := zero_lt_one.trans_le hL
  have hcW : B + 2 ≤ c * ((z : ℝ) / Real.log z) := by
    rw [← mul_div_assoc]
    apply (le_div_iff₀ hlogPos).mpr
    have hh := (le_self_pow₀ hL (by decide : 2 ≠ 0)).trans hsq
    rw [div_mul_eq_mul_div] at hh
    exact (mul_comm _ _).le.trans ((le_div_iff₀ (show 0 < B + 2 by linarith only [hB])).mp hh)
  have hsz : (z : ℝ) ≤ s := by exact_mod_cast hzs
  have hscale : (B + 2) * (s : ℝ) ≤ c * ((z : ℝ) / Real.log z) * (s : ℝ) :=
    mul_le_mul_of_nonneg_right hcW (Nat.cast_nonneg s)
  have hlogBound : ℓ ≤ 3 * Real.exp (s : ℝ) := by
    apply hℓ.trans
    rw [mul_assoc, mul_comm (s : ℝ) (z : ℝ)]
    exact
      mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left hsb hzR).trans (hgrowth.trans (Real.exp_le_exp.mpr hsz)))
        (by norm_num only)
  have hsR : 0 ≤ (s : ℝ) := Nat.cast_nonneg s
  have hbase : Real.exp (B * (s : ℝ)) ≤ Real.exp ((B + 1) * (s : ℝ)) :=
    Real.exp_le_exp.mpr (by nlinarith only [hsR])
  have hone : 1 ≤ Real.exp ((B + 1) * (s : ℝ)) :=
    Real.one_le_exp (mul_nonneg (by linarith only [hB]) hsR)
  have hterm : (T : ℝ) * ℓ ≤ 3 * Real.exp ((B + 1) * (s : ℝ)) := by
    rw [add_mul, one_mul, Real.exp_add]
    calc
      _ ≤ Real.exp (B * (s : ℝ)) * (3 * Real.exp (s : ℝ)) :=
        (mul_le_mul_of_nonneg_left hlogBound (Nat.cast_nonneg T)).trans
          (mul_le_mul_of_nonneg_right hT (mul_nonneg (by norm_num only) (Real.exp_pos _).le))
      _ = _ := by ring
  calc
    _ ≤ 50 * Real.exp ((B + 1) * (s : ℝ)) := by linarith only [hterm, hq.trans hbase, hone]
    _ < Real.exp ((B + 2) * (s : ℝ)) := by
      calc
        _ < Real.exp (s : ℝ) * Real.exp ((B + 1) * (s : ℝ)) :=
          mul_lt_mul_of_pos_right (h50.trans_le (Real.exp_le_exp.mpr hsz)) (Real.exp_pos _)
        _ = _ := by
          rw [← Real.exp_add]; congr 1; ring
    _ ≤ _ :=
      (Real.exp_le_exp.mpr hscale).trans
        (hchoose M s (Nat.zero_lt_one.trans_le (hz.trans hzs)) hM hsb)

/-- The fixed-factor binomial bound absorbs the second-stage sieve losses
when the target prime count and small-divisor cutoff are both at most
`exp (B*s)`, the logarithmic prime cutoff is at most `3*s*z`, and `s`
grows at least linearly in `z`. A positive gap in the factor-count
exponents leaves enough room for all these losses. -/
theorem eventually_fixed_factor_sieve_margin {a b B : ℝ} (hgap : b < a) (hB : 0 ≤ B) :
    ∀ᶠ z : ℕ in Filter.atTop,
      let w := (z : ℝ) / Real.log z
      ∀ M s T q : ℕ,
        z ≤ s →
          Real.exp (a * w) ≤ M →
          (s : ℝ) ≤ Real.exp (b * w) →
          (T : ℝ) ≤ Real.exp (B * s) →
          (q : ℝ) ≤ Real.exp (B * s) →
          ∀ ℓ : ℝ, ℓ ≤ 3 * (s : ℝ) * z → 16 * (T : ℝ) * ℓ + (q + 1 : ℝ) < (M.choose s : ℝ) := by
  let c := (a - b) / 2
  have hc : 0 < c := half_pos (sub_pos.mpr hgap)
  have hδ : 0 < c / (B + 2) := div_pos hc (by linarith only [hB])
  have hlog :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (Filter.eventually_ge_atTop (1 : ℝ))
  have hexp :=
    (Real.tendsto_exp_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (Filter.eventually_gt_atTop (50 : ℝ))
  filter_upwards [eventually_linear_exp_le (b := b) (ε := 1) (by norm_num only),
    eventually_log_sq_le hδ, hlog, hexp, Filter.eventually_ge_atTop (1 : ℕ)] with z hgrowth hsq hL
    h50 hz
  have hgapSq :=
    hsq.trans
      (mul_le_mul_of_nonneg_right
        (show c / (B + 2) ≤ a - (c + b)
          by
          apply (div_le_iff₀ (by linarith only [hB] : 0 < B + 2)).mpr
          dsimp only [c] at hc ⊢
          nlinarith only [hc.le, hB, mul_nonneg hc.le hB])
        (Nat.cast_nonneg z))
  exact
    fixed_factor_sieve_margin_at hB hz hL h50 hc.le hsq hgapSq
      (by simpa only [one_mul] using hgrowth)

/-- For any natural shift D, the factor 2D+3 used to bound the shifted floor
is positive by nonnegativity of the cast and positivity of three. -/
private theorem shiftScalePos (D : ℕ) : 0 < 2 * (D : ℝ) + 3 := by
  exact add_pos_of_nonneg_of_pos (mul_nonneg zero_le_two (Nat.cast_nonneg D)) (by norm_num only)

/-- The squared-logarithm bound makes the exponent gap large enough to
retain the lower bound on factor count after discarding at most `D` factors. -/
theorem seed_factors_after_loss_at {a A : ℝ} (ha : 0 ≤ a) (D : ℕ) {z : ℕ} (hz : 1 ≤ Real.log z)
    (hsq : Real.log z ^ 2 ≤ ((A - a) / (2 * (D : ℝ) + 3)) * (z : ℝ)) :
    let w := (z : ℝ) / Real.log z
    let t := ⌊Real.exp (A * w)⌋₊
    ∀ M : ℕ, t ≤ 2 * M → Real.exp (a * w) ≤ ((M - D : ℕ) : ℝ) := by
  let K : ℝ := 2 * (D : ℝ) + 3
  have hK : 0 < K := shiftScalePos D
  dsimp only
  intro M hM
  let w := (z : ℝ) / Real.log z
  have hzpos : 0 < Real.log z := zero_lt_one.trans_le hz
  have hw : 0 ≤ w := div_nonneg (Nat.cast_nonneg z) hzpos.le
  have hW : K ≤ (A - a) * w := by
    dsimp only [w]
    rw [← mul_div_assoc]
    apply (le_div_iff₀ hzpos).mpr
    have hh := (le_self_pow₀ hz (by decide : 2 ≠ 0)).trans hsq
    rw [div_mul_eq_mul_div] at hh
    exact (mul_comm _ _).le.trans ((le_div_iff₀ hK).mp hh)
  have hKexp : K ≤ Real.exp ((A - a) * w) :=
    hW.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  have haexp : 1 ≤ Real.exp (a * w) := Real.one_le_exp (mul_nonneg ha hw)
  have hgreat : K * Real.exp (a * w) ≤ Real.exp (A * w) := by
    refine (mul_le_mul_of_nonneg_right hKexp (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add, ← add_mul, sub_add_cancel]
  have hfloor := Nat.lt_floor_add_one (Real.exp (A * w))
  have hMreal : (⌊Real.exp (A * w)⌋₊ : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast hM
  have hlinear : 2 * Real.exp (a * w) + 2 * (D : ℝ) + 1 ≤ K * Real.exp (a * w) := by
    have hmul :=
      mul_le_mul_of_nonneg_left haexp
        (add_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg D)) zero_le_one)
    dsimp only [K]
    nlinarith only [hmul, haexp]
  have hMD : Real.exp (a * w) + (D : ℝ) ≤ M := by linarith only [hlinear, hgreat, hfloor, hMreal]
  have hD : D ≤ M := by exact_mod_cast (le_add_of_nonneg_left (Real.exp_pos (a * w)).le).trans hMD
  rw [Nat.cast_sub hD]
  exact le_sub_iff_add_le.mpr hMD

/-- The floor of the seed target, passing to half its primes, and removing
at most `D` exceptional prime factors still leave the exponential factor
count at any strictly smaller nonnegative exponent. -/
theorem eventually_seed_factors_after_loss {a A : ℝ} (ha : 0 ≤ a) (hgap : a < A) (D : ℕ) :
    ∀ᶠ z : ℕ in Filter.atTop,
      let w := (z : ℝ) / Real.log z
      let t := ⌊Real.exp (A * w)⌋₊
      ∀ M : ℕ, t ≤ 2 * M → Real.exp (a * w) ≤ ((M - D : ℕ) : ℝ) := by
  let K : ℝ := 2 * (D : ℝ) + 3
  have hK : 0 < K := shiftScalePos D
  have hδ : 0 < (A - a) / K := div_pos (sub_pos.mpr hgap) hK
  have hlog :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (Filter.eventually_ge_atTop (1 : ℝ))
  filter_upwards [hlog, eventually_log_sq_le hδ] with z hz hsq
  exact seed_factors_after_loss_at ha D hz hsq

/-- If the squared logarithm is at most `b*z` and `z ≥ 2`, exponentiation
and rounding down preserve the lower bound `z`. -/
theorem floor_exp_scale_ge_at {b : ℝ} {z : ℕ} (hz : 2 ≤ z) (hsq : Real.log z ^ 2 ≤ b * (z : ℝ)) :
    z ≤ ⌊Real.exp (b * (z / Real.log z))⌋₊ := by
  have hz₁ : (1 : ℝ) < z := by exact_mod_cast (Nat.one_lt_two.trans_le hz)
  have hlog := Real.log_pos hz₁
  apply (Nat.le_floor_iff (Real.exp_pos _).le).mpr
  conv_lhs => rw [← Real.exp_log (zero_lt_one.trans hz₁)]
  rw [← mul_div_assoc]
  apply Real.exp_le_exp.mpr
  apply (le_div_iff₀ hlog).mpr
  exact (pow_two (Real.log z)).symm.le.trans hsq

/-- At a positive exponent, the integer part of `exp (b*z/log z)`
eventually exceeds the input `z`. This allows fixed-factor selection
with the rounded exponential size in the second-stage margin. -/
theorem eventually_floor_exp_scale_ge {b : ℝ} (hb : 0 < b) :
    ∀ᶠ z : ℕ in Filter.atTop, z ≤ ⌊Real.exp (b * (z / Real.log z))⌋₊ := by
  filter_upwards [eventually_log_sq_le hb, Filter.eventually_ge_atTop (2 : ℕ)] with z hsq hz
  exact floor_exp_scale_ge_at hz hsq

/-- At every fixed positive exponential seed rate, the rounded factor count
eventually dominates the square of the primorial scale. -/
theorem eventually_sq_le_seed_count {b : ℝ} (hb : 0 < b) :
    ∀ᶠ z : ℕ in Filter.atTop, (z : ℝ) ^ 2 ≤ (⌊Real.exp (b * (z / Real.log z))⌋₊ : ℕ) := by
  filter_upwards [eventually_floor_exp_scale_ge (half_pos hb)] with z hz
  have h := (Nat.cast_le (α := ℝ)).mpr hz
  have he := h.trans (Nat.floor_le (Real.exp_pos _).le)
  have hs := pow_le_pow_left₀ (Nat.cast_nonneg z) he 2
  rw [← Real.exp_natCast_mul, Nat.cast_ofNat,
    show (2 : ℝ) * (b / 2 * (z / Real.log z)) = b * (z / Real.log z) by ring] at hs
  exact_mod_cast (Nat.le_floor (show ((z ^ 2 : ℕ) : ℝ) ≤ _ by simpa only [Nat.cast_pow] using hs))

/-- At a rounded fifth-power cutoff, the displayed linear budget pays
for the ceiling of the square root and leaves a bound of `3*s*z`. -/
theorem seed_sieve_log_le {ρ : ℝ} (hρ : 0 ≤ ρ) {z : ℕ} (hz : 5 ≤ (3 - 5 * ρ / 2) * (z : ℝ))
    (s : ℕ) :
    let x := ⌊Real.exp (ρ * (z : ℝ))⌋₊
    let u := ⌈Real.sqrt (x : ℝ)⌉₊ ^ s
    Real.log ((u ^ 5 : ℕ) : ℝ) ≤ 3 * (s : ℝ) * z := by
  dsimp only
  let X := Real.exp (ρ * (z : ℝ))
  let x := ⌊X⌋₊
  have hX : 1 ≤ X := Real.one_le_exp (mul_nonneg hρ (Nat.cast_nonneg z))
  have hx : 0 < x :=
    (Nat.le_floor_iff (Real.exp_pos _).le).mpr (by simpa only [Nat.cast_one] using hX)
  have hlog := Real.log_le_log (Nat.cast_pos.mpr hx) (Nat.floor_le (Real.exp_pos _).le)
  have hlogX : Real.log X = ρ * (z : ℝ) := Real.log_exp _
  change Real.log (x : ℝ) ≤ Real.log X at hlog
  rw [hlogX] at hlog
  have htwo : Real.log 2 ≤ 1 := by
    simpa only [show (2 : ℝ) - 1 = 1 by norm_num only] using
      Real.log_le_sub_one_of_pos (by norm_num only : (0 : ℝ) < 2)
  have hh : 5 * (Real.log (x : ℝ) / 2 + Real.log 2) ≤ 3 * (z : ℝ) := by
    nlinarith only [hz, hlog, htwo]
  refine (fixed_factor_sieve_scale hx s).2.trans ?_
  calc
    _ = (s : ℝ) * (5 * (Real.log (x : ℝ) / 2 + Real.log 2)) := by ring
    _ ≤ (s : ℝ) * (3 * (z : ℝ)) := mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg s)
    _ = _ := by ring

/-- Any fixed exponential prime cutoff admits the rounded sieve estimate with an
extra factor exponential in the selection count, once that count exceeds the scale. -/
theorem seed_sieve_log_le_exp {ρ : ℝ} (hρ : 0 ≤ ρ) {z s : ℕ} (hz : 1 ≤ z)
    (hs : 5 * (ρ / 2 + 1) ≤ (s : ℝ)) :
    let x := ⌊Real.exp (ρ * (z : ℝ))⌋₊
    let u := ⌈Real.sqrt (x : ℝ)⌉₊ ^ s
    Real.log ((u ^ 5 : ℕ) : ℝ) ≤ Real.exp s * (3 * (s : ℝ) * z) := by
  let x := ⌊Real.exp (ρ * (z : ℝ))⌋₊
  have hX := Real.one_le_exp (mul_nonneg hρ (Nat.cast_nonneg z))
  have hx : 0 < x := Nat.le_floor (by simpa only [Nat.cast_one] using hX : ((1 : ℕ) : ℝ) ≤ _)
  have hlog := Real.log_le_log (Nat.cast_pos.mpr hx) (Nat.floor_le (Real.exp_pos _).le)
  rw [Real.log_exp] at hlog
  have htwo : Real.log 2 ≤ 1 := by
    simpa only [show (2 : ℝ) - 1 = 1 by norm_num only] using
      Real.log_le_sub_one_of_pos (by norm_num only : (0 : ℝ) < 2)
  have hz' : (1 : ℝ) ≤ z := Nat.one_le_cast.mpr hz
  have hsz := mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg z)
  have he := Real.add_one_le_exp (s : ℝ)
  have hbig :=
    mul_le_mul_of_nonneg_right
      (show (s : ℝ) ≤ 3 * Real.exp s by linarith only [he, Real.exp_pos (s : ℝ)])
      (Nat.cast_nonneg z)
  have hcoef : 5 * (Real.log x / 2 + Real.log 2) ≤ 3 * Real.exp s * z := by
    linarith only [hz', hsz, hbig, hlog, htwo]
  refine (fixed_factor_sieve_scale hx s).2.trans ?_
  nlinarith only [mul_le_mul_of_nonneg_left hcoef (Nat.cast_nonneg s)]

/-- A fixed bound on discarded factors preserves the binomial surplus for any strict
separation between the seed and selection rates at a fixed exponential prime cutoff. -/
theorem eventually_exceptional_sieve_margin {ρ A b B : ℝ} (hρ : 0 ≤ ρ) (hb : 0 < b) (hgap : b < A)
    (hB : 0 ≤ B) (D : ℕ) :
    ∀ᶠ z : ℕ in Filter.atTop,
      let w := (z : ℝ) / Real.log z
      let t := ⌊Real.exp (A * w)⌋₊
      let s := ⌊Real.exp (b * w)⌋₊
      let x := ⌊Real.exp (ρ * (z : ℝ))⌋₊
      let u := ⌈Real.sqrt (x : ℝ)⌉₊ ^ s
      ∀ M e T q : ℕ,
        t ≤ 2 * M →
          e ≤ D →
          (T : ℝ) ≤ Real.exp (B * s) →
          (q : ℝ) ≤ Real.exp (B * s) →
          16 * (T : ℝ) * Real.log ((u ^ 5 : ℕ) : ℝ) + (q + 1 : ℝ) < ((M - e).choose s : ℝ) := by
  obtain ⟨a, hba, ha⟩ := exists_between hgap
  filter_upwards [eventually_seed_factors_after_loss (hb.trans hba).le ha D,
    eventually_floor_exp_scale_ge hb,
    eventually_fixed_factor_sieve_margin hba (show 0 ≤ B + 2 by linarith only [hB]),
    Filter.eventually_ge_atTop (1 : ℕ),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (5 * (ρ / 2 + 1))] with z hm hs
    hmargin hz hzρ
  dsimp only at hm hmargin ⊢
  intro M e T q hM heD hT hq
  let s := ⌊Real.exp (b * ((z : ℝ) / Real.log z))⌋₊
  have hs' : (1 : ℝ) ≤ s := Nat.one_le_cast.mpr (hz.trans hs)
  have he := Real.add_one_le_exp (s : ℝ)
  have hceil := (Nat.ceil_lt_add_one (Real.exp_pos (s : ℝ)).le).le
  have hc : (⌈Real.exp (s : ℝ)⌉₊ : ℝ) ≤ Real.exp s * Real.exp s := by
    nlinarith only [hceil, he, hs',
      mul_nonneg (Real.exp_pos (s : ℝ)).le (show 0 ≤ Real.exp s - 2 by linarith only [he, hs'])]
  have hT' := mul_le_mul hT hc (Nat.cast_nonneg _) (Real.exp_pos _).le
  rw [← Real.exp_add, ← Real.exp_add] at hT'
  have hid : B * (s : ℝ) + (s + s) = (B + 2) * s := by ring
  rw [hid] at hT'
  have hq' :=
    hq.trans
      (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (show B ≤ B + 2 by linarith only) (Nat.cast_nonneg s)))
  have hMe := (hm M hM).trans (Nat.cast_le (α := ℝ) |>.mpr (Nat.sub_le_sub_left heD M))
  have h :=
    hmargin (M - e) s (T * ⌈Real.exp (s : ℝ)⌉₊) q hs hMe (Nat.floor_le (Real.exp_pos _).le)
      (by simpa only [Nat.cast_mul] using hT') hq' _ (le_refl _)
  rw [Nat.cast_mul] at h
  have hl := seed_sieve_log_le_exp hρ hz (hzρ.trans (Nat.cast_le.mpr hs))
  have hbase : 0 ≤ 3 * (s : ℝ) * z :=
    mul_nonneg (mul_nonneg (by norm_num only) (Nat.cast_nonneg s)) (Nat.cast_nonneg z)
  have hscale := hl.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil (Real.exp (s : ℝ))) hbase)
  exact
    lt_of_le_of_lt
      (by
        have hT₀ : 0 ≤ 16 * (T : ℝ) := mul_nonneg (by norm_num only) (Nat.cast_nonneg T)
        nlinarith only [mul_le_mul_of_nonneg_left hscale hT₀])
      h

/-- A strict gap between the seed and selection rates pays for the second-stage
binomial margin at every fixed nonnegative prime scale and target exponent. -/
theorem eventually_seed_sieve_margin {ρ A b B : ℝ} (hρ : 0 ≤ ρ) (hb : 0 < b) (hgap : b < A)
    (hB : 0 ≤ B) :
    ∀ᶠ z : ℕ in Filter.atTop,
      let w := (z : ℝ) / Real.log z
      let t := ⌊Real.exp (A * w)⌋₊
      let s := ⌊Real.exp (b * w)⌋₊
      let x := ⌊Real.exp (ρ * (z : ℝ))⌋₊
      let u := ⌈Real.sqrt (x : ℝ)⌉₊ ^ s
      ∀ M T q : ℕ,
        t ≤ 2 * M →
          (T : ℝ) ≤ Real.exp (B * s) →
          (q : ℝ) ≤ Real.exp (B * s) →
          16 * (T : ℝ) * Real.log ((u ^ 5 : ℕ) : ℝ) + (q + 1 : ℝ) < (M.choose s : ℝ) := by
  filter_upwards [eventually_exceptional_sieve_margin hρ hb hgap hB 0] with z hz
  dsimp only at hz ⊢
  intro M T q hM hT hq
  simpa only [Nat.sub_zero] using hz M 0 T q hM le_rfl hT hq

/-- At the eight-part seed scale the rounded sieve prime cutoff has
logarithm at most `3*s*z`. This is the cutoff estimate used to absorb
the second-stage counting loss. -/
theorem eighths_sieve_log_le {z : ℕ} (hz : 5 ≤ z) (s : ℕ) :
    let x := ⌊Real.exp ((3750 / 4999 + 1 / 100000) * (z : ℝ))⌋₊
    let u := ⌈Real.sqrt (x : ℝ)⌉₊ ^ s
    Real.log ((u ^ 5 : ℕ) : ℝ) ≤ 3 * (s : ℝ) * z := by
  apply seed_sieve_log_le (ρ := 3750 / 4999 + 1 / 100000) (by norm_num only) _ s
  have hzR : (5 : ℝ) ≤ z := by exact_mod_cast hz
  linarith only [hzR]

/-- At coefficient `2.08`, the residual entropy margin allows distinct
exponents for the seed size and the number of factors selected in stage two.
With these choices the sieve count dominates every fixed exponential budget
for the target prime count and the small-divisor cutoff. -/
theorem eventually_eighths_sieve_margin (D : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    ∀ᶠ z : ℕ in Filter.atTop,
      let w := (z : ℝ) / Real.log z
      let β := 1 + (1 - 4999 / 10000) * ((3 / 8) / (4999 / 10000) + 1 / 100000)
      let t := ⌊Real.exp ((β / (52 / 25) + 1 / 20000) * w)⌋₊
      let s := ⌊Real.exp ((β / (52 / 25) + 1 / 40000) * w)⌋₊
      let x := ⌊Real.exp ((3750 / 4999 + 1 / 100000) * (z : ℝ))⌋₊
      let u := ⌈Real.sqrt (x : ℝ)⌉₊ ^ s
      ∀ M e T q : ℕ,
        t ≤ 2 * M →
          e ≤ D →
          (T : ℝ) ≤ Real.exp (B * s) →
          (q : ℝ) ≤ Real.exp (B * s) →
          16 * (T : ℝ) * Real.log ((u ^ 5 : ℕ) : ℝ) + (q + 1 : ℝ) < ((M - e).choose s : ℝ) := by
  let β : ℝ := 1 + (1 - 4999 / 10000) * ((3 / 8) / (4999 / 10000) + 1 / 100000)
  exact
    eventually_exceptional_sieve_margin (ρ := 3750 / 4999 + 1 / 100000) (b :=
      β / (52 / 25) + 1 / 40000) (A := β / (52 / 25) + 1 / 20000) (by norm_num only)
      (by norm_num only [β]) (by linarith only) hB D

/-- At coefficient `2.31`, a gap between the seed and selection exponents
pays for any fixed number of excluded factors, and the remaining
binomial count absorbs the prime-target and small-divisor losses. -/
theorem eventually_third_sieve_margin (D : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    ∀ᶠ z : ℕ in Filter.atTop,
      let w := (z : ℝ) / Real.log z
      let β := 1 + (1 - 83 / 200) * ((1 / 3) / (83 / 200) + 1 / 100000)
      let t := ⌊Real.exp ((β / (231 / 100) + 1 / 40000) * w)⌋₊
      let s := ⌊Real.exp ((β / (231 / 100) + 1 / 80000) * w)⌋₊
      let x := ⌊Real.exp ((200 / 249 + 1 / 100000) * (z : ℝ))⌋₊
      let u := ⌈Real.sqrt (x : ℝ)⌉₊ ^ s
      ∀ M e T q : ℕ,
        t ≤ 2 * M →
          e ≤ D →
          (T : ℝ) ≤ Real.exp (B * s) →
          (q : ℝ) ≤ Real.exp (B * s) →
          16 * (T : ℝ) * Real.log ((u ^ 5 : ℕ) : ℝ) + (q + 1 : ℝ) < ((M - e).choose s : ℝ) := by
  let β : ℝ := 1 + (1 - 83 / 200) * ((1 / 3) / (83 / 200) + 1 / 100000)
  exact
    eventually_exceptional_sieve_margin (ρ := 200 / 249 + 1 / 100000) (b :=
      β / (231 / 100) + 1 / 80000) (A := β / (231 / 100) + 1 / 40000) (by norm_num only)
      (by norm_num only [β]) (by linarith only) hB D

/-- The cubic term of the exponential gives the squared-log budget used
by the seed rounding and the fixed-factor sieve at sufficiently large scales. -/
theorem eighths_log_sq_at {z : ℕ} (hz : 0 < z) (hl : 100000000 ≤ Real.log z) :
    Real.log z ^ 2 ≤ (1 / 10000000 : ℝ) * z := by
  have hTaylor :=
    Real.pow_div_factorial_le_exp (Real.log z) (zero_le_one.trans (le_trans (by norm_num only) hl))
      3
  norm_num only [Nat.factorial, Nat.cast_ofNat, Real.exp_log (Nat.cast_pos.mpr hz)] at hTaylor
  have h := mul_le_mul_of_nonneg_right hl (sq_nonneg (Real.log z))
  nlinarith only [h, hTaylor, sq_nonneg (Real.log z)]

/-- For `0 ≤ B ≤ 3` and `log z ≥ 10^8`, the fixed-factor count covers both
sieve losses at the three-eighths scales, with no exceptional factors removed. -/
theorem eighths_sieve_margin_at {B : ℝ} (hB : 0 ≤ B) (hB₃ : B ≤ 3) {z : ℕ} (hz : 5 ≤ z)
    (hl : 100000000 ≤ Real.log z) :
    let w := (z : ℝ) / Real.log z
    let β := 1 + (1 - 4999 / 10000) * ((3 / 8) / (4999 / 10000) + 1 / 100000)
    let t := ⌊Real.exp ((β / (52 / 25) + 1 / 20000) * w)⌋₊
    let s := ⌊Real.exp ((β / (52 / 25) + 1 / 40000) * w)⌋₊
    let x := ⌊Real.exp ((3750 / 4999 + 1 / 100000) * (z : ℝ))⌋₊
    let u := ⌈Real.sqrt (x : ℝ)⌉₊ ^ s
    ∀ M T q : ℕ,
      t ≤ 2 * M →
        (T : ℝ) ≤ Real.exp (B * s) →
        (q : ℝ) ≤ Real.exp (B * s) →
        16 * (T : ℝ) * Real.log ((u ^ 5 : ℕ) : ℝ) + (q + 1 : ℝ) < (M.choose s : ℝ) := by
  let β : ℝ := 1 + (1 - 4999 / 10000) * ((3 / 8) / (4999 / 10000) + 1 / 100000)
  let a := β / (52 / 25) + 1 / 25000
  let b := β / (52 / 25) + 1 / 40000
  let A := β / (52 / 25) + 1 / 20000
  have hz₁ : 1 ≤ z := (by decide : 1 ≤ 5).trans hz
  have hz₀ : 0 < z := Nat.zero_lt_one.trans_le hz₁
  have hnr : 0 ≤ (z : ℝ) := Nat.cast_nonneg z
  have hL : 1 ≤ Real.log z := (by norm_num only : (1 : ℝ) ≤ 100000000).trans hl
  have hsq := eighths_log_sq_at hz₀ hl
  have habs {r : ℝ} (hr : 1 / 10000000 ≤ r) := hsq.trans (mul_le_mul_of_nonneg_right hr hnr)
  have h50 : 50 < Real.exp (z : ℝ) := by
    have hlog := Real.log_le_sub_one_of_pos (Nat.cast_pos.mpr hz₀)
    have he := Real.add_one_le_exp (z : ℝ)
    linarith only [hl, hlog, he]
  have hbudget : (1 / 10000000 : ℝ) ≤ (a - b) / 2 / (B + 2) := by
    apply (le_div_iff₀ (show 0 < B + 2 by linarith only [hB])).mpr
    dsimp only [a, b]
    linarith only [hB₃]
  have hgrowth :=
    linear_exp_le_at (b := b) (ε := 1) (by norm_num only) hz₁
      (max_le hL
        (show b / (1 / 2) ≤ Real.log z by
          dsimp only [b, β]; linarith only [hl]))
      (habs (by norm_num only))
  have hsieve :=
    fixed_factor_sieve_margin_at hB hz₁ hL h50 (show 0 ≤ (a - b) / 2 by norm_num only [a, b, β])
      (habs hbudget) (habs (by norm_num only [a, b, β])) (by simpa only [one_mul] using hgrowth)
  have hseed :=
    seed_factors_after_loss_at (a := a) (A := A) (by norm_num only [a, β]) 0 hL
      (habs (by norm_num only [A, a, β, Nat.cast_zero]))
  have hs :=
    floor_exp_scale_ge_at ((by decide : 2 ≤ 5).trans hz)
      (habs (show 1 / 10000000 ≤ b by norm_num only [b, β]))
  dsimp only at hseed hsieve ⊢
  intro M T q hM hT hq
  exact
    hsieve M _ T q hs (by simpa only [Nat.sub_zero] using hseed M hM)
      (Nat.floor_le (Real.exp_pos _).le) hT hq _ (eighths_sieve_log_le hz _)

/-- A nonzero seed with at least `t / 2` prime factors, all above `60 * t` for
`t ≥ 2`, is coprime to four and exceeds two. Any prime factor supplies a divisor
of the Carmichael value large enough to give the lower bound three. Both
second-stage prime constructions use these three bounds. -/
private theorem seed_factor_bounds {L t : ℕ} (hL₀ : L ≠ 0) (ht : 2 ≤ t)
    (hhalf : t ≤ 2 * L.primeFactors.card) (hp : ∀ p ∈ L.primeFactors, 60 * t < p) :
    Nat.Coprime L 4 ∧ 2 < L ∧ 3 ≤ ArithmeticFunction.carmichael L := by
  have hlarge (p) (h : p ∈ L.primeFactors) : 4 < p :=
    lt_of_le_of_lt ((by decide : 4 ≤ 60 * 2).trans (Nat.mul_le_mul_left 60 ht)) (hp p h)
  have hL4 : Nat.Coprime L 4 := by
    by_contra hnot
    obtain ⟨p, hpp, hpL, hp4⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnot
    exact
      (hlarge p (Nat.mem_primeFactors.mpr ⟨hpp, hpL, hL₀⟩)).not_ge
        (Nat.le_of_dvd (by decide : 0 < 4) hp4)
  have hfac := Nat.pos_of_mul_pos_left (Nat.zero_lt_two.trans_le (ht.trans hhalf))
  obtain ⟨r, hr⟩ := Finset.card_pos.mp hfac
  obtain ⟨hrp, hrd, _⟩ := Nat.mem_primeFactors.mp hr
  have hrLarge := hlarge r hr
  have hpos := Nat.pos_of_ne_zero hL₀
  refine ⟨hL4, (by decide : 2 < 4).trans (hrLarge.trans_le (Nat.le_of_dvd hpos hrd)), ?_⟩
  have hd := ArithmeticFunction.carmichael_dvd hrd
  rw [ArithmeticFunction.carmichael_of_prime hrp] at hd
  have hlam :=
    Nat.pos_of_dvd_of_pos (ArithmeticFunction.carmichael_dvd_totient L) (Nat.totient_pos.mpr hpos)
  exact
    ((by decide : 3 ≤ 5 - 1).trans (Nat.sub_le_sub_right hrLarge 1)).trans (Nat.le_of_dvd hlam hd)

/-- Given a trimmed seed modulus, a theta bound at modulus four and a binomial count
margin yield second-stage primes for arbitrary seed and divisor counts. The same modulus
retains its concentration bound when passing to the common quotient. -/
theorem two_stage_primes_at {B R : ℝ} {x s t : ℕ} (hx₅₆ : 2 ^ 56 ≤ x) (hs₂ : 2 ≤ s) (ht₂ : 2 ≤ t)
    (hseed :
      ∃ L : ℕ,
        Squarefree L ∧
          t ≤ 2 * L.primeFactors.card ∧
          (∑ p ∈ L.primeFactors, (p : ℝ)⁻¹) ≤ (60 : ℝ)⁻¹ ∧
          (ArithmeticFunction.carmichael L : ℝ) * Real.log (L : ℝ) ≤ R ∧
          (∀ p ∈ L.primeFactors, 60 * t < p ∧ p ≤ x))
    (hfour :
      ∀ u : ℕ,
        x ≤ u →
          ∀ d a : ℕ,
            0 < d →
              d ≤ u ^ 2 →
              a.Coprime (d * 4) →
              ((d * u ^ 3 : ℕ) : ℝ) / (2 * ((d * 4).totient : ℝ)) ≤
                thetaInProgressionReal ((d * u ^ 3 : ℕ) : ℝ) (d * 4) a)
    (hmargin :
      let u := ⌈Real.sqrt (x : ℝ)⌉₊ ^ s
      ∀ M T q : ℕ,
        t ≤ 2 * M →
          (T : ℝ) ≤ Real.exp (B * s) →
          (q : ℝ) ≤ Real.exp (B * s) →
          16 * (T : ℝ) * Real.log ((u ^ 5 : ℕ) : ℝ) + (q + 1 : ℝ) < (M.choose s : ℝ)) :
    let u := ⌈Real.sqrt (x : ℝ)⌉₊ ^ s
    ∀ T q : ℕ,
      (T : ℝ) ≤ Real.exp (B * s) →
        (q : ℝ) ≤ Real.exp (B * s) →
        ∃ L,
          2 < L ∧
            3 ≤ ArithmeticFunction.carmichael L ∧
            (∀ p ∈ L.primeFactors, p ≤ x) ∧
            (ArithmeticFunction.carmichael L : ℝ) * Real.log (L : ℝ) ≤ R ∧
            ∃ k ∈ positiveCoprimeParameters L (u ^ 3),
              ∃ P : Finset ℕ,
                T < P.card ∧
                  ∀ p ∈ P,
                    Nat.Prime p ∧
                      p ≤ u ^ 5 ∧ p % 4 = 3 ∧ ∃ d, d ∣ L ∧ q < d ∧ d ≤ u ^ 2 ∧ p = d * k + 1 := by
  dsimp only at hmargin ⊢
  intro T q hT hq
  let v := ⌈Real.sqrt (x : ℝ)⌉₊
  let u := v ^ s
  have hx₀ : 0 < x := (by decide : 0 < (2 : ℕ) ^ 56).trans_le hx₅₆
  have hv : Real.sqrt (x : ℝ) ≤ (v : ℝ) := Nat.le_ceil _
  have hxsq : x ≤ v ^ 2 := by
    have h := pow_le_pow_left₀ (Real.sqrt_nonneg (x : ℝ)) hv 2
    rw [Real.sq_sqrt (Nat.cast_nonneg x)] at h
    exact_mod_cast h
  have hxu : x ≤ u :=
    hxsq.trans
      (Nat.pow_le_pow_right
        (Nat.pos_of_ne_zero
          (fun h => by
            rw [h] at hxsq; exact (not_le_of_gt hx₀) hxsq))
        hs₂)
  obtain ⟨L, hsq, hhalf, hrec, hconcentration, hp⟩ := hseed
  obtain ⟨hL4, hL, hlam⟩ := seed_factor_bounds hsq.ne_zero ht₂ hhalf (fun p h ↦ (hp p h).1)
  have hθu := hfour u hxu
  have hcount := hmargin L.primeFactors.card T q hhalf hT hq
  obtain ⟨k, hk, P, hP, hprimes⟩ :=
    fixed_factor_second_stage_primes hx₀ hsq (fun p h => (hp p h).2) hL4 ∅ q s T
      (fun _ h => False.elim (Finset.notMem_empty _ h))
      (fun _ h => False.elim (Finset.notMem_empty _ h))
      (by simpa only [Nat.cast_ofNat, one_div] using hrec) (hx₅₆.trans hxu) hxu
      (fun d _ hqd hdu _ hd4 =>
        hθu d _ ((Nat.zero_le q).trans_lt hqd) hdu
          (progressionCoprimeResidue_spec d 4 3 hd4 (by decide)).2.2)
      (by simpa only [Finset.card_empty, Nat.sub_zero] using hcount)
  exact ⟨L, hL, hlam, fun p h => (hp p h).2, hconcentration, k, hk, P, hP, hprimes⟩

/-- At a fixed scale, combine the modulus and concentration bounds with
the sieve margin and the modulus-four theta input. The same auxiliary
modulus controls the Carmichael function and supplies the resulting primes. -/
theorem eighths_two_stage_primes_at {ε B : ℝ} {z : ℕ}
    (hx₅₆ : 2 ^ 56 ≤ ⌊Real.exp ((3750 / 4999 + 1 / 100000) * (z : ℝ))⌋₊)
    (hs₂ :
      let w := (z : ℝ) / Real.log z
      let β := 1 + (1 - 4999 / 10000) * ((3 / 8) / (4999 / 10000) + 1 / 100000)
      let s := ⌊Real.exp ((β / (52 / 25) + 1 / 40000) * w)⌋₊
      2 ≤ s)
    (ht₂ :
      let w := (z : ℝ) / Real.log z
      let β := 1 + (1 - 4999 / 10000) * ((3 / 8) / (4999 / 10000) + 1 / 100000)
      let t := ⌊Real.exp ((β / (52 / 25) + 1 / 20000) * w)⌋₊
      2 ≤ t)
    (hseed :
      let w := (z : ℝ) / Real.log z
      let β := 1 + (1 - 4999 / 10000) * ((3 / 8) / (4999 / 10000) + 1 / 100000)
      let t := ⌊Real.exp ((β / (52 / 25) + 1 / 20000) * w)⌋₊
      let x := ⌊Real.exp ((3750 / 4999 + 1 / 100000) * (z : ℝ))⌋₊
      ∃ L : ℕ,
        Squarefree L ∧
          t ≤ 2 * L.primeFactors.card ∧
          (∑ p ∈ L.primeFactors, (p : ℝ)⁻¹) ≤ (60 : ℝ)⁻¹ ∧
          (ArithmeticFunction.carmichael L : ℝ) * Real.log (L : ℝ) ≤ Real.exp ((β + ε) * (z : ℝ)) ∧
          (∀ p ∈ L.primeFactors, 60 * t < p ∧ p ≤ x))
    (hfour :
      let x := ⌊Real.exp ((3750 / 4999 + 1 / 100000) * (z : ℝ))⌋₊
      ∀ u : ℕ,
        x ≤ u →
          ∀ d a : ℕ,
            0 < d →
              d ≤ u ^ 2 →
              a.Coprime (d * 4) →
              ((d * u ^ 3 : ℕ) : ℝ) / (2 * ((d * 4).totient : ℝ)) ≤
                thetaInProgressionReal ((d * u ^ 3 : ℕ) : ℝ) (d * 4) a)
    (hmargin :
      let w := (z : ℝ) / Real.log z
      let β := 1 + (1 - 4999 / 10000) * ((3 / 8) / (4999 / 10000) + 1 / 100000)
      let t := ⌊Real.exp ((β / (52 / 25) + 1 / 20000) * w)⌋₊
      let s := ⌊Real.exp ((β / (52 / 25) + 1 / 40000) * w)⌋₊
      let x := ⌊Real.exp ((3750 / 4999 + 1 / 100000) * (z : ℝ))⌋₊
      let u := ⌈Real.sqrt (x : ℝ)⌉₊ ^ s
      ∀ M T q : ℕ,
        t ≤ 2 * M →
          (T : ℝ) ≤ Real.exp (B * s) →
          (q : ℝ) ≤ Real.exp (B * s) →
          16 * (T : ℝ) * Real.log ((u ^ 5 : ℕ) : ℝ) + (q + 1 : ℝ) < (M.choose s : ℝ)) :
    let w := (z : ℝ) / Real.log z
    let β := 1 + (1 - 4999 / 10000) * ((3 / 8) / (4999 / 10000) + 1 / 100000)
    let s := ⌊Real.exp ((β / (52 / 25) + 1 / 40000) * w)⌋₊
    let x := ⌊Real.exp ((3750 / 4999 + 1 / 100000) * (z : ℝ))⌋₊
    let u := ⌈Real.sqrt (x : ℝ)⌉₊ ^ s
    ∀ T q : ℕ,
      (T : ℝ) ≤ Real.exp (B * s) →
        (q : ℝ) ≤ Real.exp (B * s) →
        ∃ L,
          2 < L ∧
            3 ≤ ArithmeticFunction.carmichael L ∧
            (∀ p ∈ L.primeFactors, p ≤ x) ∧
            (ArithmeticFunction.carmichael L : ℝ) * Real.log (L : ℝ) ≤
              Real.exp ((β + ε) * (z : ℝ)) ∧
            ∃ k ∈ positiveCoprimeParameters L (u ^ 3),
              ∃ P : Finset ℕ,
                T < P.card ∧
                  ∀ p ∈ P,
                    Nat.Prime p ∧
                      p ≤ u ^ 5 ∧ p % 4 = 3 ∧ ∃ d, d ∣ L ∧ q < d ∧ d ≤ u ^ 2 ∧ p = d * k + 1 := by
  exact two_stage_primes_at hx₅₆ hs₂ ht₂ hseed hfour hmargin

/-- Combine the two prime-supply stages at the three-eighths scales. A
uniform theta bound at exponent `4999/10000` supplies both stages, with
the second stage using modulus four and no exceptional moduli. The result
keeps the concentration bound for the same modulus used by the sieve. -/
theorem eventually_eighths_two_stage_primes {ε B : ℝ} (hε : 0 < ε) (hB : 0 ≤ B)
    (hθ :
      ∀ᶠ y : ℝ in Filter.atTop,
        ∀ d a : ℕ,
          0 < d →
            (d : ℝ) ≤ y ^ (4999 / 10000 : ℝ) →
            a.Coprime d → y / (2 * (d.totient : ℝ)) ≤ thetaInProgressionReal y d a) :
    ∀ᶠ z : ℕ in Filter.atTop,
      let w := (z : ℝ) / Real.log z
      let β := 1 + (1 - 4999 / 10000) * ((3 / 8) / (4999 / 10000) + 1 / 100000)
      let s := ⌊Real.exp ((β / (52 / 25) + 1 / 40000) * w)⌋₊
      let x := ⌊Real.exp ((3750 / 4999 + 1 / 100000) * (z : ℝ))⌋₊
      let u := ⌈Real.sqrt (x : ℝ)⌉₊ ^ s
      ∀ T q : ℕ,
        (T : ℝ) ≤ Real.exp (B * s) →
          (q : ℝ) ≤ Real.exp (B * s) →
          ∃ L,
            2 < L ∧
              3 ≤ ArithmeticFunction.carmichael L ∧
              (∀ p ∈ L.primeFactors, p ≤ x) ∧
              (ArithmeticFunction.carmichael L : ℝ) * Real.log (L : ℝ) ≤
                Real.exp ((β + ε) * (z : ℝ)) ∧
              ∃ k ∈ positiveCoprimeParameters L (u ^ 3),
                ∃ P : Finset ℕ,
                  T < P.card ∧
                    ∀ p ∈ P,
                      Nat.Prime p ∧
                        p ≤ u ^ 5 ∧ p % 4 = 3 ∧ ∃ d, d ∣ L ∧ q < d ∧ d ≤ u ^ 2 ∧ p = d * k + 1 := by
  obtain ⟨t₀, hseed⟩ := eventually_eighths_second_stage_data (C := 60) (by decide) hε hθ
  obtain ⟨U₀, hfour⟩ :=
    Filter.eventually_atTop.mp
      (eventually_theta_four_fifth_power (by norm_num only) (by norm_num only) hθ)
  let β : ℝ := 1 + (1 - 4999 / 10000) * ((3 / 8) / (4999 / 10000) + 1 / 100000)
  let A := β / (52 / 25) + 1 / 20000
  let b := β / (52 / 25) + 1 / 40000
  have hX :
    Filter.Tendsto (fun z : ℕ => Real.exp ((3750 / 4999 + 1 / 100000) * (z : ℝ))) Filter.atTop
      Filter.atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num only))
  have hx := (tendsto_nat_floor_atTop.comp hX).eventually_ge_atTop (max (2 ^ 56) U₀)
  filter_upwards [hseed, eventually_eighths_sieve_margin 0 hB,
    eventually_floor_exp_scale_ge (b := A) (by norm_num only [A, β]),
    eventually_floor_exp_scale_ge (b := b) (by norm_num only [b, β]), hx,
    Filter.eventually_ge_atTop (max 2 t₀)] with z hseed hmargin ht hs hx hz
  dsimp only at hseed hmargin ⊢
  have htz : t₀ ≤ ⌊Real.exp (A * ((z : ℝ) / Real.log z))⌋₊ :=
    ((le_max_right 2 t₀).trans hz).trans ht
  obtain ⟨L, hsq, hhalf, _, hrec, hconcentration, hp, _⟩ :=
    hseed _ htz (Nat.floor_le (Real.exp_pos _).le)
  refine
    eighths_two_stage_primes_at ((le_max_left _ U₀).trans hx)
      (((le_max_left 2 t₀).trans hz).trans hs) (((le_max_left 2 t₀).trans hz).trans ht)
      ⟨L, hsq, hhalf, hrec, hconcentration, hp⟩
      (fun u hu ↦ hfour u (((le_max_right (2 ^ 56) U₀).trans hx).trans hu)) ?_
  dsimp only
  intro M T q hM hT hq
  simpa only [Nat.sub_zero] using hmargin M 0 T q hM le_rfl hT hq

/-- Every prime factor of the second-stage modulus 4d has squared logarithm
below log d when the seed cutoff and lower divisor threshold fit the sieve scale. -/
theorem seed_modulus_factor_log_sq {L d x s : ℕ} (hL : L ≠ 0) (hd : d ∣ L) (hs : 2 ≤ s)
    (hx : (Real.log x) ^ 2 ≤ s) (hcut : ⌊Real.exp (s : ℝ)⌋₊ < d)
    (hfac : ∀ p ∈ L.primeFactors, p ≤ x) {p : ℕ} (hp : p.Prime) (hpd : p ∣ d * 4) :
    (Real.log p) ^ 2 < Real.log d := by
  have he := (Nat.floor_lt (Real.exp_pos _).le).mp hcut
  have hsd := Real.log_lt_log (Real.exp_pos _) he
  rw [Real.log_exp] at hsd
  apply lt_of_le_of_lt _ hsd
  rcases hp.dvd_mul.mp hpd with h | h
  · have hpx := hfac p (Nat.mem_primeFactors.mpr ⟨hp, h.trans hd, hL⟩)
    exact
      (pow_le_pow_left₀ (Real.log_nonneg (Nat.one_le_cast.mpr hp.pos))
            (Real.log_le_log (Nat.cast_pos.mpr hp.pos) (Nat.cast_le.mpr hpx)) 2).trans
        hx
  · have ht : p = 2 :=
      (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
        ((hp.dvd_mul.mp (show p ∣ 2 * 2 from h)).elim id id)
    subst p
    have hg := Real.log_le_sub_one_of_pos (by norm_num only : (0 : ℝ) < 2)
    have hl := Real.log_nonneg (by norm_num only : (1 : ℝ) ≤ 2)
    have hh : (2 : ℝ) ≤ s := by exact_mod_cast hs
    norm_num only [Nat.cast_ofNat] at ⊢
    nlinarith only [hh, hg, hl, mul_nonneg hl (sub_nonneg.mpr hg)]

/-- Second-stage theta supply for a squarefree seed with the stated prime cutoff.
Every seed prime exceeds sixty times the number of seed primes. At the rounded sieve
scale, one exceptional set covers the surviving divisors above the floor of exp(s)
in the CRT class selecting primes congruent to three modulo four. -/
abbrev SeedDivisorTheta (u D : ℕ) : Prop :=
  ∀ x s L : ℕ,
    2 ≤ s →
      u = ⌈Real.sqrt (x : ℝ)⌉₊ ^ s →
      (Real.log x) ^ 2 ≤ s →
      Squarefree L →
      L.Coprime 4 →
      (∀ p ∈ L.primeFactors, 60 * L.primeFactors.card < p ∧ p ≤ x) →
      ∃ E : Finset ℕ,
        E.card ≤ D ∧
          (∀ e ∈ E, 1 < e) ∧
          (∀ e ∈ E, ¬e ∣ 4) ∧
          ∀ d : ℕ,
            d ∣ L →
              ⌊Real.exp (s : ℝ)⌋₊ < d →
              d ≤ u ^ 2 →
              (∀ e ∈ E, ¬e ∣ d * 4) →
              ∀ hd4 : d.Coprime 4,
                ((d * u ^ 3 : ℕ) : ℝ) / (2 * ((d * 4).totient : ℝ)) ≤
                  thetaInProgressionReal ((d * u ^ 3 : ℕ) : ℝ) (d * 4)
                    (progressionCoprimeResidue d 4 3 hd4)

/-- For arbitrary fixed positive selection rate, the logarithm squared of the rounded
prime cutoff eventually fits the selected factor count at every nonnegative seed scale. -/
theorem eventually_seed_log_sq_le_count {ρ b : ℝ} (hρ : 0 ≤ ρ) (hb : 0 < b) :
    ∀ᶠ z : ℕ in Filter.atTop,
      let x := ⌊Real.exp (ρ * (z : ℝ))⌋₊
      Real.log (x : ℝ) ^ 2 ≤ (⌊Real.exp (b * (z / Real.log z))⌋₊ : ℝ) := by
  filter_upwards [eventually_floor_exp_scale_ge (b := b / 4) (div_pos hb (by norm_num only)),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop ρ] with z hz hρz
  let x := ⌊Real.exp (ρ * (z : ℝ))⌋₊
  let w := (z : ℝ) / Real.log z
  have hX := Real.one_le_exp (mul_nonneg hρ (Nat.cast_nonneg z))
  have hx : 0 < x := Nat.le_floor (by simpa only [Nat.cast_one] using hX : ((1 : ℕ) : ℝ) ≤ _)
  have hl := Real.log_le_log (Nat.cast_pos.mpr hx) (Nat.floor_le (Real.exp_pos _).le)
  rw [Real.log_exp] at hl
  have hz' : (z : ℝ) ≤ Real.exp (b / 4 * w) :=
    (Nat.cast_le.mpr hz).trans (Nat.floor_le (Real.exp_pos _).le)
  have hp := pow_le_pow_left₀ (Nat.cast_nonneg z) hz' 4
  rw [← Real.exp_natCast_mul, Nat.cast_ofNat, show (4 : ℝ) * (b / 4 * w) = b * w by ring] at hp
  have hf : z ^ 4 ≤ ⌊Real.exp (b * w)⌋₊ := Nat.le_floor (by simpa only [Nat.cast_pow] using hp)
  have hlog := hl.trans (mul_le_mul_of_nonneg_right hρz (Nat.cast_nonneg z))
  calc
    Real.log (x : ℝ) ^ 2 ≤ ((z : ℝ) * z) ^ 2 :=
      pow_le_pow_left₀ (Real.log_nonneg (Nat.one_le_cast.mpr hx)) hlog 2
    _ = (z : ℝ) ^ 4 := by ring
    _ ≤ _ := by exact_mod_cast hf

/-- At a fixed seed scale, the divisor theta estimate restricted to the selected modulus
and a binomial margin after bounded exclusions supply a common quotient and second-stage
primes. The seed concentration bound is preserved. -/
theorem exceptional_two_stage_at {B R : ℝ} {x s t D : ℕ} (hx₅₆ : 2 ^ 56 ≤ x) (hs₂ : 2 ≤ s)
    (ht₂ : 2 ≤ t) (hsmooth : Real.log x ^ 2 ≤ (s : ℝ))
    (hseed :
      ∃ L : ℕ,
        Squarefree L ∧
          t ≤ 2 * L.primeFactors.card ∧
          L.primeFactors.card ≤ t ∧
          (∑ p ∈ L.primeFactors, (p : ℝ)⁻¹) ≤ (60 : ℝ)⁻¹ ∧
          (ArithmeticFunction.carmichael L : ℝ) * Real.log (L : ℝ) ≤ R ∧
          ∀ p ∈ L.primeFactors, 60 * t < p ∧ p ≤ x)
    (hfour : ∀ u : ℕ, x ≤ u → SeedDivisorTheta u D)
    (hmargin :
      let u := ⌈Real.sqrt (x : ℝ)⌉₊ ^ s
      ∀ M e T q : ℕ,
        t ≤ 2 * M →
          e ≤ D →
          (T : ℝ) ≤ Real.exp (max B 1 * s) →
          (q : ℝ) ≤ Real.exp (max B 1 * s) →
          16 * (T : ℝ) * Real.log ((u ^ 5 : ℕ) : ℝ) + (q + 1 : ℝ) < ((M - e).choose s : ℝ)) :
    let u := ⌈Real.sqrt (x : ℝ)⌉₊ ^ s
    ∀ T q : ℕ,
      (T : ℝ) ≤ Real.exp (B * s) →
        (q : ℝ) ≤ Real.exp (B * s) →
        ∃ L,
          2 < L ∧
            3 ≤ ArithmeticFunction.carmichael L ∧
            (∀ p ∈ L.primeFactors, p ≤ x) ∧
            (ArithmeticFunction.carmichael L : ℝ) * Real.log (L : ℝ) ≤ R ∧
            ∃ k ∈ positiveCoprimeParameters L (u ^ 3),
              ∃ P : Finset ℕ,
                T < P.card ∧
                  ∀ p ∈ P,
                    Nat.Prime p ∧
                      p ≤ u ^ 5 ∧ p % 4 = 3 ∧ ∃ d, d ∣ L ∧ q < d ∧ d ≤ u ^ 2 ∧ p = d * k + 1 := by
  dsimp only at hmargin ⊢
  intro T q hT hq
  let v := ⌈Real.sqrt (x : ℝ)⌉₊
  let u := v ^ s
  have hx₀ : 0 < x := (by decide : 0 < (2 : ℕ) ^ 56).trans_le hx₅₆
  have hv : Real.sqrt (x : ℝ) ≤ (v : ℝ) := Nat.le_ceil _
  have hxsq : x ≤ v ^ 2 := by
    have h := pow_le_pow_left₀ (Real.sqrt_nonneg (x : ℝ)) hv 2
    rw [Real.sq_sqrt (Nat.cast_nonneg x)] at h
    exact_mod_cast h
  have hxu : x ≤ u :=
    hxsq.trans
      (Nat.pow_le_pow_right
        (Nat.pos_of_ne_zero
          (fun h => by
            rw [h] at hxsq; exact (not_le_of_gt hx₀) hxsq))
        hs₂)
  obtain ⟨L, hsq, hhalf, hcard, hrec, hconcentration, hp⟩ := hseed
  obtain ⟨hL4, hL, hlam⟩ := seed_factor_bounds hsq.ne_zero ht₂ hhalf (fun p h ↦ (hp p h).1)
  let Q := max q ⌊Real.exp (s : ℝ)⌋₊
  have hB' : Real.exp (B * s) ≤ Real.exp (max B 1 * s) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg s))
  have hs' : Real.exp (s : ℝ) ≤ Real.exp (max B 1 * s) :=
    Real.exp_le_exp.mpr (le_mul_of_one_le_left (Nat.cast_nonneg s) (le_max_right _ _))
  have hQ : (Q : ℝ) ≤ Real.exp (max B 1 * s) := by
    rw [show Q = _ from rfl, Nat.cast_max]
    exact max_le (hq.trans hB') ((Nat.floor_le (Real.exp_pos _).le).trans hs')
  obtain ⟨E₂, hE₂, he₂, he₂₄, hθ₂⟩ :=
    hfour u hxu x s L hs₂ rfl hsmooth hsq hL4
      (fun p h ↦ ⟨(Nat.mul_le_mul_left 60 hcard).trans_lt (hp p h).1, (hp p h).2⟩)
  have hcount := hmargin L.primeFactors.card E₂.card T Q hhalf hE₂ (hT.trans hB') hQ
  obtain ⟨k, hk, P, hP, hprimes⟩ :=
    fixed_factor_second_stage_primes hx₀ hsq (fun p h ↦ (hp p h).2) hL4 E₂ Q s T he₂ he₂₄
      (by simpa only [Nat.cast_ofNat, one_div] using hrec) (hx₅₆.trans hxu) hxu
      (fun d hd hQd ↦ hθ₂ d hd ((le_max_right _ _).trans_lt hQd)) hcount
  refine ⟨L, hL, hlam, fun p h ↦ (hp p h).2, hconcentration, k, hk, P, hP, fun p hm ↦ ?_⟩
  obtain ⟨hpr, hcut, hmod, d, hd, hQd, hdu, heq⟩ := hprimes p hm
  exact ⟨hpr, hcut, hmod, d, hd, (le_max_left q _).trans_lt hQd, hdu, heq⟩

/-- Theta supply at a general seed scale is needed only for smooth primorial divisors
above the logarithmic-square cutoff and outside a bounded exceptional family. -/
abbrev SmoothPrimorialTheta (ρ θ : ℝ) (D z : ℕ) : Prop :=
  let X := Real.exp (ρ * (z : ℝ))
  let N := (NumberTheory.PrimeProducts.primeSetLE z).prod id
  ∃ E : Finset ℕ,
    E.card ≤ D ∧
      (∀ e ∈ E, 1 < e) ∧
      ∀ d : ℕ,
        ⌊Real.exp (Real.log (z : ℝ) ^ 2)⌋₊ < d →
          d ∣ N →
          (∀ p ∈ d.primeFactors, Real.log (p : ℝ) ^ 2 < Real.log d) →
          (d : ℝ) ≤ X ^ θ →
          (∀ e ∈ E, ¬e ∣ d) → X ^ (1 - θ) / 2 ≤ thetaInProgressionReal ((d : ℝ) * X ^ (1 - θ)) d 1

/-- The two smooth-divisor theta estimates supply second-stage primes for arbitrary
selection rates below entropy. Both stages may discard bounded exceptional families. -/
theorem eventually_exceptional_two_stage {r b θ η ε B : ℝ} {D₁ D₂ : ℕ} (hr : 0 < r) (hr₁ : r < 1)
    (hb : 0 < b) (he : b < seedEntropy r) (ht : 0 < θ) (ht₁ : θ < 1) (hη : 0 < η) (hε : 0 < ε)
    (hfirst : ∀ᶠ z : ℕ in Filter.atTop, SmoothPrimorialTheta (r / θ + η) θ D₁ z)
    (hsecond : ∀ᶠ u : ℕ in Filter.atTop, SeedDivisorTheta u D₂) :
    ∀ᶠ z : ℕ in Filter.atTop,
      let ρ := r / θ + η
      let x := ⌊Real.exp (ρ * (z : ℝ))⌋₊
      let s := ⌊Real.exp (b * (z / Real.log z))⌋₊
      let u := ⌈Real.sqrt (x : ℝ)⌉₊ ^ s
      ∀ T q : ℕ,
        (T : ℝ) ≤ Real.exp (B * s) →
          (q : ℝ) ≤ Real.exp (B * s) →
          ∃ L,
            2 < L ∧
              3 ≤ ArithmeticFunction.carmichael L ∧
              (∀ p ∈ L.primeFactors, p ≤ x) ∧
              (ArithmeticFunction.carmichael L : ℝ) * Real.log (L : ℝ) ≤
                Real.exp ((1 + (1 - θ) * ρ + ε) * (z : ℝ)) ∧
              ∃ k ∈ positiveCoprimeParameters L (u ^ 3),
                ∃ P : Finset ℕ,
                  T < P.card ∧
                    ∀ p ∈ P,
                      Nat.Prime p ∧
                        p ≤ u ^ 5 ∧ p % 4 = 3 ∧ ∃ d, d ∣ L ∧ q < d ∧ d ≤ u ^ 2 ∧ p = d * k + 1 := by
  obtain ⟨a, hba, ha⟩ := exists_between he
  obtain ⟨t₀, hseed⟩ :=
    eventually_exceptional_second_stage (C := 60) (by decide) hr hr₁ (hb.trans hba) ha ht ht₁ hη hε
      D₁
  obtain ⟨U, hU⟩ := Filter.eventually_atTop.mp hsecond
  have hρ := add_pos (div_pos hr ht) hη
  have hx :=
    tendsto_nat_floor_atTop.comp
      (Real.tendsto_exp_atTop.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hρ))
  filter_upwards [hfirst, hseed,
    eventually_exceptional_sieve_margin hρ.le hb hba (zero_le_one.trans (le_max_right B 1)) D₂,
    eventually_seed_log_sq_le_count hρ.le hb, hx.eventually_ge_atTop (max (2 ^ 56) U),
    eventually_floor_exp_scale_ge hb, eventually_floor_exp_scale_ge (hb.trans hba),
    Filter.eventually_ge_atTop (max 2 t₀)] with z hf hseed hm hsq hx hs ht hz
  obtain ⟨E, hD, hE, hθ⟩ := hf
  dsimp only at hseed hm ⊢
  obtain ⟨L, hL, hhalf, hcard, hrec, hc, hp, _⟩ :=
    hseed E hD hE hθ _ (((le_max_right _ _).trans hz).trans ht) (Nat.floor_le (Real.exp_pos _).le)
  exact
    exceptional_two_stage_at ((le_max_left _ _).trans hx) (((le_max_left _ _).trans hz).trans hs)
      (((le_max_left _ _).trans hz).trans ht) hsq ⟨L, hL, hhalf, hcard, hrec, hc, hp⟩
      (fun u hu => hU u (((le_max_right _ _).trans hx).trans hu)) hm

/-- The one-third seed and the fixed-factor sieve together produce
second-stage primes. The two theta inputs permit separate exceptional
sets of bounded size, including a second set that varies with the cutoff. -/
theorem eventually_third_two_stage_primes {ε B : ℝ} (hε : 0 < ε) (hB : 0 ≤ B) (D₂ : ℕ)
    (hfirst : ∀ᶠ z : ℕ in Filter.atTop, PrimorialDivisorTheta z)
    (hsecond : ∀ᶠ u : ℕ in Filter.atTop, SeedDivisorTheta u D₂) :
    ∀ᶠ z : ℕ in Filter.atTop,
      let w := (z : ℝ) / Real.log z
      let β := 1 + (1 - 83 / 200) * ((1 / 3) / (83 / 200) + 1 / 100000)
      let s := ⌊Real.exp ((β / (231 / 100) + 1 / 80000) * w)⌋₊
      let x := ⌊Real.exp ((200 / 249 + 1 / 100000) * (z : ℝ))⌋₊
      let u := ⌈Real.sqrt (x : ℝ)⌉₊ ^ s
      ∀ T q : ℕ,
        (T : ℝ) ≤ Real.exp (B * s) →
          (q : ℝ) ≤ Real.exp (B * s) →
          ∃ L,
            2 < L ∧
              3 ≤ ArithmeticFunction.carmichael L ∧
              (∀ p ∈ L.primeFactors, p ≤ x) ∧
              (ArithmeticFunction.carmichael L : ℝ) * Real.log (L : ℝ) ≤
                Real.exp ((β + ε) * (z : ℝ)) ∧
              ∃ k ∈ positiveCoprimeParameters L (u ^ 3),
                ∃ P : Finset ℕ,
                  T < P.card ∧
                    ∀ p ∈ P,
                      Nat.Prime p ∧
                        p ≤ u ^ 5 ∧ p % 4 = 3 ∧ ∃ d, d ∣ L ∧ q < d ∧ d ≤ u ^ 2 ∧ p = d * k + 1 := by
  obtain ⟨t₀, hseed⟩ := eventually_third_second_stage_data (C := 60) (by decide) hε
  obtain ⟨U₀, hfour⟩ := Filter.eventually_atTop.mp hsecond
  let β : ℝ := 1 + (1 - 83 / 200) * ((1 / 3) / (83 / 200) + 1 / 100000)
  let A := β / (231 / 100) + 1 / 40000
  let b := β / (231 / 100) + 1 / 80000
  have hX :
    Filter.Tendsto (fun z : ℕ => Real.exp ((200 / 249 + 1 / 100000) * (z : ℝ))) Filter.atTop
      Filter.atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num only))
  have hx := (tendsto_nat_floor_atTop.comp hX).eventually_ge_atTop (max (2 ^ 56) U₀)
  filter_upwards [hfirst, hseed, eventually_third_sieve_margin D₂ (hB.trans (le_max_left B 1)),
    eventually_sq_le_seed_count (b := b) (by norm_num only [b, β]),
    eventually_floor_exp_scale_ge (b := A) (by norm_num only [A, β]),
    eventually_floor_exp_scale_ge (b := b) (by norm_num only [b, β]), hx,
    Filter.eventually_ge_atTop (max 2 t₀)] with z hfirst hseed hmargin hsqz ht hs hx hz
  dsimp only at hfirst hseed hmargin ⊢
  let w := (z : ℝ) / Real.log z
  let t := ⌊Real.exp (A * w)⌋₊
  let s := ⌊Real.exp (b * w)⌋₊
  let x := ⌊Real.exp ((200 / 249 + 1 / 100000) * (z : ℝ))⌋₊
  have hx₅₆ : 2 ^ 56 ≤ x := (le_max_left _ U₀).trans hx
  have hs₂ : 2 ≤ s := ((le_max_left 2 t₀).trans hz).trans hs
  have ht₂ : 2 ≤ t := ((le_max_left 2 t₀).trans hz).trans ht
  have htz : t₀ ≤ t := ((le_max_right 2 t₀).trans hz).trans ht
  have hx₀ : 0 < x := (by decide : 0 < (2 : ℕ) ^ 56).trans_le hx₅₆
  obtain ⟨L, hsq, hhalf, hcard, hrec, hconcentration, hp, _⟩ :=
    hseed hfirst t htz (Nat.floor_le (Real.exp_pos _).le)
  have hlogx : Real.log x ≤ z := by
    apply (Real.log_le_log (Nat.cast_pos.mpr hx₀) (Nat.floor_le (Real.exp_pos _).le)).trans
    rw [Real.log_exp]
    exact mul_le_of_le_one_left (Nat.cast_nonneg z) (by norm_num only)
  have hsmooth := (pow_le_pow_left₀ (Real.log_nonneg (Nat.one_le_cast.mpr hx₀)) hlogx 2).trans hsqz
  exact
    exceptional_two_stage_at hx₅₆ hs₂ ht₂ hsmooth ⟨L, hsq, hhalf, hcard, hrec, hconcentration, hp⟩
      (fun u hu => hfour u (((le_max_right _ _).trans hx).trans hu)) hmargin

/-- If the primorial scale meets the two displayed inequalities, the
logarithm of the rounded second-stage cutoff fits the exponential slack.
The quadratic Taylor bound absorbs the remaining linear factor. -/
theorem eighths_sieve_subexp_at {ε : ℝ} (hε : 0 < ε) {z : ℕ} (hz : 5 ≤ z)
    (hscale : 32 / ε ^ 2 ≤ (z : ℝ))
    (hlog :
      4 *
            ((1 + (1 - 4999 / 10000) * ((3 / 8) / (4999 / 10000) + 1 / 100000)) / (52 / 25) +
              1 / 40000) /
          ε ≤
        Real.log z) :
      let β := 1 + (1 - 4999 / 10000) * ((3 / 8) / (4999 / 10000) + 1 / 100000)
      let s := ⌊Real.exp ((β / (52 / 25) + 1 / 40000) * (z / Real.log z))⌋₊
      let x := ⌊Real.exp ((3750 / 4999 + 1 / 100000) * (z : ℝ))⌋₊
      let Y := (⌈Real.sqrt (x : ℝ)⌉₊ ^ s) ^ 5
      Real.log (Y : ℝ) ≤ Real.exp (ε * (z : ℝ)) := by
  let β : ℝ := 1 + (1 - 4999 / 10000) * ((3 / 8) / (4999 / 10000) + 1 / 100000)
  let b := β / (52 / 25) + 1 / 40000
  let s := ⌊Real.exp (b * (z / Real.log z))⌋₊
  have hz₅ : (5 : ℝ) ≤ z := by exact_mod_cast hz
  have hz₀ : 0 ≤ (z : ℝ) := Nat.cast_nonneg z
  have hl : 0 < Real.log z := Real.log_pos (by linarith only [hz₅])
  have hε₂ := sq_pos_of_pos hε
  have hsmall := (div_le_iff₀ hε₂).mp hscale
  have hTaylor :=
    Real.pow_div_factorial_le_exp (ε * (z : ℝ) / 4)
      (div_nonneg (mul_nonneg hε.le hz₀) (by norm_num only)) 2
  norm_num only [Nat.factorial, Nat.cast_ofNat] at hTaylor
  have hlin : (z : ℝ) ≤ Real.exp (ε * (z : ℝ) / 4) := by
    have h := mul_le_mul_of_nonneg_right hsmall hz₀
    nlinarith only [h, hTaylor]
  have hbase : b * ((z : ℝ) / Real.log z) ≤ ε * (z : ℝ) / 4 := by
    have h := (div_le_iff₀ hε).mp hlog
    change 4 * b ≤ Real.log z * ε at h
    have hh := mul_le_mul_of_nonneg_right h hz₀
    rw [← mul_div_assoc, div_le_iff₀ hl]
    have hh' := div_le_div_of_nonneg_right hh (by norm_num only : (0 : ℝ) ≤ 4)
    convert hh' using 1 <;> ring
  have hsz : (s : ℝ) * z ≤ Real.exp (ε * (z : ℝ) / 2) := by
    have h :=
      (Nat.floor_le (Real.exp_pos (b * (z / Real.log z))).le).trans (Real.exp_le_exp.mpr hbase)
    dsimp only [s]
    refine (mul_le_mul h hlin hz₀ (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add]
    congr 1
    ring
  have hthree : (3 : ℝ) ≤ Real.exp (ε * (z : ℝ) / 2) := by
    exact
      (show (3 : ℝ) ≤ z by linarith only [hz₅]).trans
        (hlin.trans (Real.exp_le_exp.mpr (by linarith only [mul_nonneg hε.le hz₀])))
  refine (eighths_sieve_log_le hz s).trans ?_
  calc
    _ = 3 * ((s : ℝ) * z) := by ring
    _ ≤ Real.exp (ε * (z : ℝ) / 2) * Real.exp (ε * (z : ℝ) / 2) :=
      mul_le_mul hthree hsz (mul_nonneg (Nat.cast_nonneg s) hz₀) (Real.exp_pos _).le
    _ = _ := by
      rw [← Real.exp_add]; congr 1; ring

/-- For the slack used in the coefficient-2.08 proof, a logarithmic
primorial scale of one million suffices for second-stage absorption. -/
theorem eighths_sieve_subexp_208 {z : ℕ} (hz : 5 ≤ z) (hlog : 1000000 ≤ Real.log z) :
    let β := 1 + (1 - 4999 / 10000) * ((3 / 8) / (4999 / 10000) + 1 / 100000)
    let s := ⌊Real.exp ((β / (52 / 25) + 1 / 40000) * (z / Real.log z))⌋₊
    let x := ⌊Real.exp ((3750 / 4999 + 1 / 100000) * (z : ℝ))⌋₊
    let Y := (⌈Real.sqrt (x : ℝ)⌉₊ ^ s) ^ 5
    Real.log (Y : ℝ) ≤ Real.exp ((1 / 300000 : ℝ) * (z : ℝ)) := by
  have hz₀ : (0 : ℝ) < z := Nat.cast_pos.mpr ((by decide : 0 < 5).trans_le hz)
  have h :=
    Real.pow_div_factorial_le_exp (Real.log z) ((by norm_num only : (0 : ℝ) ≤ 1000000).trans hlog) 3
  rw [Real.exp_log hz₀] at h
  have hpow := pow_le_pow_left₀ (by norm_num only : (0 : ℝ) ≤ 1000000) hlog 3
  apply eighths_sieve_subexp_at (by norm_num only) hz
  · norm_num only [Nat.factorial, Nat.cast_ofNat] at h ⊢
    linarith only [h, hpow]
  · exact (by norm_num only : _ ≤ (1000000 : ℝ)).trans hlog

/-- At any nonnegative exponential seed scale, the rounded second-stage prime
cutoff has logarithm bounded by every positive exponential rate in the seed scale. -/
theorem eventually_seed_sieve_subexp {ρ b ε : ℝ} (hρ : 0 ≤ ρ) (hε : 0 < ε) :
    ∀ᶠ z : ℕ in Filter.atTop,
      let s := ⌊Real.exp (b * (z / Real.log z))⌋₊
      let x := ⌊Real.exp (ρ * (z : ℝ))⌋₊
      Real.log (((⌈Real.sqrt (x : ℝ)⌉₊ ^ s) ^ 5 : ℕ) : ℝ) ≤ Real.exp (ε * (z : ℝ)) := by
  let c := 5 * (ρ / 2 + 1)
  have ht :=
    Real.tendsto_exp_atTop.comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (half_pos hε))
  filter_upwards [eventually_linear_exp_le (b := b) (half_pos hε), ht.eventually_ge_atTop c,
    Filter.eventually_ge_atTop (1 : ℕ)] with z hg hc hz
  let x := ⌊Real.exp (ρ * (z : ℝ))⌋₊
  let s := ⌊Real.exp (b * (z / Real.log z))⌋₊
  have hX := Real.one_le_exp (mul_nonneg hρ (Nat.cast_nonneg z))
  have hx : 0 < x := Nat.le_floor (by simpa only [Nat.cast_one] using hX : ((1 : ℕ) : ℝ) ≤ _)
  have hl := Real.log_le_log (Nat.cast_pos.mpr hx) (Nat.floor_le (Real.exp_pos _).le)
  rw [Real.log_exp] at hl
  have htwo := Real.log_le_sub_one_of_pos (by norm_num only : (0 : ℝ) < 2)
  have hz' : (1 : ℝ) ≤ z := Nat.one_le_cast.mpr hz
  have hcoef : 5 * (Real.log x / 2 + Real.log 2) ≤ c * z := by
    dsimp only [c]
    linarith only [hl, htwo, hz']
  change c ≤ Real.exp (ε / 2 * (z : ℝ)) at hc
  have hs : (s : ℝ) * z ≤ Real.exp (ε / 2 * (z : ℝ)) :=
    (mul_le_mul_of_nonneg_right (Nat.floor_le (Real.exp_pos _).le) (Nat.cast_nonneg z)).trans
      ((mul_comm _ _).trans_le hg)
  refine (fixed_factor_sieve_scale hx s).2.trans ?_
  calc
    _ ≤ c * ((s : ℝ) * z) := by nlinarith only [mul_le_mul_of_nonneg_left hcoef (Nat.cast_nonneg s)]
    _ ≤ _ :=
      (mul_le_mul hc hs (mul_nonneg (Nat.cast_nonneg s) (Nat.cast_nonneg z))
            (Real.exp_pos _).le).trans_eq
        (by
          rw [← Real.exp_add]; congr 1; ring)

/-- The one-third rounded prime cutoff has logarithm at most
`exp(ε*z)` for every positive slack. Absorb the linear factor using
half the exponent budget and the constant three using the other half. -/
theorem eventually_third_sieve_subexp {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ z : ℕ in Filter.atTop,
      let β := 1 + (1 - 83 / 200) * ((1 / 3) / (83 / 200) + 1 / 100000)
      let s := ⌊Real.exp ((β / (231 / 100) + 1 / 80000) * (z / Real.log z))⌋₊
      let x := ⌊Real.exp ((200 / 249 + 1 / 100000) * (z : ℝ))⌋₊
      let Y := (⌈Real.sqrt (x : ℝ)⌉₊ ^ s) ^ 5
      Real.log (Y : ℝ) ≤ Real.exp (ε * (z : ℝ)) := by
  let β : ℝ := 1 + (1 - 83 / 200) * ((1 / 3) / (83 / 200) + 1 / 100000)
  let b := β / (231 / 100) + 1 / 80000
  have hthree :=
    (Real.tendsto_exp_atTop.comp
          (tendsto_natCast_atTop_atTop.const_mul_atTop (half_pos hε))).eventually_ge_atTop
      (3 : ℝ)
  filter_upwards [eventually_linear_exp_le (b := b) (half_pos hε), hthree,
    Filter.eventually_ge_atTop (6 : ℕ)] with z hg hthree hz
  change 3 ≤ Real.exp (ε / 2 * (z : ℝ)) at hthree
  let s := ⌊Real.exp (b * (z / Real.log z))⌋₊
  have hz₀ : (0 : ℝ) ≤ z := Nat.cast_nonneg z
  have hz₆ : (6 : ℝ) ≤ z := by exact_mod_cast hz
  have hs : (s : ℝ) * z ≤ Real.exp (ε / 2 * (z : ℝ)) := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (Nat.floor_le (Real.exp_pos _).le) hz₀).trans hg
  refine
    (seed_sieve_log_le (ρ := 200 / 249 + 1 / 100000) (by norm_num only) (by linarith only [hz₆])
          s).trans
      ?_
  rw [mul_assoc]
  refine (mul_le_mul hthree hs (mul_nonneg (Nat.cast_nonneg s) hz₀) (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  ring

/-- At the rounded third-divisor scale, the first-stage structural bounds on the seed
absorb the full logarithmic witness size, including the rounded subset length. -/
theorem eventually_third_seed_size_budget {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ z : ℕ in Filter.atTop,
      let N := (NumberTheory.PrimeProducts.primeSetLE z).prod id
      let X := Real.exp ((200 / 249 + 1 / 100000) * (z : ℝ))
      let β := 1 + (1 - 83 / 200) * ((1 / 3) / (83 / 200) + 1 / 100000)
      let s := ⌊Real.exp ((β / (231 / 100) + 1 / 80000) * (z / Real.log z))⌋₊
      let u := ⌈Real.sqrt ((⌊X⌋₊ : ℕ) : ℝ)⌉₊ ^ s
      ∀ k L : ℕ,
        0 < k →
          k ≤ ⌈X ^ (1 - 83 / 200 : ℝ)⌉₊ →
          ArithmeticFunction.carmichael L ∣ k * N →
          Squarefree L →
          (L.primeFactors.card : ℝ) ≤ Real.exp ((β / (231 / 100) + 1 / 40000) * (z / Real.log z)) →
          (∀ p ∈ L.primeFactors, (p : ℝ) ≤ X) →
          ((⌊(ArithmeticFunction.carmichael L : ℝ) * Real.log L⌋₊ + 1 : ℕ) : ℝ) *
              Real.log ((u ^ 5 : ℕ) : ℝ) ≤
            Real.exp ((β + ε) * (z : ℝ)) := by
  let η := ε / 3
  have hη : 0 < η := div_pos hε (by norm_num only)
  have ht :=
    (Real.tendsto_exp_atTop.comp
          (tendsto_natCast_atTop_atTop.const_mul_atTop hη)).eventually_ge_atTop
      (2 : ℝ)
  filter_upwards [eventually_third_carmichael_log_product hη, eventually_third_sieve_subexp hη,
    ht] with z hprod hlog htwo
  dsimp only at ⊢
  intro k L hk hcut hlam hsq hcard hp
  let β : ℝ := 1 + (1 - 83 / 200) * ((1 / 3) / (83 / 200) + 1 / 100000)
  let H := Real.exp ((β + η) * (z : ℝ))
  have hH : 1 ≤ H :=
    Real.one_le_exp (mul_nonneg (add_nonneg (by norm_num only [β]) hη.le) (Nat.cast_nonneg z))
  have hm := Nat.floor_mono (hprod k L hk hcut hlam hsq hcard hp)
  have hb : (⌊(ArithmeticFunction.carmichael L : ℝ) * Real.log L⌋₊ : ℝ) ≤ H :=
    (Nat.cast_le.mpr hm).trans (Nat.floor_le (Real.exp_pos _).le)
  change 2 ≤ Real.exp (η * (z : ℝ)) at htwo
  rw [Nat.cast_add, Nat.cast_one]
  refine (mul_le_mul_of_nonneg_left hlog (add_nonneg (Nat.cast_nonneg _) zero_le_one)).trans ?_
  calc
    _ ≤ (H * Real.exp (η * (z : ℝ))) * Real.exp (η * (z : ℝ)) := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      exact
        (show _ ≤ H * 2 by linarith only [hb, hH]).trans
          (mul_le_mul_of_nonneg_left htwo (zero_le_one.trans hH))
    _ = _ := by
      dsimp only [H, β, η]
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring

/-- The logarithm of the rounded second-stage cutoff is subexponential
in the primorial scale, so it can be absorbed in any fixed exponent slack. -/
theorem eventually_eighths_sieve_subexp {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ z : ℕ in Filter.atTop,
      let β := 1 + (1 - 4999 / 10000) * ((3 / 8) / (4999 / 10000) + 1 / 100000)
      let s := ⌊Real.exp ((β / (52 / 25) + 1 / 40000) * (z / Real.log z))⌋₊
      let x := ⌊Real.exp ((3750 / 4999 + 1 / 100000) * (z : ℝ))⌋₊
      let Y := (⌈Real.sqrt (x : ℝ)⌉₊ ^ s) ^ 5
      Real.log (Y : ℝ) ≤ Real.exp (ε * (z : ℝ)) := by
  have ht : Filter.Tendsto (fun z : ℕ ↦ Real.log (z : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (32 / ε ^ 2),
    ht.eventually_ge_atTop _, Filter.eventually_ge_atTop (5 : ℕ)] with z hscale hlog hz
  exact eighths_sieve_subexp_at hε hz hscale hlog

/-- A strict progression mass above K times the seed size plus its small-prime
allowance gives a squarefree seed with exactly s prime factors above c s.
The common quotient bounds the Carmichael exponent through divisibility by k N. -/
theorem exact_seed_of_strict_mass {α X : ℝ} (hX : 1 < X) (D : Finset ℕ) {K N c s : ℕ} (hc : 0 < c)
    (hN : 0 < N) (hD : ∀ d ∈ D, 0 < d ∧ (d : ℝ) ≤ X ^ α) (hdN : ∀ d ∈ D, d ∣ N)
    (hK : X ^ (1 - α) ≤ (K : ℝ))
    (hmass :
      K * (s + Nat.primeCounting (c * s)) <
        ∑ d ∈ D, primeCountInProgression ⌊(d : ℝ) * X ^ (1 - α)⌋₊ d 1) :
    ∃ k L : ℕ,
      0 < k ∧
        k ≤ K ∧
        Squarefree L ∧
        L.primeFactors.card = s ∧
        ArithmeticFunction.carmichael L ∣ k * N ∧ ∀ p ∈ L.primeFactors, c * s < p ∧ p ≤ ⌊X⌋₊ := by
  obtain ⟨k, hk, hkK, S, hcard, hS⟩ := seed_primes_of_strict_mass hX D K _ hD hK hmass
  have hprev (p : ℕ) (hp : p ∈ S) : p - 1 ∣ k * N := by
    obtain ⟨d, hd, he⟩ := (hS p hp).2.2
    rw [he, Nat.add_sub_cancel, Nat.mul_comm d k]
    exact Nat.mul_dvd_mul_left k (hdN d hd)
  obtain ⟨P, hPS, hPc, hcut, hsq, hfac, _, _, _, hlam, _⟩ :=
    exists_exact_seed_modulus S c s (k * N) (k * N) hc (Nat.mul_pos hk hN) (le_refl _)
      (fun p hp => (hS p hp).1) hprev hcard.le
  refine ⟨k, P.prod id, hk, hkK, hsq, congrArg Finset.card hfac |>.trans hPc, hlam, ?_⟩
  rw [hfac]
  exact fun p hp => ⟨hcut p hp, (hS p (hPS hp)).2.1⟩

/-- A larger divisor-family exponent absorbs any fixed multiple of z at the seed scale. -/
private theorem eventually_absorb_seed_linear {a c : ℝ} (hac : a < c) (C : ℝ) :
    ∀ᶠ z : ℕ in Filter.atTop,
      C * z * Real.exp (a * (z / Real.log z)) < Real.exp (c * (z / Real.log z)) := by
  filter_upwards [eventually_sq_le_seed_count (sub_pos.mpr hac),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop (max C 0)] with z hsq hz
  have hlin :=
    mul_lt_mul_of_pos_right ((le_max_left C 0).trans_lt hz) ((le_max_right C 0).trans_lt hz)
  rw [← sq] at hlin
  have h := hlin.trans_le (hsq.trans (Nat.floor_le (Real.exp_pos _).le))
  calc
    _ < Real.exp ((c - a) * (z / Real.log z)) * Real.exp (a * (z / Real.log z)) :=
      mul_lt_mul_of_pos_right h (Real.exp_pos _)
    _ = _ := by
      rw [← Real.exp_add]; congr 1; ring

/-- For X = exp(ρz), a good subfamily of rate c above the seed rate a suffices
for the strict first-stage mass bound. Only the good divisors need the theta lower bound.
The factor 64 includes the allowance for removing small primes. -/
theorem eventually_strict_mass_of_good_theta {a c ρ α : ℝ} (hac : a < c) (hρ : 0 < ρ) (hα : α < 1) :
    ∀ᶠ z : ℕ in Filter.atTop,
      let X := Real.exp (ρ * (z : ℝ))
      let u := X ^ (1 - α)
      let v := (z : ℝ) / Real.log z
      ∀ (G D : Finset ℕ),
        G ⊆ D →
          Real.exp (c * v) ≤ G.card →
          (∀ d ∈ G, 0 < d ∧ (d : ℝ) ≤ X ^ α) →
          (∀ d ∈ G, u / 2 ≤ thetaInProgressionReal ((d : ℝ) * u) d 1) →
          ⌈u⌉₊ * (64 * ⌊Real.exp (a * v)⌋₊) <
            ∑ d ∈ D, primeCountInProgression ⌊(d : ℝ) * u⌋₊ d 1 := by
  filter_upwards [eventually_absorb_seed_linear hac (256 * ρ),
    Filter.eventually_ge_atTop (1 : ℕ)] with z hgap hz
  intro X u v G D hGD hcard hd ht
  have hlog : Real.log X = ρ * z := Real.log_exp _
  have hX : 1 < X := Real.one_lt_exp_iff.mpr (mul_pos hρ (Nat.cast_pos.mpr hz))
  have hu : 1 ≤ u := Real.one_le_rpow hX.le (sub_nonneg.mpr hα.le)
  have hceil : (⌈u⌉₊ : ℝ) ≤ 2 * u :=
    (Nat.ceil_lt_add_one (zero_le_one.trans hu)).le.trans (by linarith only [hu])
  have hf := Nat.floor_le (Real.exp_pos (a * v)).le
  have hm :=
    mul_le_mul hceil (mul_le_mul_of_nonneg_left hf (by norm_num only : (0 : ℝ) ≤ 64))
      (mul_nonneg (by norm_num only : (0 : ℝ) ≤ 64) (Nat.cast_nonneg _)) (by linarith only [hu])
  have hb := count_sum_of_divisor_theta hα hX G (fun _ => 1) hd ht
  have hsub :=
    Finset.sum_le_sum_of_subset_of_nonneg hGD
      (fun i _ _ => Nat.cast_nonneg (primeCountInProgression ⌊(i : ℝ) * u⌋₊ i 1) (α := ℝ))
  have hmargin : 2 * u * (64 * Real.exp (a * v)) < G.card * (u / 2) / Real.log X := by
    apply (lt_div_iff₀ (Real.log_pos hX)).mpr
    rw [hlog]
    have h := mul_lt_mul_of_pos_right (hgap.trans_le hcard) (show 0 < u / 2 by linarith only [hu])
    dsimp only [v] at *
    linarith only [h]
  exact_mod_cast
    (show
      ((⌈u⌉₊ * (64 * ⌊Real.exp (a * v)⌋₊) : ℕ) : ℝ) <
        ↑(∑ d ∈ D, primeCountInProgression ⌊(d : ℝ) * u⌋₊ d 1)
      by
      simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum] using
        hm.trans_lt (hmargin.trans_le (hb.trans hsub)))

/-- A good family of exponential rate c supplies, at every sufficiently large scale,
a squarefree seed with exactly floor(exp(a z/log z)) prime factors above sixty times
that size. Divisibility of the seed exponent uses only the good divisors of N. -/
theorem eventually_exact_seed_of_good_theta {a c ρ α : ℝ} (ha : 0 < a) (hac : a < c) (hρ : 0 < ρ)
    (hα : α < 1) :
    ∀ᶠ z : ℕ in Filter.atTop,
      let X := Real.exp (ρ * (z : ℝ))
      let u := X ^ (1 - α)
      let v := (z : ℝ) / Real.log z
      let s := ⌊Real.exp (a * v)⌋₊
      ∀ {N : ℕ},
        0 < N →
          ∀ G : Finset ℕ,
            Real.exp (c * v) ≤ G.card →
              (∀ d ∈ G, d ∣ N ∧ (d : ℝ) ≤ X ^ α) →
              (∀ d ∈ G, u / 2 ≤ thetaInProgressionReal ((d : ℝ) * u) d 1) →
              ∃ k L : ℕ,
                0 < k ∧
                  k ≤ ⌈u⌉₊ ∧
                  Squarefree L ∧
                  L.primeFactors.card = s ∧
                  ArithmeticFunction.carmichael L ∣ k * N ∧
                  ∀ p ∈ L.primeFactors, 60 * s < p ∧ p ≤ ⌊X⌋₊ := by
  filter_upwards [eventually_strict_mass_of_good_theta hac hρ hα, eventually_floor_exp_scale_ge ha,
    Filter.eventually_ge_atTop (1 : ℕ)] with z hmass hsz hz
  intro X u v s N hN G hcard hd ht
  have hs : 0 < s := hz.trans hsz
  have hD (d : ℕ) (h : d ∈ G) := And.intro (Nat.pos_of_dvd_of_pos (hd d h).1 hN) (hd d h).2
  have hπ : Nat.primeCounting (60 * s) ≤ 60 * s + 1 := Nat.count_le Nat.Prime
  have hsize : s + Nat.primeCounting (60 * s) ≤ 64 * s := by linarith only [hπ, hs]
  exact
    exact_seed_of_strict_mass (Real.one_lt_exp_iff.mpr (mul_pos hρ (Nat.cast_pos.mpr hz))) G
      (by decide : 0 < 60) hN hD (fun d h => (hd d h).1) (Nat.le_ceil u)
      ((Nat.mul_le_mul_left _ hsize).trans_lt (hmass G G (Finset.Subset.refl _) hcard hD ht))

/-- After halving the rounded seed size and deleting D factors, its nontrivial
divisors outnumber exp(B exp(b z/log z)) for every fixed B and every smaller rate b. -/
theorem eventually_mixed_divisor_growth {a b : ℝ} (hb : 0 < b) (hba : b < a) (B : ℝ) (D : ℕ) :
    ∀ᶠ z : ℕ in Filter.atTop,
      let w := (z : ℝ) / Real.log z
      let t := ⌊Real.exp (a * w)⌋₊
      Real.exp (B * Real.exp (b * w)) < ((2 ^ (t / 2 - D) - 1 : ℕ) : ℝ) := by
  obtain ⟨c, hbc, hca⟩ := exists_between hba
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num only)
  let C := (max B 0 + 2) / Real.log 2
  filter_upwards [eventually_seed_factors_after_loss (hb.trans hbc).le hca (D + 1),
    eventually_floor_exp_scale_ge (sub_pos.mpr hbc),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop C,
    Filter.eventually_ge_atTop (2 : ℕ)] with z hfac hgap hC hz
  intro w t
  have hM : t ≤ 2 * (t / 2 + 1) := by
    rw [Nat.mul_add, Nat.mul_one]
    exact (Nat.div_add_mod t 2).ge.trans (Nat.add_le_add_left (Nat.mod_lt t Nat.zero_lt_two).le _)
  have he := hfac (t / 2 + 1) hM
  rw [Nat.add_sub_add_right] at he
  have hr := (Nat.cast_le (α := ℝ).mpr hgap).trans (Nat.floor_le (Real.exp_pos _).le)
  have hmul := mul_le_mul_of_nonneg_right (hC.trans hr) (Real.exp_pos (b * w)).le
  rw [← Real.exp_add, show (c - b) * w + b * w = c * w by ring] at hmul
  have h := mul_le_mul_of_nonneg_right (hmul.trans he) htwo.le
  have hid : C * Real.exp (b * w) * Real.log 2 = (max B 0 + 2) * Real.exp (b * w) := by
    dsimp only [C]
    rw [mul_right_comm, div_mul_cancel₀ _ htwo.ne']
  rw [hid] at h
  have hw : 0 ≤ w :=
    div_nonneg (Nat.cast_nonneg _)
      (Real.log_nonneg (Nat.one_le_cast.mpr ((by decide : 1 ≤ 2).trans hz)))
  have hE := Real.one_le_exp (mul_nonneg hb.le hw)
  have hB := mul_le_mul_of_nonneg_right (le_max_left B 0) (Real.exp_pos (b * w)).le
  have hh : B * Real.exp (b * w) + 1 < ((t / 2 - D : ℕ) : ℝ) * Real.log 2 := by
    linarith only [h, hB, hE]
  have hpow := Real.exp_lt_exp.mpr hh
  rw [Real.exp_add, Real.exp_natCast_mul, Real.exp_log (by norm_num only : (0 : ℝ) < 2)] at hpow
  have hpos : 0 < (2 : ℕ) ^ (t / 2 - D) := pow_pos (by decide) _
  rw [Nat.cast_sub (Nat.succ_le_of_lt hpos), Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  by_cases hsmall : B * Real.exp (b * w) < 0
  · have hlarge : 0 < t / 2 - D := Nat.cast_pos.mp ((Real.exp_pos _).trans_le he)
    have htwoPow := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_of_lt hlarge)
    have htwoReal : (2 : ℝ) ≤ 2 ^ (t / 2 - D) := by exact_mod_cast htwoPow
    linarith only [htwoReal, Real.exp_lt_one_iff.mpr hsmall]
  · have hE' := Real.one_le_exp (le_of_not_gt hsmall)
    have h2 : 2 ≤ Real.exp 1 := by simpa only [one_add_one_eq_two] using Real.add_one_le_exp (1 : ℝ)
    linarith only [hpow, hE', mul_le_mul_of_nonneg_left h2 (Real.exp_pos (B * Real.exp (b * w))).le]

/-- A bounded exceptional family and the smooth primorial theta estimate give a good
divisor family at every positive rate below entropy, after the logarithmic-square cutoff. -/
theorem good_divisors_of_smooth_theta {r c θ η : ℝ} (hr : 0 < r) (hr₁ : r < 1) (hc : 0 < c)
    (he : c < seedEntropy r) (ht : 0 < θ) (hη : 0 < η) {D : ℕ}
    (hs : ∀ᶠ z : ℕ in Filter.atTop, SmoothPrimorialTheta (r / θ + η) θ D z) :
    ∀ᶠ z : ℕ in Filter.atTop,
      let X := Real.exp ((r / θ + η) * (z : ℝ))
      let u := X ^ (1 - θ)
      let N := (NumberTheory.PrimeProducts.primeSetLE z).prod id
      ∃ G : Finset ℕ,
        Real.exp (c * (z / Real.log z)) ≤ G.card ∧
          (∀ d ∈ G, d ∣ N ∧ (d : ℝ) ≤ X ^ θ) ∧
          ∀ d ∈ G, u / 2 ≤ thetaInProgressionReal ((d : ℝ) * u) d 1 := by
  have hρ := add_pos (div_pos hr ht) hη
  filter_upwards [hs, eventually_exceptional_seed_budget hr hr₁ hc he ht hη D,
    eventually_smooth_cutoff_le hc, eventually_floor_exp_scale_ge hc,
    Filter.eventually_ge_atTop (1 : ℕ),
    ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hρ).eventually_ge_atTop 1] with z hθ
    hbudget hcut hfloor hz hlog
  intro X u N
  obtain ⟨E, hE, heE, hθ⟩ := hθ
  let q := ⌊Real.exp (Real.log (z : ℝ) ^ 2)⌋₊
  let T := ⌊Real.exp (c * (z / Real.log z))⌋₊
  let F := exceptionalFreePartForModulus N E 1
  let G := largeRestrictedDivisors F ⌊X ^ θ⌋₊ q
  have hN := (NumberTheory.PrimeProducts.primeProductLE_pos z).ne'
  have hsq := (NumberTheory.PrimeProducts.primeProductLE_data z).1
  have hF := exceptionalFreePartForModulus_properties N E 1 hN hsq
  have hmem (d : ℕ) (hd : d ∈ G) := (mem_largeRestrictedDivisors hF.1.ne_zero).mp hd
  have hdN (d : ℕ) (hd : d ∈ G) := (hmem d hd).1.trans hF.2.2.1
  have hsize (d : ℕ) (hd : d ∈ G) : (d : ℝ) ≤ X ^ θ :=
    (Nat.cast_le.mpr (hmem d hd).2.1).trans (Nat.floor_le (Real.rpow_nonneg (Real.exp_pos _).le _))
  refine ⟨G, ?_, fun d hd => ⟨hdN d hd, hsize d hd⟩, ?_⟩
  · have hm := hbudget E hE T q (Nat.floor_le (Real.exp_pos _).le) hcut
    have hsub :=
      Nat.sub_le_iff_le_add.mp (restrictedDivisors_card_sub_threshold_le_large F ⌊X ^ θ⌋₊ q)
    have hsum := Nat.cast_le (α := ℝ).mpr hsub
    simp only [Nat.cast_add, Nat.cast_one] at hsum
    change 4 * (T : ℝ) * Real.log X + _ < _ at hm
    change 1 ≤ (r / θ + η) * (z : ℝ) at hlog
    have hl : 1 ≤ Real.log X := (Real.log_exp _).symm ▸ hlog
    have hT : (1 : ℝ) ≤ T := Nat.one_le_cast.mpr (hz.trans hfloor)
    have hprod := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) T)
    have htR := Nat.lt_floor_add_one (Real.exp (c * (z / Real.log z)))
    change _ < (T : ℝ) + 1 at htR
    change _ ≤ (G.card : ℝ) + _ at hsum
    linarith only [htR, hprod, hT, hm, hsum]
  · intro d hd
    have hq := (Finset.mem_filter.mp hd).2
    apply hθ d hq (hdN d hd) (fun p hp => primorial_factor_log_sq (hdN d hd) hq hp) (hsize d hd)
    simpa only [mul_one] using
      exceptionalFreePartForModulus_divisors_avoid N E 1 hN hsq heE
        (fun e hm h => (not_le_of_gt (heE e hm)) (Nat.le_of_dvd Nat.one_pos h))
        (Nat.coprime_one_right N) d (hmem d hd).1

end PseudoPrime.AnalyticNumberTheory.AGP
