/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.AGP.TupleSieveDiagonal
import PseudoPrime.AnalyticNumberTheory.AGP.LarsenSmoothPrimes
import PseudoPrime.AnalyticNumberTheory.Arithmetic.PrimeFactors
import Mathlib.Analysis.PSeries

/-! # Uniform Euler error bounds for the Maynard diagonal -/

namespace PseudoPrime.AnalyticNumberTheory.AGP

/-- Separate the square-reciprocal contribution from the primes where
only one reciprocal is available. The bound is independent of the size
of the common prime set. -/
private theorem euler_recip_sum_le (P E : Finset ℕ) (w : ℕ → ℝ) (hw : ∀ p, 0 ≤ w p)
    (hs : Summable fun p : ℕ ↦ w p / (p : ℝ) ^ 2) :
    (∑ p ∈ P, w p * (1 / (p : ℝ)) ^ (if p ∈ E then 1 else 2)) ≤
      (∑' p : ℕ, w p / (p : ℝ) ^ 2) + ∑ p ∈ E, w p / p := by
  have h0 (p : ℕ) : 0 ≤ w p / (p : ℝ) := div_nonneg (hw p) (Nat.cast_nonneg p)
  have h2 (p : ℕ) : 0 ≤ w p / (p : ℝ) ^ 2 := div_nonneg (hw p) (sq_nonneg _)
  calc
    _ ≤ ∑ p ∈ P, (w p / (p : ℝ) ^ 2 + if p ∈ E then w p / p else 0) := by
      refine Finset.sum_le_sum fun p _ ↦ ?_
      by_cases h : p ∈ E
      · simp only [ite_eq_left h, pow_one, mul_one_div]
        exact le_add_of_nonneg_left (h2 p)
      · simp only [ite_eq_right h, one_div_pow, mul_one_div, add_zero, le_rfl]
    _ = (∑ p ∈ P, w p / (p : ℝ) ^ 2) + ∑ p ∈ P.filter (· ∈ E), w p / p := by
      rw [Finset.sum_add_distrib, Finset.sum_filter]
    _ ≤ _ := add_le_add (hs.sum_le_tsum P (fun p _ ↦ h2 p))
      (Finset.sum_le_sum_of_subset_of_nonneg
        (fun _ hp ↦ (Finset.mem_filter.mp hp).2) (fun p _ _ ↦ h0 p))

/-- A common upper bound for the local absolute masses of the corrections
also bounds the signed Euler product. The comparison holds for any
exceptional set whose complement has the generic root count. -/
private theorem maynard_euler_product_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : ι → ℕ) (W : ℕ) (hAB : ∀ i, (A i).Coprime (B i))
    (P E : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (hE : ∀ p, p.Prime → p ∉ E → 2 * Fintype.card ι < p ∧ W.Coprime p ∧
      ¬ p ∣ affineRootBadProduct Finset.univ A B) :
    let C : ℝ := 3 ^ Fintype.card ι * (1 + 2 * (Fintype.card ι : ℝ))
    let J := ∏ p : ↥P, (1 + ∑ i, maynardEulerAlpha A B W p.val i) *
      (1 - (1 : ℝ) / p.val) ^ Fintype.card ι
    |J| ≤ Real.exp (∑ p : ↥P, C * (1 / (p.val : ℝ)) ^ (if p.val ∉ E then 2 else 1)) := by
  intro C J
  let D := Fintype.piFinset (fun _ : ι ↦ Finset.range 3)
  let c (p : ↥P) (v : ι → ℕ) :=
    squarefreeEulerCorrection (1 / (p.val : ℝ)) (maynardEulerAlpha A B W p.val) v
  let δ (p : ↥P) := C * (1 / (p.val : ℝ)) ^ (if p.val ∉ E then 2 else 1)
  have hJ : J = ∏ p, ∑ v ∈ D, c p v :=
    Finset.prod_congr rfl fun p _ ↦ (squarefree_euler_correction_mass _ _).symm
  rw [hJ, Finset.abs_prod, Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun p _ ↦ ?_
  have hz : (0 : ι → ℕ) ∈ D := Fintype.mem_piFinset.mpr fun _ ↦
    Finset.mem_range.mpr (by decide : 0 < 3)
  have h0 : c p 0 = 1 := squarefree_euler_correction_one _ _
  calc
    _ ≤ ∑ v ∈ D, |c p v| := Finset.abs_sum_le_sum_abs _ _
    _ = 1 + ∑ v ∈ D.erase 0, |c p v| := by
      rw [← Finset.add_sum_erase D (fun v ↦ |c p v|) hz, h0, abs_one]
    _ ≤ 1 + δ p := by
      have hp := hP _ p.property
      exact add_le_add_right (maynard_euler_variation_le A B W hp hAB (p.val ∉ E) (hE _ hp)) _
    _ ≤ Real.exp (δ p) := by rw [add_comm]; exact Real.add_one_le_exp _

/-- The two sums that control the Euler correction are bounded uniformly
by an absolutely convergent series plus reciprocal costs over the
exceptional primes. -/
private theorem euler_moment_sums_le {P : Finset ℕ} (E : Finset ℕ) (k : ℕ) :
    let C : ℝ := 3 ^ k * (1 + 2 * (k : ℝ))
    let δ (p : ↥P) := C * (1 / (p.val : ℝ)) ^ (if p.val ∉ E then 2 else 1)
    let S := C * ((∑' p : ℕ, 1 / (p : ℝ) ^ 2) + ∑ p ∈ E, 1 / (p : ℝ))
    let T := (2 * k * C) * ((∑' p : ℕ, Real.log p / (p : ℝ) ^ 2) +
      ∑ p ∈ E, Real.log p / (p : ℝ))
    (∑ p, δ p) ≤ S ∧ (∑ p, (2 * k * Real.log p.val) * δ p) ≤ T := by
  intro C δ S T
  have hc : 0 ≤ C := mul_nonneg (pow_nonneg (by norm_num only) _)
    (add_nonneg zero_le_one (mul_nonneg zero_le_two (Nat.cast_nonneg _)))
  have hsg : Summable (fun p : ℕ ↦ (1 : ℝ) / (p : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)
  constructor
  · have h := euler_recip_sum_le P E (fun _ ↦ 1)
      (fun _ ↦ zero_le_one) hsg
    simp only [one_mul] at h
    have hh (p : ℕ) : (if p ∉ E then 2 else 1) = if p ∈ E then 1 else 2 := by
      by_cases hp : p ∈ E <;> simp only [hp, not_true_eq_false, not_false_eq_true,
        ite_false, ite_true]
    dsimp only [δ, S]
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ hc
    calc
      _ = ∑ p ∈ P, (1 / (p : ℝ)) ^ (if p ∉ E then 2 else 1) := Finset.sum_coe_sort P _
      _ ≤ _ := by simp only [hh]; exact h
  · have h := euler_recip_sum_le P E (fun p ↦ Real.log p) Real.log_natCast_nonneg
      log_div_sq_summable
    dsimp only [δ, T]
    have he (p : ↥P) :
        (2 * k * Real.log p.val) * (C * (1 / (p.val : ℝ)) ^ (if p.val ∉ E then 2 else 1)) =
          (2 * k * C) * (Real.log p.val * (1 / (p.val : ℝ)) ^ (if p.val ∉ E then 2 else 1)) := by
      ring
    simp only [he, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg
      (mul_nonneg zero_le_two (Nat.cast_nonneg _)) hc)
    calc
      _ = ∑ p ∈ P, Real.log p * (1 / (p : ℝ)) ^ (if p ∉ E then 2 else 1) :=
        Finset.sum_coe_sort P _
      _ ≤ _ := by
        refine (Finset.sum_congr rfl fun p _ ↦ ?_).trans_le h
        by_cases hp : p ∈ E <;> simp only [hp, not_true_eq_false, not_false_eq_true,
          ite_false, ite_true]

/-- The normalized diagonal has an error budget uniform in the cutoff
and affine forms. Only reciprocal sums over the specified exceptional
primes remain; the two other sums are absolute constants. -/
public theorem maynard_diagonal_exception_error {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ∃ K L : NNReal, ∀ (A B : ι → ℕ) {W : ℕ}, (∀ i, (A i).Coprime (B i)) →
      ∀ (E : Finset ℕ), (∀ p, p.Prime → p ∉ E → 2 * Fintype.card ι < p ∧ W.Coprime p ∧
        ¬ p ∣ affineRootBadProduct Finset.univ A B) →
      ∀ {S₀ T₀ : ℝ}, (∑ p ∈ E, 1 / (p : ℝ)) ≤ S₀ →
      (∑ p ∈ E, Real.log p / (p : ℝ)) ≤ T₀ →
      ∀ N : ℕ, 0 < N →
      let R := N + 1
      let P := (Finset.range (R + 1)).filter Nat.Prime
      let k := Fintype.card ι
      let C : ℝ := 3 ^ k * (1 + 2 * (k : ℝ))
      let S := C * ((∑' p : ℕ, 1 / (p : ℝ) ^ 2) + S₀)
      let T := (2 * k * C) * ((∑' p : ℕ, Real.log p / (p : ℝ) ^ 2) + T₀)
      let t := 1 / Real.log R
      let J := ∏ p ∈ P, (1 + ∑ i, maynardEulerAlpha A B W p i) *
        (1 - (1 : ℝ) / p) ^ k
      |(∑ r ∈ maynardAffineInput A B W R, maynardLogSample R r ^ 2 /
          (sieveLocalDenom (affineSieveRootCount Finset.univ A B) (∏ i, r i) : ℝ)) /
          (Real.log R) ^ k - J * maynardProfileIntegral ι| ≤
        Real.exp S * ((K : ℝ) * t * T * (1 + t) ^ k +
          (((1 + t) ^ k - 1) + (L : ℝ) * t)) := by
  obtain ⟨K, L, hKL⟩ := maynard_diagonal_euler_integral_uniform (ι := ι)
  refine ⟨K, L, ?_⟩
  intro A B W hAB E hE S₀ T₀ hS₀ hT₀ N hN R P k C S T t J
  let δ (p : ↥P) := C * (1 / (p.val : ℝ)) ^ (if p.val ∉ E then 2 else 1)
  let j := ∏ p : ↥P, (1 + ∑ i, maynardEulerAlpha A B W p.val i) *
    (1 - (1 : ℝ) / p.val) ^ k
  let M := (1 + t) ^ k
  let U := (M - 1) + (L : ℝ) * t
  let V := ∑ p, (2 * k * Real.log p.val) * δ p
  have hP : ∀ p ∈ P, p.Prime := fun _ hp ↦ (Finset.mem_filter.mp hp).2
  have hcover : ∀ p, p.Prime → p ≤ N + 1 → p ∈ P := fun _ hp hp' ↦
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hp'), hp⟩
  have h0 : 0 ≤ t := one_div_nonneg.mpr (Real.log_natCast_nonneg R)
  have hU : 0 ≤ U := add_nonneg (sub_nonneg.mpr (one_le_pow₀ (le_add_of_nonneg_right h0)))
    (mul_nonneg L.coe_nonneg h0)
  have hV : 0 ≤ V := Finset.sum_nonneg fun p _ ↦
    mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _))
      (Real.log_natCast_nonneg _))
      (mul_nonneg (mul_nonneg (pow_nonneg (by norm_num only) _)
        (add_nonneg zero_le_one (mul_nonneg zero_le_two (Nat.cast_nonneg _))))
        (pow_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg _)) _))
  obtain ⟨hS, hT⟩ := euler_moment_sums_le (P := P) E k
  have hC : 0 ≤ C := mul_nonneg (pow_nonneg (by norm_num only) _)
    (add_nonneg zero_le_one (mul_nonneg zero_le_two (Nat.cast_nonneg _)))
  have hS' : Real.exp (∑ p, δ p) ≤ Real.exp S := Real.exp_le_exp.mpr
    (hS.trans (mul_le_mul_of_nonneg_left (add_le_add_right hS₀ _) hC))
  have hT' : V ≤ T := hT.trans (mul_le_mul_of_nonneg_left (add_le_add_right hT₀ _)
    (mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _)) hC))
  have hj : |j| ≤ Real.exp S := (maynard_euler_product_le A B W hAB P E hP hE).trans hS'
  have he : j = J := Finset.prod_coe_sort P (fun p : ℕ ↦
    (1 + ∑ i, maynardEulerAlpha A B W p i) * (1 - (1 : ℝ) / p) ^ k)
  have hraw := hKL A B W hAB P hP (fun p ↦ p.Prime ∧ p ∉ E)
    (fun p hp ↦ hE p hp.1 hp.2) N hN hcover
  have hpE (p : ↥P) : (p.val.Prime ∧ p.val ∉ E) ↔ p.val ∉ E := and_iff_right (hP _ p.property)
  simp only [hpE] at hraw
  change |_ - j * _| ≤ (K : ℝ) * t * (Real.exp (∑ p, δ p) * V) * M + |j| * U at hraw
  rw [he] at hraw hj
  have hmain : (K : ℝ) * t * (Real.exp (∑ p, δ p) * V) * M ≤
      (K : ℝ) * t * (Real.exp S * T) * M :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul hS' hT' hV (Real.exp_pos _).le) (mul_nonneg K.coe_nonneg h0))
      (pow_nonneg (add_nonneg zero_le_one h0) _)
  exact (hraw.trans (add_le_add hmain (mul_le_mul_of_nonneg_right hj hU))).trans_eq (by ring)

/-- Split a weighted exceptional-prime sum at a positive cutoff. Above
the cutoff, each prime is charged to the logarithm of the common
dividend, scaled by the inverse cutoff. -/
private theorem exceptional_recip_sum_le (E : Finset ℕ) {Q H : ℕ} (hQ : Q ≠ 0)
    (hH : 0 < H) (hE : ∀ p ∈ E, p.Prime) (hd : ∀ p ∈ E, H < p → p ∣ Q)
    (w : ℕ → ℝ) (hw : ∀ p, 0 ≤ w p) {c : ℝ} (hc : 0 ≤ c)
    (hcost : ∀ p, H < p → w p ≤ c * Real.log p) :
    let small := (Finset.range (H + 1)).filter Nat.Prime
    (∑ p ∈ E, w p / (p : ℝ)) ≤
      (∑ p ∈ small, w p / (p : ℝ)) + c * (Real.log Q / (H : ℝ)) := by
  intro small
  let lo := E.filter (· ≤ H)
  let hi := E.filter (fun p ↦ ¬ p ≤ H)
  have hl : lo ⊆ small := fun p hp ↦ Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hp).2),
      hE p (Finset.mem_filter.mp hp).1⟩
  have hh : hi ⊆ Q.primeFactors := fun p hp ↦
    have h := Finset.mem_filter.mp hp
    Nat.mem_primeFactors.mpr ⟨hE p h.1, hd p h.1 (lt_of_not_ge h.2), hQ⟩
  have hm : (∑ p ∈ hi, Real.log p) ≤ Real.log Q :=
    (Finset.sum_le_sum_of_subset_of_nonneg hh (fun p _ _ ↦ Real.log_natCast_nonneg p)).trans
      (Arithmetic.sum_log_primeFactors_le_log hQ)
  rw [← Finset.sum_filter_add_sum_filter_not E (· ≤ H)]
  change (∑ p ∈ lo, w p / (p : ℝ)) + ∑ p ∈ hi, w p / (p : ℝ) ≤ _
  refine add_le_add (Finset.sum_le_sum_of_subset_of_nonneg hl
    (fun p _ _ ↦ div_nonneg (hw p) (Nat.cast_nonneg _))) ?_
  calc
    _ ≤ ∑ p ∈ hi, c * Real.log p / (H : ℝ) := by
      refine Finset.sum_le_sum fun p hp ↦ ?_
      have h := lt_of_not_ge (Finset.mem_filter.mp hp).2
      exact (div_le_div_of_nonneg_right (hcost p h) (Nat.cast_nonneg _)).trans
        (div_le_div_of_nonneg_left (mul_nonneg hc (Real.log_natCast_nonneg _))
          (Nat.cast_pos.mpr hH) (Nat.cast_le.mpr h.le))
    _ = c * ((∑ p ∈ hi, Real.log p) / (H : ℝ)) := by
      simp only [mul_div_assoc, ← Finset.mul_sum, ← Finset.sum_div]
    _ ≤ _ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hm (Nat.cast_nonneg _)) hc

/-- For the affine sieve, every exceptional prime either is at most
twice the number of forms or divides the auxiliary modulus times the
slope and determinant product. Split both costs at any larger cutoff. -/
public theorem maynard_exceptional_prime_bounds {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : ι → ℕ) {W H : ℕ}
    (hW : W ≠ 0) (hA : affineRootBadProduct Finset.univ A B ≠ 0)
    (hH : 1 < H) (hk : 2 * Fintype.card ι ≤ H) :
    let Q := W * affineRootBadProduct Finset.univ A B
    let E := ((Finset.range (2 * Fintype.card ι + 1)).filter Nat.Prime) ∪ Q.primeFactors
    let small := (Finset.range (H + 1)).filter Nat.Prime
    (∀ p, p.Prime → p ∉ E → 2 * Fintype.card ι < p ∧ W.Coprime p ∧
      ¬ p ∣ affineRootBadProduct Finset.univ A B) ∧
    (∑ p ∈ E, 1 / (p : ℝ)) ≤ (∑ p ∈ small, 1 / (p : ℝ)) +
      (Real.log Q / H) / Real.log H ∧
    (∑ p ∈ E, Real.log p / (p : ℝ)) ≤ (∑ p ∈ small, Real.log p / (p : ℝ)) +
      Real.log Q / H := by
  intro Q E small
  have hQ : Q ≠ 0 := mul_ne_zero hW hA
  have hpE (p : ℕ) (hp : p ∈ E) : p.Prime :=
    (Finset.mem_union.mp hp).elim (fun h ↦ (Finset.mem_filter.mp h).2)
      Nat.prime_of_mem_primeFactors
  have hdiv (p : ℕ) (hp : p ∈ E) (hlt : H < p) : p ∣ Q := by
    rcases Finset.mem_union.mp hp with h | h
    · exact ((Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp h).1)).trans hk
        |>.not_gt hlt).elim
    · exact Nat.dvd_of_mem_primeFactors h
  refine ⟨?_, ?_, ?_⟩
  · intro p hp hn
    have hnQ : ¬ p ∣ Q := fun hd ↦ hn
      (Finset.mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hp, hd, hQ⟩))
    refine ⟨lt_of_not_ge (fun h ↦ hn (Finset.mem_union_left _
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le h), hp⟩))), ?_, ?_⟩
    · exact (hp.coprime_iff_not_dvd.mpr (fun hd ↦ hnQ (dvd_mul_of_dvd_left hd _))).symm
    · exact fun hd ↦ hnQ (dvd_mul_of_dvd_right hd _)
  · have hlog := Real.log_pos (Nat.one_lt_cast.mpr hH)
    have hcost (p : ℕ) (hp : H < p) : (1 : ℝ) ≤ (1 / Real.log H) * Real.log p := by
      rw [one_div_mul_eq_div, le_div_iff₀ hlog, one_mul]
      exact Real.log_le_log (Nat.cast_pos.mpr (Nat.zero_lt_of_lt hH)) (Nat.cast_le.mpr hp.le)
    have h := exceptional_recip_sum_le E hQ (Nat.zero_lt_of_lt hH) hpE hdiv
      (fun _ ↦ 1) (fun _ ↦ zero_le_one) (one_div_nonneg.mpr hlog.le) hcost
    simpa only [one_div_mul_eq_div] using h
  · have h := exceptional_recip_sum_le E hQ (Nat.zero_lt_of_lt hH) hpE hdiv
      (fun p ↦ Real.log p) Real.log_natCast_nonneg zero_le_one
      (fun p _ ↦ (one_mul (Real.log p)).ge)
    simpa only [one_mul] using h

/-- The uniform diagonal comparison with its two exceptional-prime
costs bounded by a cutoff prefix and the logarithm of the affine
exceptional product. The cutoff may vary with the affine data. -/
public theorem maynard_diagonal_modulus_error {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ∃ K L : NNReal, ∀ (A B : ι → ℕ) {W H : ℕ}, (∀ i, (A i).Coprime (B i)) →
      W ≠ 0 → affineRootBadProduct Finset.univ A B ≠ 0 →
      1 < H → 2 * Fintype.card ι ≤ H →
      ∀ N : ℕ, 0 < N →
      let R := N + 1
      let P := (Finset.range (R + 1)).filter Nat.Prime
      let k := Fintype.card ι
      let C : ℝ := 3 ^ k * (1 + 2 * (k : ℝ))
      let Q := W * affineRootBadProduct Finset.univ A B
      let small := (Finset.range (H + 1)).filter Nat.Prime
      let S := C * ((∑' p : ℕ, 1 / (p : ℝ) ^ 2) +
        ((∑ p ∈ small, 1 / (p : ℝ)) + (Real.log Q / H) / Real.log H))
      let T := (2 * k * C) * ((∑' p : ℕ, Real.log p / (p : ℝ) ^ 2) +
        ((∑ p ∈ small, Real.log p / (p : ℝ)) + Real.log Q / H))
      let t := 1 / Real.log R
      let J := ∏ p ∈ P, (1 + ∑ i, maynardEulerAlpha A B W p i) *
        (1 - (1 : ℝ) / p) ^ k
      |(∑ r ∈ maynardAffineInput A B W R, maynardLogSample R r ^ 2 /
          (sieveLocalDenom (affineSieveRootCount Finset.univ A B) (∏ i, r i) : ℝ)) /
          (Real.log R) ^ k - J * maynardProfileIntegral ι| ≤
        Real.exp S * ((K : ℝ) * t * T * (1 + t) ^ k +
          (((1 + t) ^ k - 1) + (L : ℝ) * t)) := by
  obtain ⟨K, L, h⟩ := maynard_diagonal_exception_error (ι := ι)
  refine ⟨K, L, ?_⟩
  intro A B W H hAB hW hA hH hk
  obtain ⟨hgood, hS, hT⟩ := maynard_exceptional_prime_bounds A B hW hA hH hk
  exact h A B hAB _ hgood hS hT

/-- For sufficiently large auxiliary cutoffs, the two exceptional
prime costs are bounded by Mertens' prefix estimate and the logarithm
of the affine exceptional product. All three constants are independent
of the varying affine data and both cutoffs. -/
public theorem maynard_diagonal_mertens_error {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ∃ K L : NNReal, ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ H : ℕ in Filter.atTop,
      ∀ (A B : ι → ℕ) {W : ℕ}, (∀ i, (A i).Coprime (B i)) →
      W ≠ 0 → affineRootBadProduct Finset.univ A B ≠ 0 →
      ∀ N : ℕ, 0 < N →
      let R := N + 1
      let P := (Finset.range (R + 1)).filter Nat.Prime
      let k := Fintype.card ι
      let C : ℝ := 3 ^ k * (1 + 2 * (k : ℝ))
      let Q := W * affineRootBadProduct Finset.univ A B
      let m := Real.log (Real.log H) + M
      let S := C * ((∑' p : ℕ, 1 / (p : ℝ) ^ 2) +
        (m + (Real.log Q / H) / Real.log H))
      let T := (2 * k * C) * ((∑' p : ℕ, Real.log p / (p : ℝ) ^ 2) +
        (Real.log H * m + Real.log Q / H))
      let t := 1 / Real.log R
      let J := ∏ p ∈ P, (1 + ∑ i, maynardEulerAlpha A B W p i) *
        (1 - (1 : ℝ) / p) ^ k
      |(∑ r ∈ maynardAffineInput A B W R, maynardLogSample R r ^ 2 /
          (sieveLocalDenom (affineSieveRootCount Finset.univ A B) (∏ i, r i) : ℝ)) /
          (Real.log R) ^ k - J * maynardProfileIntegral ι| ≤
        Real.exp S * ((K : ℝ) * t * T * (1 + t) ^ k +
          (((1 + t) ^ k - 1) + (L : ℝ) * t)) := by
  obtain ⟨K, L, h⟩ := maynard_diagonal_exception_error (ι := ι)
  obtain ⟨M, hM, hp⟩ := prime_recip_prefix_eventually_le
  refine ⟨K, L, M, hM, ?_⟩
  filter_upwards [hp, Filter.eventually_gt_atTop (1 : ℕ),
    Filter.eventually_ge_atTop (2 * Fintype.card ι)] with H hp hH hk
  intro A B W hAB hW hA
  obtain ⟨hgood, hS, hT⟩ := maynard_exceptional_prime_bounds A B hW hA hH hk
  have hl : 0 ≤ Real.log H := Real.log_natCast_nonneg _
  have hw :
      (∑ p ∈ (Finset.range (H + 1)).filter Nat.Prime, Real.log p / (p : ℝ)) ≤
        Real.log H * (Real.log (Real.log H) + M) := by
    calc
      _ ≤ ∑ p ∈ (Finset.range (H + 1)).filter Nat.Prime, Real.log H * (1 / (p : ℝ)) := by
        refine Finset.sum_le_sum fun p hm ↦ ?_
        rw [mul_one_div]
        have ⟨hph, hprime⟩ := Finset.mem_filter.mp hm
        exact div_le_div_of_nonneg_right (Real.log_le_log (Nat.cast_pos.mpr hprime.pos)
          (Nat.cast_le.mpr (Nat.le_of_lt_succ (Finset.mem_range.mp hph)))) (Nat.cast_nonneg _)
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left hp hl
  exact h A B hAB _ hgood (hS.trans (add_le_add_left hp _)) (hT.trans (add_le_add_left hw _))

end PseudoPrime.AnalyticNumberTheory.AGP
