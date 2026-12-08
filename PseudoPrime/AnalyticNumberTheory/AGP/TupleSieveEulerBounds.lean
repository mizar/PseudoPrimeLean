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
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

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
public theorem euler_moment_sums_le {P : Finset ℕ} (E : Finset ℕ) (k : ℕ) :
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

/-- A bound for the prime reciprocal prefix gives a logarithmically
weighted bound by comparing each logarithm with that of the cutoff. -/
public theorem prime_recip_log_prefix_le {H : ℕ} {u : ℝ}
    (hu : (∑ p ∈ (Finset.range (H + 1)).filter Nat.Prime, 1 / (p : ℝ)) ≤ u) :
    (∑ p ∈ (Finset.range (H + 1)).filter Nat.Prime, Real.log p / (p : ℝ)) ≤ Real.log H * u := by
  calc
    _ ≤ ∑ p ∈ (Finset.range (H + 1)).filter Nat.Prime, Real.log H * (1 / (p : ℝ)) := by
      refine Finset.sum_le_sum fun p hm ↦ ?_
      rw [mul_one_div]
      have ⟨hph, hprime⟩ := Finset.mem_filter.mp hm
      exact div_le_div_of_nonneg_right (Real.log_le_log (Nat.cast_pos.mpr hprime.pos)
        (Nat.cast_le.mpr (Nat.le_of_lt_succ (Finset.mem_range.mp hph)))) (Nat.cast_nonneg _)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hu (Real.log_natCast_nonneg _)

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
  have hw := prime_recip_log_prefix_le hp
  exact h A B hAB _ hgood (hS.trans (add_le_add_left hp _)) (hT.trans (add_le_add_left hw _))

/-- At a prime with the generic root count, the normalized local factor
is at least one by Bernoulli's inequality. -/
private theorem maynard_euler_good_ge_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : ι → ℕ) (W : ℕ) {p : ℕ} (hp : p.Prime) (hAB : ∀ i, (A i).Coprime (B i))
    (hl : 2 * Fintype.card ι < p) (hW : W.Coprime p)
    (hb : ¬ p ∣ affineRootBadProduct Finset.univ A B) :
    1 ≤ (1 + ∑ i, maynardEulerAlpha A B W p i) * (1 - (1 : ℝ) / p) ^ Fintype.card ι := by
  let k : ℝ := Fintype.card ι
  have hk : 0 ≤ k := Nat.cast_nonneg _
  have hp' : 0 < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hbig : 2 * k < p := by dsimp only [k]; exact_mod_cast hl
  have hd : 0 < (p : ℝ) - k := by linarith only [hbig, hk]
  have hx : 0 ≤ 1 - (1 : ℝ) / p := sub_nonneg.mpr
    (div_le_one_of_le₀ (Nat.one_le_cast.mpr hp.one_le) hp'.le)
  have hs : (∑ i, maynardEulerAlpha A B W p i) = k / ((p : ℝ) - k) := by
    simp only [maynard_euler_alpha_good A B W hp hAB hl hW hb,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div, k]
  have hr : 1 + k / ((p : ℝ) - k) = (p : ℝ) / ((p : ℝ) - k) := by
    rw [← div_self hd.ne', ← add_div]
    congr 1
    ring
  rw [hs, hr, div_mul_eq_mul_div, le_div_iff₀ hd, one_mul]
  have hb' := one_add_mul_sub_le_pow (show (-1 : ℝ) ≤ 1 - (1 : ℝ) / p from
    (by norm_num only : (-1 : ℝ) ≤ 0).trans hx) (Fintype.card ι)
  have h := mul_le_mul_of_nonneg_left hb' hp'.le
  have hcancel : (p : ℝ) * (1 + k * (1 - (1 : ℝ) / p - 1)) = p - k := by
    field_simp [hp'.ne']
    ring
  exact hcancel ▸ h

/-- A reciprocal-prime harmonic factor admits a logarithmic lower
bound. The elementary inequality `log y ≤ y-1` is applied to its
reciprocal and the denominator is at least one half. -/
public theorem prime_harmonic_pow_lower {p : ℕ} (hp : p.Prime) (k : ℕ) :
    Real.exp (-(2 * (k : ℝ) * (1 / (p : ℝ)))) ≤ (1 - (1 : ℝ) / p) ^ k := by
  let x := (1 : ℝ) / p
  have hp' : 0 < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hx : 0 ≤ x := one_div_nonneg.mpr hp'.le
  have hx' : x ≤ 1 / 2 := (div_le_div_iff₀ hp' (by norm_num only)).mpr (by
    rw [one_mul, one_mul]; exact_mod_cast hp.two_le)
  have hy : 0 < 1 - x := by linarith only [hx']
  have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr hy)
  rw [Real.log_inv, ← one_div] at hl
  have he : 1 / (1 - x) - 1 = x / (1 - x) := by
    calc
      _ = 1 / (1 - x) - (1 - x) / (1 - x) := by rw [div_self hy.ne']
      _ = _ := by rw [← sub_div]; congr 1; ring
  have hd : x / (1 - x) ≤ 2 * x := by
    apply (div_le_iff₀ hy).mpr
    have h : (1 : ℝ) ≤ 2 * (1 - x) := by linarith only [hx']
    nlinarith only [mul_le_mul_of_nonneg_right h hx]
  have hl' : -(2 * x) ≤ Real.log (1 - x) := by linarith only [hl, he, hd]
  calc
    _ ≤ Real.exp ((k : ℝ) * Real.log (1 - x)) :=
      Real.exp_le_exp.mpr (by
        rw [show -(2 * (k : ℝ) * x) = (k : ℝ) * -(2 * x) by ring]
        exact mul_le_mul_of_nonneg_left hl' (Nat.cast_nonneg _))
    _ = _ := by rw [← Real.log_pow, Real.exp_log (pow_pos hy _)]

/-- Every local factor is positive and the product can decrease only at
exceptional primes. Their reciprocal sum controls its total decrease. -/
public theorem maynard_euler_product_lower {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : ι → ℕ) (W : ℕ) (hAB : ∀ i, (A i).Coprime (B i))
    (P E : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (hE : ∀ p, p.Prime → p ∉ E → 2 * Fintype.card ι < p ∧ W.Coprime p ∧
      ¬ p ∣ affineRootBadProduct Finset.univ A B)
    {s : ℝ} (hs : (∑ p ∈ E, (1 : ℝ) / p) ≤ s) :
    Real.exp (-(2 * (Fintype.card ι : ℝ) * s)) ≤
      ∏ p ∈ P, (1 + ∑ i, maynardEulerAlpha A B W p i) *
        (1 - (1 : ℝ) / p) ^ Fintype.card ι := by
  let k : ℝ := Fintype.card ι
  let w (p : ℕ) : ℝ := if p ∈ E then 1 / (p : ℝ) else 0
  have hw : (∑ p ∈ P, w p) ≤ s := by
    dsimp only [w]
    rw [← Finset.sum_filter]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (fun _ hp ↦ (Finset.mem_filter.mp hp).2)
      (fun p _ _ ↦ one_div_nonneg.mpr (Nat.cast_nonneg p))).trans hs
  calc
    _ ≤ Real.exp (-(2 * k * ∑ p ∈ P, w p)) := Real.exp_le_exp.mpr
      (neg_le_neg (mul_le_mul_of_nonneg_left hw (mul_nonneg zero_le_two (Nat.cast_nonneg _))))
    _ = ∏ p ∈ P, Real.exp (-(2 * k * w p)) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum]
    _ ≤ _ := by
      refine Finset.prod_le_prod₀ (fun p _ ↦ (Real.exp_pos _).le) fun p hp ↦ ?_
      have hp' := hP p hp
      by_cases h : p ∈ E
      · dsimp only [w]
        rw [ite_eq_left h]
        refine (prime_harmonic_pow_lower hp' _).trans ?_
        have hα : 0 ≤ ∑ i, maynardEulerAlpha A B W p i := Finset.sum_nonneg fun i _ ↦
          (maynard_euler_alpha_bounds A B W hp' hAB i).1
        have hpow : 0 ≤ (1 - (1 : ℝ) / p) ^ Fintype.card ι :=
          pow_nonneg (sub_nonneg.mpr (div_le_one_of_le₀ (Nat.one_le_cast.mpr hp'.one_le)
            (Nat.cast_nonneg p))) _
        have h1 : (1 : ℝ) ≤ 1 + ∑ i, maynardEulerAlpha A B W p i := le_add_of_nonneg_right hα
        simpa only [one_mul] using mul_le_mul_of_nonneg_right h1 hpow
      · dsimp only [w]
        rw [ite_eq_right h, mul_zero, neg_zero, Real.exp_zero]
        obtain ⟨hl, hW, hb⟩ := hE p hp' h
        exact maynard_euler_good_ge_one A B W hp' hAB hl hW hb

/-- Divide the diagonal comparison by its positive finite Euler
product. The reciprocal of that product is bounded using only the
exceptional-prime cost, uniformly in the truncation. -/
public theorem maynard_diagonal_relative_error {ι : Type*} [Fintype ι] [DecidableEq ι] :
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
          (Real.log R) ^ k / J - maynardProfileIntegral ι| ≤
        Real.exp (S + 2 * k * S₀) * ((K : ℝ) * t * T * (1 + t) ^ k +
          (((1 + t) ^ k - 1) + (L : ℝ) * t)) := by
  obtain ⟨K, L, h⟩ := maynard_diagonal_exception_error (ι := ι)
  refine ⟨K, L, ?_⟩
  intro A B W hAB E hE S₀ T₀ hS₀ hT₀ N hN R P k C S T t J
  let X := (∑ r ∈ maynardAffineInput A B W R, maynardLogSample R r ^ 2 /
    (sieveLocalDenom (affineSieveRootCount Finset.univ A B) (∏ i, r i) : ℝ)) /
    (Real.log R) ^ k
  let I := maynardProfileIntegral ι
  let U := (K : ℝ) * t * T * (1 + t) ^ k + ((1 + t) ^ k - 1 + (L : ℝ) * t)
  have hJ : Real.exp (-(2 * (k : ℝ) * S₀)) ≤ J :=
    maynard_euler_product_lower A B W hAB P E (fun _ hp ↦ (Finset.mem_filter.mp hp).2) hE hS₀
  have hJ0 : 0 < J := (Real.exp_pos _).trans_le hJ
  have hi : J⁻¹ ≤ Real.exp (2 * k * S₀) := by
    have hb := inv_le_inv₀ hJ0 (Real.exp_pos (-(2 * (k : ℝ) * S₀)))
    have hi := hb.mpr hJ
    rw [← Real.exp_neg, neg_neg] at hi
    exact hi
  have hX : |X - J * I| ≤ Real.exp S * U := h A B hAB E hE hS₀ hT₀ N hN
  have hx : |X / J - I| = |X - J * I| * J⁻¹ := by
    have hdiv : (J * I) / J = I := by rw [mul_comm, mul_div_cancel_right₀ _ hJ0.ne']
    calc
      _ = |X / J - (J * I) / J| := by rw [hdiv]
      _ = _ := by rw [← sub_div, abs_div, abs_of_pos hJ0, div_eq_mul_inv]
  change |X / J - I| ≤ _
  rw [hx, Real.exp_add]
  have hu : 0 ≤ Real.exp S * U := (abs_nonneg _).trans hX
  exact (mul_le_mul hX hi (inv_nonneg.mpr hJ0.le) hu).trans_eq (by ring)

/-- On the unit interval the power error is at most one linear term
times the maximum of the geometric sum. -/
private theorem diagonal_mesh_power_le (k : ℕ) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (1 + t) ^ k - 1 ≤ ((k : ℝ) * 2 ^ k) * t := by
  have h₀ : 0 ≤ 1 + t := add_nonneg zero_le_one ht
  have h₁ : 1 + t ≤ 2 := by linarith only [ht']
  have hs := geom_sum_mul (1 + t) k
  rw [add_sub_cancel_left] at hs
  rw [← hs]
  refine mul_le_mul_of_nonneg_right ?_ ht
  calc
    _ ≤ ∑ _i ∈ Finset.range k, (2 : ℝ) ^ k := Finset.sum_le_sum fun i hi ↦
      (pow_le_pow_left₀ h₀ h₁ i).trans
        (pow_le_pow_right₀ (by norm_num only) (Finset.mem_range.mp hi).le)
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- An elementary majorant for the relative error when the exceptional
logarithmic cost grows at most quadratically in the log cutoff. -/
private theorem diagonal_relative_majorant (k : ℕ) {r t a b C K L : ℝ}
    (hr : 1 ≤ r) (ht : 0 ≤ t) (ht' : t ≤ 1) (hC : 0 ≤ C) (hK : 0 ≤ K) (hL : 0 ≤ L) :
    Real.exp (a * Real.log r + b) *
        (K * t * (C * r ^ 2) * (1 + t) ^ k + ((1 + t) ^ k - 1 + L * t)) ≤
      (Real.exp b * (K * C * 2 ^ k + (k : ℝ) * 2 ^ k + L)) * t * r ^ (a + 2) := by
  have h0 : 0 ≤ r := zero_le_one.trans hr
  have h1 : 1 ≤ r ^ 2 := one_le_pow₀ hr
  have hk : 0 ≤ (k : ℝ) * 2 ^ k := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg zero_le_two _)
  have hm0 : 0 ≤ Real.exp (a * Real.log r + b) := (Real.exp_pos _).le
  have hpow : (1 + t) ^ k ≤ (2 : ℝ) ^ k :=
    pow_le_pow_left₀ (add_nonneg zero_le_one ht) (by linarith only [ht']) _
  have ht0 : 0 ≤ (K * t) * (C * r ^ 2) :=
    mul_nonneg (mul_nonneg hK ht) (mul_nonneg hC (sq_nonneg _))
  have hU : (1 + t) ^ k - 1 + L * t ≤ (((k : ℝ) * 2 ^ k + L) * t) * r ^ 2 := by
    calc
      _ ≤ ((k : ℝ) * 2 ^ k) * t + L * t := add_le_add_left (diagonal_mesh_power_le k ht ht') _
      _ = (((k : ℝ) * 2 ^ k + L) * t) * 1 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (mul_nonneg (add_nonneg hk hL) ht)
  calc
    _ ≤ Real.exp (a * Real.log r + b) *
        (K * t * (C * r ^ 2) * 2 ^ k + (((k : ℝ) * 2 ^ k + L) * t) * r ^ 2) :=
      mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hpow ht0) hU) hm0
    _ = _ := by
      rw [Real.exp_add, mul_comm a, ← Real.rpow_def_of_pos (zero_lt_one.trans_le hr),
        Real.rpow_add (zero_lt_one.trans_le hr), Real.rpow_ofNat]
      ring

/-- Powers of the logarithm divided by the cutoff tend to zero. -/
private theorem diagonal_log_power_decay (d : ℝ) :
    Filter.Tendsto (fun x : ℝ ↦ Real.log x ^ d / x) Filter.atTop (nhds 0) := by
  have h := (isLittleO_log_rpow_rpow_atTop d (by norm_num only : (0 : ℝ) < 1)).tendsto_div_nhds_zero
  simpa only [Real.rpow_one] using h

/-- With logarithmic control of the exceptional product, both reciprocal
costs can be chosen so that the resulting relative error tends to zero.
The auxiliary exponent parameter `j` accounts for division by local
Euler factors and is independent of the varying affine data. -/
public theorem maynard_euler_budget_small {ι : Type*} [Fintype ι] [DecidableEq ι]
    (j : ℕ) {a ε K L : ℝ} (ha : 0 ≤ a) (hε : 0 < ε) (hK : 0 ≤ K) (hL : 0 ≤ L) :
    ∀ᶠ N : ℕ in Filter.atTop,
      0 < N ∧ 1 ≤ Real.log (N + 1 : ℕ) ∧
      ∀ (A B : ι → ℕ) {W : ℕ}, W ≠ 0 → affineRootBadProduct Finset.univ A B ≠ 0 →
        Real.log (W * affineRootBadProduct Finset.univ A B : ℕ) ≤ a * Real.log (N + 1 : ℕ) →
        ∃ (E : Finset ℕ) (S₀ T₀ : ℝ),
          (∀ p, p.Prime → p ∉ E → 2 * Fintype.card ι < p ∧ W.Coprime p ∧
            ¬ p ∣ affineRootBadProduct Finset.univ A B) ∧
          (∑ p ∈ E, 1 / (p : ℝ)) ≤ S₀ ∧ (∑ p ∈ E, Real.log p / (p : ℝ)) ≤ T₀ ∧
          let k := Fintype.card ι
          let C : ℝ := 3 ^ k * (1 + 2 * (k : ℝ))
          let S := C * ((∑' p : ℕ, 1 / (p : ℝ) ^ 2) + S₀)
          let T := (2 * k * C) * ((∑' p : ℕ, Real.log p / (p : ℝ) ^ 2) + T₀)
          let t := 1 / Real.log (N + 1 : ℕ)
          Real.exp (S + 2 * (j : ℝ) * S₀) *
            (K * t * T * (1 + t) ^ k + ((1 + t) ^ k - 1 + L * t)) ≤ ε := by
  obtain ⟨m, hm, hp⟩ := prime_recip_prefix_eventually_le
  let k := Fintype.card ι
  let c : ℝ := 3 ^ k * (1 + 2 * (k : ℝ))
  let d := c + 2 * (j : ℝ)
  let Z := ∑' p : ℕ, 1 / (p : ℝ) ^ 2
  let Z' := ∑' p : ℕ, Real.log p / (p : ℝ) ^ 2
  let b := c * Z + d * (m + a)
  let C := (2 * k * c) * (Z' + (1 + m) + a)
  let B₀ := Real.exp b * (K * C * 2 ^ k + (k : ℝ) * 2 ^ k + L)
  let ell (N : ℕ) := Real.log (N + 1 : ℕ)
  let H (N : ℕ) := ⌈ell N⌉₊
  have hc : 0 ≤ c := mul_nonneg (pow_nonneg (by norm_num only) _)
    (add_nonneg zero_le_one (mul_nonneg zero_le_two (Nat.cast_nonneg _)))
  have hZ' : 0 ≤ Z' := tsum_nonneg fun p ↦
    div_nonneg (Real.log_natCast_nonneg p) (sq_nonneg _)
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _)) hc)
    (add_nonneg (add_nonneg hZ' (add_nonneg zero_le_one hm)) ha)
  have hB₀ : 0 ≤ B₀ := mul_nonneg (Real.exp_pos _).le (add_nonneg
    (add_nonneg (mul_nonneg (mul_nonneg hK hC) (pow_nonneg zero_le_two _))
      (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg zero_le_two _))) hL)
  have hell : Filter.Tendsto ell Filter.atTop Filter.atTop := Real.tendsto_log_atTop.comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (Filter.tendsto_add_atTop_nat 1))
  have hH : Filter.Tendsto H Filter.atTop Filter.atTop := Filter.tendsto_atTop.2 fun j ↦
    (hell.eventually_ge_atTop (j : ℝ)).mono fun n hj ↦
      Nat.cast_le.mp (hj.trans (Nat.le_ceil (ell n)))
  have hlim := ((diagonal_log_power_decay (d + 2)).const_mul (2 * B₀)).comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hH)
  have hlimε : 2 * B₀ * 0 < ε := by simpa only [mul_zero] using hε
  have hsmall := hlim.eventually (eventually_lt_nhds hlimε)
  have hsmall' : ∀ᶠ N : ℕ in Filter.atTop,
      (2 * B₀) * (Real.log (H N) ^ (d + 2) / (H N : ℝ)) < ε := by
    simpa only [Function.comp_apply, mul_zero] using hsmall
  have hlogH : Filter.Tendsto (fun N ↦ Real.log (H N)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hH)
  filter_upwards [Filter.eventually_gt_atTop (0 : ℕ), hell.eventually_ge_atTop 1,
    hH.eventually hp, hH.eventually_gt_atTop 1, hH.eventually_ge_atTop (2 * k),
    hlogH.eventually_ge_atTop 1, hsmall'] with N hN hℓ hprefix hlarge hk hr hε'
  refine ⟨hN, hℓ, ?_⟩
  intro A B W hW hA hQ
  let q := W * affineRootBadProduct Finset.univ A B
  let E := ((Finset.range (2 * k + 1)).filter Nat.Prime) ∪ q.primeFactors
  let r := Real.log (H N)
  let t := 1 / ell N
  let s₀ := Real.log r + m + a
  let t₀ := r * (Real.log r + m) + a
  have hℓ0 : 0 < ell N := zero_lt_one.trans_le hℓ
  have hH0 : 0 < (H N : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hlarge)
  have ht : 0 ≤ t := one_div_nonneg.mpr hℓ0.le
  have ht' : t ≤ 1 := div_le_one_of_le₀ hℓ hℓ0.le
  have hHt : (H N : ℝ) ≤ 2 * ell N := by
    have h := Nat.ceil_lt_add_one hℓ0.le
    linarith only [h, hℓ]
  have htH : t ≤ 2 / (H N : ℝ) := (div_le_div_iff₀ hℓ0 hH0).mpr (by simpa only [one_mul] using hHt)
  have hq : Real.log q / (H N : ℝ) ≤ a :=
    (div_le_iff₀ hH0).mpr (hQ.trans (mul_le_mul_of_nonneg_left (Nat.le_ceil (ell N)) ha))
  have hqr : (Real.log q / (H N : ℝ)) / r ≤ a :=
    (div_le_iff₀ (zero_lt_one.trans_le hr)).mpr (hq.trans
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hr ha))
  obtain ⟨hE, hs, hcost⟩ := maynard_exceptional_prime_bounds A B hW hA hlarge hk
  have hs₀ : (∑ p ∈ E, 1 / (p : ℝ)) ≤ s₀ := hs.trans (add_le_add hprefix hqr)
  have hprefix' := prime_recip_log_prefix_le hprefix
  have ht₀ : (∑ p ∈ E, Real.log p / (p : ℝ)) ≤ t₀ := hcost.trans (add_le_add hprefix' hq)
  have hfit : (2 * (k : ℝ) * c) * (Z' + t₀) ≤ C * r ^ 2 := by
    have hr' : 0 ≤ r := zero_le_one.trans hr
    have hrs : r ≤ r ^ 2 := by
      have h := mul_le_mul_of_nonneg_left hr hr'
      simpa only [mul_one, pow_two] using h
    have hlog : Real.log r ≤ r := (Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hr)).trans
      (sub_le_self _ zero_le_one)
    have hl := mul_le_mul_of_nonneg_left hlog hr'
    have hm' := mul_le_mul_of_nonneg_left hrs hm
    have hq' := mul_le_mul_of_nonneg_left (one_le_pow₀ hr (n := 2)) (add_nonneg hZ' ha)
    have hterm : Z' + t₀ ≤ (Z' + (1 + m) + a) * r ^ 2 := by
      dsimp only [t₀]
      nlinarith only [hl, hm', hq']
    have hk' : 0 ≤ (2 : ℝ) * k * c := mul_nonneg
      (mul_nonneg zero_le_two (Nat.cast_nonneg _)) hc
    exact (mul_le_mul_of_nonneg_left hterm hk').trans_eq (by dsimp only [C]; ring)
  have hS : c * (Z + s₀) + 2 * (j : ℝ) * s₀ = d * Real.log r + b := by
    dsimp only [s₀, d, b]; ring
  refine ⟨E, s₀, t₀, hE, hs₀, ht₀, ?_⟩
  change Real.exp (c * (Z + s₀) + 2 * (j : ℝ) * s₀) *
    (K * t * ((2 * k * c) * (Z' + t₀)) * (1 + t) ^ k +
      ((1 + t) ^ k - 1 + L * t)) ≤ ε
  rw [hS]
  refine LE.le.trans ?_ hε'.le
  calc
    _ ≤ Real.exp (d * Real.log r + b) *
        (K * t * (C * r ^ 2) * (1 + t) ^ k + ((1 + t) ^ k - 1 + L * t)) := by
      exact mul_le_mul_of_nonneg_left (add_le_add_left
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfit (mul_nonneg hK ht))
          (pow_nonneg (add_nonneg zero_le_one ht) _)) _) (Real.exp_pos _).le
    _ ≤ B₀ * t * r ^ (d + 2) := diagonal_relative_majorant k hr ht ht' hC hK hL
    _ ≤ B₀ * (2 / (H N : ℝ)) * r ^ (d + 2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htH hB₀)
        (Real.rpow_nonneg (zero_le_one.trans hr) _)
    _ = _ := by change B₀ * (2 / (H N : ℝ)) * r ^ (d + 2) =
      2 * B₀ * (r ^ (d + 2) / (H N : ℝ)); ring

/-- Every local Euler factor is at least its corresponding harmonic
factor to the power of the dimension. The prime reciprocal prefix
therefore gives a uniform logarithmic lower bound. -/
public theorem maynard_euler_log_lower_eventually {ι : Type*} [Fintype ι] :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ R : ℕ in Filter.atTop,
      ∀ (A B : ι → ℕ) (W : ℕ), (∀ i, (A i).Coprime (B i)) →
        let P := (Finset.range (R + 1)).filter Nat.Prime
        let k := Fintype.card ι
        c / (Real.log R) ^ (2 * k) ≤ ∏ p ∈ P,
          (1 + ∑ i, maynardEulerAlpha A B W p i) * (1 - 1 / (p : ℝ)) ^ k := by
  obtain ⟨C, _, hprefix⟩ := prime_recip_prefix_eventually_le
  let k := Fintype.card ι
  let c := Real.exp (-(2 * (k : ℝ) * C))
  refine ⟨c, Real.exp_pos _, ?_⟩
  filter_upwards [hprefix, Filter.eventually_gt_atTop (1 : ℕ)] with R hprefix hR
  intro A B W hAB P k'
  have hl : 0 < Real.log (R : ℝ) := Real.log_pos (Nat.one_lt_cast.mpr hR)
  have hlog : Real.exp (2 * (k : ℝ) * Real.log (Real.log R)) =
      (Real.log R) ^ (2 * k) := by
    rw [mul_comm (2 * (k : ℝ)), ← Real.rpow_def_of_pos hl]
    exact_mod_cast Real.rpow_natCast (Real.log (R : ℝ)) (2 * k)
  calc
    c / (Real.log R) ^ (2 * k) =
        Real.exp (-(2 * (k : ℝ) * (Real.log (Real.log R) + C))) := by
      rw [← hlog, ← Real.exp_sub]
      congr 1
      ring
    _ ≤ Real.exp (-(2 * (k : ℝ) * ∑ p ∈ P, 1 / (p : ℝ))) :=
      Real.exp_le_exp.mpr
        (neg_le_neg (mul_le_mul_of_nonneg_left hprefix
          (mul_nonneg zero_le_two (Nat.cast_nonneg _))))
    _ = ∏ p ∈ P, Real.exp (-(2 * (k : ℝ) * (1 / (p : ℝ)))) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum]
    _ ≤ _ := by
      refine Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) fun p hp ↦ ?_
      have hp' := (Finset.mem_filter.mp hp).2
      refine (prime_harmonic_pow_lower hp' k).trans ?_
      have hα : 0 ≤ ∑ i, maynardEulerAlpha A B W p i := Finset.sum_nonneg fun i _ ↦
        (maynard_euler_alpha_bounds A B W hp' hAB i).1
      have hpow : 0 ≤ (1 - (1 : ℝ) / p) ^ k :=
        pow_nonneg (sub_nonneg.mpr (div_le_one_of_le₀ (Nat.one_le_cast.mpr hp'.one_le)
          (Nat.cast_nonneg p))) _
      exact le_mul_of_one_le_left hpow (le_add_of_nonneg_right hα)

/-- With a logarithmic size bound on the exceptional product, the Maynard
diagonal divided by its finite Euler product converges uniformly to the
squared profile integral. The affine forms and auxiliary modulus may vary
with the sieve cutoff. -/
public theorem maynard_diagonal_tendsto_uniform {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a ε : ℝ} (ha : 0 ≤ a) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in Filter.atTop,
      ∀ (A B : ι → ℕ) {W : ℕ}, (∀ i, (A i).Coprime (B i)) → W ≠ 0 →
        affineRootBadProduct Finset.univ A B ≠ 0 →
        Real.log (W * affineRootBadProduct Finset.univ A B : ℕ) ≤ a * Real.log (N + 1 : ℕ) →
        let R := N + 1
        let P := (Finset.range (R + 1)).filter Nat.Prime
        let k := Fintype.card ι
        let J := ∏ p ∈ P, (1 + ∑ i, maynardEulerAlpha A B W p i) *
          (1 - (1 : ℝ) / p) ^ k
        |(∑ r ∈ maynardAffineInput A B W R, maynardLogSample R r ^ 2 /
          (sieveLocalDenom (affineSieveRootCount Finset.univ A B) (∏ i, r i) : ℝ)) /
          (Real.log R) ^ k / J - maynardProfileIntegral ι| ≤ ε := by
  obtain ⟨K, L, hKL⟩ := maynard_diagonal_relative_error (ι := ι)
  filter_upwards [maynard_euler_budget_small (ι := ι) (Fintype.card ι) ha hε
    K.coe_nonneg L.coe_nonneg] with N hN
  intro A B W hAB hW hA hQ
  obtain ⟨E, S₀, T₀, hE, hS, hT, hb⟩ := hN.2.2 A B hW hA hQ
  exact (hKL A B hAB E hE hS hT N hN.1).trans hb

/-- The all-parameter progression main term with the concrete
Maynard coefficients, restricted to one initial residue class. -/
@[expose] public noncomputable def maynardParamMain {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : ι → ℕ) (W v R Y : ℕ) : ℝ :=
  let D := maynardDivisorTuples (maynardAffineInput A B W R) R
  let c := maynardAffineCoeff A B W R
  ∑ d ∈ D, ∑ e ∈ D, c d * c e *
    ((tuplePairRoot Finset.univ A B d e W v).elim 0
      (fun _ ↦ (Y : ℝ) / tuplePairModulus Finset.univ W d e))

/-- The full all-parameter main term is uniformly approximated by the
profile integral times the interval, initial progression, sieve
logarithm and Euler factors. -/
public theorem maynard_param_main_eventually {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a ε : ℝ} (ha : 0 ≤ a) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ∀ (A B : ι → ℕ) (W v Y : ℕ), (∀ i, (A i).Coprime (B i)) → W ≠ 0 →
        affineRootBadProduct Finset.univ A B ≠ 0 →
        Real.log (W * affineRootBadProduct Finset.univ A B : ℕ) ≤ a * Real.log (n + 1 : ℕ) →
        let R := n + 1
        let k := Fintype.card ι
        let P := (Finset.range (R + 1)).filter Nat.Prime
        let J := ∏ p ∈ P, (1 + ∑ i, maynardEulerAlpha A B W p i) * (1 - 1 / (p : ℝ)) ^ k
        let S := ((Y : ℝ) / W) * (Real.log R ^ k * J)
        |maynardParamMain A B W v R Y - S * maynardProfileIntegral ι| ≤ ε * S := by
  obtain ⟨C, hC, hrow⟩ := maynard_param_main_diagonal_error (ι := ι)
  let k := Fintype.card ι
  let L : ℝ := C * 2 ^ k
  have hL : 0 ≤ L := mul_nonneg hC (pow_nonneg zero_le_two _)
  have hβ := maynard_euler_budget_small (ι := ι) k ha (half_pos hε) (K := 0) le_rfl hL
  have hI := maynard_diagonal_tendsto_uniform (ι := ι) ha (half_pos hε)
  filter_upwards [hβ, hI] with n hn hI
  intro A B W v Y hAB hW hbad hlog R k' P J S
  obtain ⟨E, S₀, T₀, hE, hS, hT, hbudget⟩ := hn.2.2 A B hW hbad hlog
  have hR : 1 < R := Nat.succ_lt_succ hn.1
  let l := Real.log (R : ℝ)
  let t := 1 / l
  let B₀ := (Y : ℝ) / W
  let U := l ^ k * J
  let D := ∑ r ∈ maynardAffineInput A B W R, maynardLogSample R r ^ 2 /
    (sieveLocalDenom (affineSieveRootCount Finset.univ A B) (∏ i, r i) : ℝ)
  have hl₀ : 0 < l := zero_lt_one.trans_le hn.2.1
  have ht₀ : 0 ≤ t := one_div_nonneg.mpr hl₀.le
  have ht : t ≤ 1 := div_le_one_of_le₀ hn.2.1 hl₀.le
  have hJ : Real.exp (-(2 * (k : ℝ) * S₀)) ≤ J :=
    maynard_euler_product_lower A B W hAB P E (fun _ hp ↦ (Finset.mem_filter.mp hp).2) hE hS
  have hJ₀ := (Real.exp_pos _).trans_le hJ
  have hi : J⁻¹ ≤ Real.exp (2 * (k : ℝ) * S₀) := by
    have h := (inv_le_inv₀ hJ₀ (Real.exp_pos _)).mpr hJ
    rwa [← Real.exp_neg, neg_neg] at h
  let C₀ : ℝ := 3 ^ k * (1 + 2 * (k : ℝ))
  let S₁ := C₀ * ((∑' p : ℕ, 1 / (p : ℝ) ^ 2) + S₀)
  have hS₀ : 0 ≤ S₀ := (Finset.sum_nonneg fun p _ ↦ one_div_nonneg.mpr (Nat.cast_nonneg p)).trans hS
  have hS₁ : 0 ≤ S₁ := mul_nonneg
    (mul_nonneg (pow_nonneg (by norm_num only) _)
      (add_nonneg zero_le_one (mul_nonneg zero_le_two (Nat.cast_nonneg _))))
    (add_nonneg (tsum_nonneg fun _ ↦ one_div_nonneg.mpr (sq_nonneg _)) hS₀)
  have hmesh : 0 ≤ (1 + t) ^ k - 1 :=
    sub_nonneg.mpr (one_le_pow₀ (le_add_of_nonneg_right ht₀))
  have hsmall : L * t * J⁻¹ ≤ ε / 2 := by
    calc
      _ ≤ L * t * Real.exp (2 * (k : ℝ) * S₀) := mul_le_mul_of_nonneg_left hi (mul_nonneg hL ht₀)
      _ ≤ Real.exp (S₁ + 2 * (k : ℝ) * S₀) * ((1 + t) ^ k - 1 + L * t) := by
        rw [mul_comm (L * t)]
        exact mul_le_mul (Real.exp_le_exp.mpr (le_add_of_nonneg_left hS₁))
          (le_add_of_nonneg_left hmesh) (mul_nonneg hL ht₀) (Real.exp_pos _).le
      _ ≤ _ := by dsimp only at hbudget; simpa only [zero_mul, zero_add] using hbudget
  have hrow₀ : C * (1 + l) ^ k / l ≤ (ε / 2) * U := by
    have he : (1 + l) ^ k / l ^ k = (1 + t) ^ k := by
      rw [← div_pow, add_div, div_self hl₀.ne', add_comm]
    have hpow : (1 + t) ^ k ≤ (2 : ℝ) ^ k :=
      pow_le_pow_left₀ (add_nonneg zero_le_one ht₀) (by linarith only [ht]) _
    have hrat : L * t ≤ (ε / 2) * J := (div_le_iff₀ hJ₀).mp (by rwa [div_eq_mul_inv])
    calc
      _ = (C * t * ((1 + l) ^ k / l ^ k)) * l ^ k := by
        rw [mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hl₀.ne'), mul_one_div]
        ring
      _ ≤ (L * t) * l ^ k := by
        rw [he]
        exact mul_le_mul_of_nonneg_right
          ((mul_le_mul_of_nonneg_left hpow (mul_nonneg hC ht₀)).trans_eq (by dsimp only [L]; ring))
          (pow_nonneg hl₀.le _)
      _ ≤ _ := (mul_le_mul_of_nonneg_right hrat (pow_nonneg hl₀.le _)).trans_eq
        (by dsimp only [U]; ring)
  have hB₀ : 0 ≤ B₀ := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have h₁ : |maynardParamMain A B W v R Y - B₀ * D| ≤ (ε / 2) * S := by
    have hraw := hrow A B W v R Y hAB hR
    dsimp only at hraw
    rw [← Finset.mul_sum] at hraw
    exact (hraw.trans (mul_le_mul_of_nonneg_left hrow₀ hB₀)).trans_eq (by dsimp only [S, U]; ring)
  have h₂ : |B₀ * D - S * maynardProfileIntegral ι| ≤ (ε / 2) * S := by
    have h := hI A B hAB hW hbad hlog
    change |D / l ^ k / J - maynardProfileIntegral ι| ≤ ε / 2 at h
    have hU : 0 < U := mul_pos (pow_pos hl₀ _) hJ₀
    have he : D / U - maynardProfileIntegral ι = (D - U * maynardProfileIntegral ι) / U := by
      rw [sub_div, mul_comm U, mul_div_cancel_right₀ _ hU.ne']
    rw [div_div] at h
    change |D / U - maynardProfileIntegral ι| ≤ ε / 2 at h
    rw [he, abs_div, abs_of_pos hU] at h
    have hrew : B₀ * D - S * maynardProfileIntegral ι =
        B₀ * (D - U * maynardProfileIntegral ι) := by dsimp only [S, U]; ring
    rw [hrew, abs_mul, abs_of_nonneg hB₀]
    exact (mul_le_mul_of_nonneg_left ((div_le_iff₀ hU).mp h) hB₀).trans_eq
      (by dsimp only [S, U]; ring)
  exact ((abs_sub_le _ (B₀ * D) _).trans (add_le_add h₁ h₂)).trans_eq (by ring)

/-- A common bound for the affine coefficients and the auxiliary
modulus bounds the exceptional product by a fixed power. The exponent
comes from the slopes and the ordered pairs of forms. -/
public theorem affine_exception_product_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : ι → ℕ) {W U : ℕ} (hU : 1 ≤ U) (hW : W ≤ U)
    (hA : ∀ i, A i ≤ U) (hB : ∀ i, B i ≤ U) :
    W * affineRootBadProduct Finset.univ A B ≤
      U ^ (1 + Fintype.card ι + 2 * Fintype.card ι ^ 2) := by
  let k := Fintype.card ι
  have hslopes : (∏ i, A i) ≤ U ^ k := by
    simpa only [Finset.prod_const, Finset.card_univ] using
      (Finset.prod_le_prod (s := (Finset.univ : Finset ι))
        (g := fun _ ↦ U) (fun i _ ↦ hA i))
  have hdist (u : ι × ι) : Nat.dist (A u.1 * B u.2) (A u.2 * B u.1) ≤ U ^ 2 := by
    rw [Nat.dist_eq_max_sub_min, pow_two]
    exact (Nat.sub_le _ _).trans
      (max_le (Nat.mul_le_mul (hA _) (hB _)) (Nat.mul_le_mul (hA _) (hB _)))
  let D := (Finset.univ : Finset ι).offDiag
  have hD : D.card ≤ k ^ 2 := by
    simpa only [Fintype.card_prod, pow_two, k] using Finset.card_le_univ D
  have hprod : (∏ u ∈ D, Nat.dist (A u.1 * B u.2) (A u.2 * B u.1)) ≤ U ^ (2 * k ^ 2) := by
    calc
      _ ≤ ∏ _u ∈ D, U ^ 2 := Finset.prod_le_prod fun u _ ↦ hdist u
      _ = (U ^ 2) ^ D.card := Finset.prod_const _
      _ ≤ (U ^ 2) ^ (k ^ 2) := pow_le_pow_right₀ (one_le_pow₀ hU) hD
      _ = _ := (pow_mul _ _ _).symm
  change W * ((∏ i, A i) * ∏ u ∈ D, Nat.dist (A u.1 * B u.2) (A u.2 * B u.1)) ≤ _
  calc
    _ ≤ U * (U ^ k * U ^ (2 * k ^ 2)) := Nat.mul_le_mul hW (Nat.mul_le_mul hslopes hprod)
    _ = _ := by
      rw [← pow_add, ← pow_succ']
      congr 1
      dsimp only [k]
      ac_rfl

/-- A power bound for the coefficients in the sieve scale supplies the
logarithmic exceptional-product hypothesis of the uniform convergence
theorem. Zero products are excluded by the positivity and separation
conditions at its use site. -/
public theorem affine_exception_log_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : ι → ℕ) {W U R : ℕ} {η : ℝ}
    (hU : 1 ≤ U) (hW : W ≤ U) (hA : ∀ i, A i ≤ U) (hB : ∀ i, B i ≤ U)
    (hQ : W * affineRootBadProduct Finset.univ A B ≠ 0)
    (hR : 0 < R) (hη : (U : ℝ) ≤ (R : ℝ) ^ η) :
    Real.log (W * affineRootBadProduct Finset.univ A B : ℕ) ≤
      ((1 + Fintype.card ι + 2 * Fintype.card ι ^ 2 : ℕ) : ℝ) * η * Real.log R := by
  let d := 1 + Fintype.card ι + 2 * Fintype.card ι ^ 2
  calc
    _ ≤ Real.log ((U : ℝ) ^ d) := by
      refine Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hQ)) ?_
      rw [← Nat.cast_pow]
      exact Nat.cast_le.mpr (affine_exception_product_le A B hU hW hA hB)
    _ = (d : ℝ) * Real.log U := Real.log_pow _ _
    _ ≤ (d : ℝ) * Real.log ((R : ℝ) ^ η) := mul_le_mul_of_nonneg_left
      (Real.log_le_log (Nat.cast_pos.mpr (Nat.zero_lt_of_lt hU)) hη) (Nat.cast_nonneg _)
    _ = _ := by rw [Real.log_rpow (Nat.cast_pos.mpr hR), mul_assoc]

end PseudoPrime.AnalyticNumberTheory.AGP
