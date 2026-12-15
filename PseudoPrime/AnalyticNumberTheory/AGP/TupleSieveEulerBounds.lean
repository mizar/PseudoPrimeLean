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
    _ ≤ _ :=
      add_le_add (hs.sum_le_tsum P (fun p _ ↦ h2 p))
        (Finset.sum_le_sum_of_subset_of_nonneg (fun _ hp ↦ (Finset.mem_filter.mp hp).2)
          (fun p _ _ ↦ h0 p))

/-- A common upper bound for the local absolute masses of the corrections
also bounds the signed Euler product. The comparison holds for any
exceptional set whose complement has the generic root count. -/
private theorem maynard_euler_product_le {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : ι → ℕ)
    (W : ℕ) (hAB : ∀ i, (A i).Coprime (B i)) (P E : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (hE :
      ∀ p,
        p.Prime →
          p ∉ E →
          2 * Fintype.card ι < p ∧ W.Coprime p ∧ ¬p ∣ affineRootBadProduct Finset.univ A B) :
    let C : ℝ := 3 ^ Fintype.card ι * (1 + 2 * (Fintype.card ι : ℝ))
    let J :=
      ∏ p : ↥P, (1 + ∑ i, maynardEulerAlpha A B W p.val i) * (1 - (1 : ℝ) / p.val) ^ Fintype.card ι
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
  have hz : (0 : ι → ℕ) ∈ D :=
    Fintype.mem_piFinset.mpr fun _ ↦ Finset.mem_range.mpr (by decide : 0 < 3)
  have h0 : c p 0 = 1 := squarefree_euler_correction_one _ _
  calc
    _ ≤ ∑ v ∈ D, |c p v| := Finset.abs_sum_le_sum_abs _ _
    _ = 1 + ∑ v ∈ D.erase 0, |c p v| := by
      rw [← Finset.add_sum_erase D (fun v ↦ |c p v|) hz, h0, abs_one]
    _ ≤ 1 + δ p := by
      have hp := hP _ p.property
      exact add_le_add_right (maynard_euler_variation_le A B W hp hAB (p.val ∉ E) (hE _ hp)) _
    _ ≤ Real.exp (δ p) := by
      rw [add_comm]; exact Real.add_one_le_exp _

/-- The two sums that control the Euler correction are bounded uniformly
by an absolutely convergent series plus reciprocal costs over the
exceptional primes. -/
public theorem euler_moment_sums_le {P : Finset ℕ} (E : Finset ℕ) (k : ℕ) :
    let C : ℝ := 3 ^ k * (1 + 2 * (k : ℝ))
    let δ (p : ↥P) := C * (1 / (p.val : ℝ)) ^ (if p.val ∉ E then 2 else 1)
    let S := C * ((∑' p : ℕ, 1 / (p : ℝ) ^ 2) + ∑ p ∈ E, 1 / (p : ℝ))
    let T := (2 * k * C) * ((∑' p : ℕ, Real.log p / (p : ℝ) ^ 2) + ∑ p ∈ E, Real.log p / (p : ℝ))
    (∑ p, δ p) ≤ S ∧ (∑ p, (2 * k * Real.log p.val) * δ p) ≤ T := by
  intro C δ S T
  have hc : 0 ≤ C :=
    mul_nonneg (pow_nonneg (by norm_num only) _)
      (add_nonneg zero_le_one (mul_nonneg zero_le_two (Nat.cast_nonneg _)))
  have hsg : Summable (fun p : ℕ ↦ (1 : ℝ) / (p : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)
  constructor
  · have h := euler_recip_sum_le P E (fun _ ↦ 1) (fun _ ↦ zero_le_one) hsg
    simp only [one_mul] at h
    have hh (p : ℕ) : (if p ∉ E then 2 else 1) = if p ∈ E then 1 else 2 := by
      by_cases hp : p ∈ E <;>
        simp only [hp, not_true_eq_false, not_false_eq_true, ite_false, ite_true]
    dsimp only [δ, S]
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ hc
    calc
      _ = ∑ p ∈ P, (1 / (p : ℝ)) ^ (if p ∉ E then 2 else 1) := Finset.sum_coe_sort P _
      _ ≤ _ := by
        simp only [hh]; exact h
  · have h :=
      euler_recip_sum_le P E (fun p ↦ Real.log p) Real.log_natCast_nonneg log_div_sq_summable
    dsimp only [δ, T]
    have he (p : ↥P) :
      (2 * k * Real.log p.val) * (C * (1 / (p.val : ℝ)) ^ (if p.val ∉ E then 2 else 1)) =
        (2 * k * C) * (Real.log p.val * (1 / (p.val : ℝ)) ^ (if p.val ∉ E then 2 else 1)) := by
      ring
    simp only [he, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _)) hc)
    calc
      _ = ∑ p ∈ P, Real.log p * (1 / (p : ℝ)) ^ (if p ∉ E then 2 else 1) := Finset.sum_coe_sort P _
      _ ≤ _ := by
        refine (Finset.sum_congr rfl fun p _ ↦ ?_).trans_le h
        by_cases hp : p ∈ E <;>
          simp only [hp, not_true_eq_false, not_false_eq_true, ite_false, ite_true]

/-- The normalized diagonal has an error budget uniform in the cutoff
and affine forms. Only reciprocal sums over the specified exceptional
primes remain; the two other sums are absolute constants. -/
public theorem maynard_diagonal_exception_error {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ∃ K L : NNReal,
      ∀ (A B : ι → ℕ) {W : ℕ},
        (∀ i, (A i).Coprime (B i)) →
          ∀ (E : Finset ℕ),
            (∀ p,
                p.Prime →
                  p ∉ E →
                  2 * Fintype.card ι < p ∧
                    W.Coprime p ∧ ¬p ∣ affineRootBadProduct Finset.univ A B) →
              ∀ {S₀ T₀ : ℝ},
                (∑ p ∈ E, 1 / (p : ℝ)) ≤ S₀ →
                  (∑ p ∈ E, Real.log p / (p : ℝ)) ≤ T₀ →
                    ∀ N : ℕ,
                      0 < N →
                        let R := N + 1
                        let P := (Finset.range (R + 1)).filter Nat.Prime
                        let k := Fintype.card ι
                        let C : ℝ := 3 ^ k * (1 + 2 * (k : ℝ))
                        let S := C * ((∑' p : ℕ, 1 / (p : ℝ) ^ 2) + S₀)
                        let T := (2 * k * C) * ((∑' p : ℕ, Real.log p / (p : ℝ) ^ 2) + T₀)
                        let t := 1 / Real.log R
                        let J :=
                          ∏ p ∈ P, (1 + ∑ i, maynardEulerAlpha A B W p i) * (1 - (1 : ℝ) / p) ^ k
                        |(∑ r ∈ maynardAffineInput A B W R,
                                  maynardLogSample R r ^ 2 /
                                    (sieveLocalDenom (affineSieveRootCount Finset.univ A B)
                                        (∏ i, r i) :
                                      ℝ)) /
                                (Real.log R) ^ k -
                              J * maynardProfileIntegral ι| ≤
                          Real.exp S *
                            ((K : ℝ) * t * T * (1 + t) ^ k +
                              (((1 + t) ^ k - 1) + (L : ℝ) * t)) := by
  obtain ⟨K, L, hKL⟩ := maynard_diagonal_euler_integral_uniform (ι := ι)
  refine ⟨K, L, ?_⟩
  intro A B W hAB E hE S₀ T₀ hS₀ hT₀ N hN R P k C S T t J
  let δ (p : ↥P) := C * (1 / (p.val : ℝ)) ^ (if p.val ∉ E then 2 else 1)
  let j := ∏ p : ↥P, (1 + ∑ i, maynardEulerAlpha A B W p.val i) * (1 - (1 : ℝ) / p.val) ^ k
  let M := (1 + t) ^ k
  let U := (M - 1) + (L : ℝ) * t
  let V := ∑ p, (2 * k * Real.log p.val) * δ p
  have hP : ∀ p ∈ P, p.Prime := fun _ hp ↦ (Finset.mem_filter.mp hp).2
  have hcover : ∀ p, p.Prime → p ≤ N + 1 → p ∈ P := fun _ hp hp' ↦
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hp'), hp⟩
  have h0 : 0 ≤ t := one_div_nonneg.mpr (Real.log_natCast_nonneg R)
  have hU : 0 ≤ U :=
    add_nonneg (sub_nonneg.mpr (one_le_pow₀ (le_add_of_nonneg_right h0)))
      (mul_nonneg L.coe_nonneg h0)
  have hV : 0 ≤ V :=
    Finset.sum_nonneg fun p _ ↦
      mul_nonneg
        (mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _)) (Real.log_natCast_nonneg _))
        (mul_nonneg
          (mul_nonneg (pow_nonneg (by norm_num only) _)
            (add_nonneg zero_le_one (mul_nonneg zero_le_two (Nat.cast_nonneg _))))
          (pow_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg _)) _))
  obtain ⟨hS, hT⟩ := euler_moment_sums_le (P := P) E k
  have hC : 0 ≤ C :=
    mul_nonneg (pow_nonneg (by norm_num only) _)
      (add_nonneg zero_le_one (mul_nonneg zero_le_two (Nat.cast_nonneg _)))
  have hS' : Real.exp (∑ p, δ p) ≤ Real.exp S :=
    Real.exp_le_exp.mpr (hS.trans (mul_le_mul_of_nonneg_left (add_le_add_right hS₀ _) hC))
  have hT' : V ≤ T :=
    hT.trans
      (mul_le_mul_of_nonneg_left (add_le_add_right hT₀ _)
        (mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _)) hC))
  have hj : |j| ≤ Real.exp S := (maynard_euler_product_le A B W hAB P E hP hE).trans hS'
  have he : j = J :=
    Finset.prod_coe_sort P
      (fun p : ℕ ↦ (1 + ∑ i, maynardEulerAlpha A B W p i) * (1 - (1 : ℝ) / p) ^ k)
  have hraw := hKL A B W hAB P hP (fun p ↦ p.Prime ∧ p ∉ E) (fun p hp ↦ hE p hp.1 hp.2) N hN hcover
  have hpE (p : ↥P) : (p.val.Prime ∧ p.val ∉ E) ↔ p.val ∉ E := and_iff_right (hP _ p.property)
  simp only [hpE] at hraw
  change |_ - j * _| ≤ (K : ℝ) * t * (Real.exp (∑ p, δ p) * V) * M + |j| * U at hraw
  rw [he] at hraw hj
  have hmain : (K : ℝ) * t * (Real.exp (∑ p, δ p) * V) * M ≤ (K : ℝ) * t * (Real.exp S * T) * M :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (mul_le_mul hS' hT' hV (Real.exp_pos _).le)
        (mul_nonneg K.coe_nonneg h0))
      (pow_nonneg (add_nonneg zero_le_one h0) _)
  exact (hraw.trans (add_le_add hmain (mul_le_mul_of_nonneg_right hj hU))).trans_eq (by ring)

/-- Split a weighted exceptional-prime sum at a positive cutoff. Above
the cutoff, each prime is charged to the logarithm of the common
dividend, scaled by the inverse cutoff. -/
private theorem exceptional_recip_sum_le (E : Finset ℕ) {Q H : ℕ} (hQ : Q ≠ 0) (hH : 0 < H)
    (hE : ∀ p ∈ E, p.Prime) (hd : ∀ p ∈ E, H < p → p ∣ Q) (w : ℕ → ℝ) (hw : ∀ p, 0 ≤ w p) {c : ℝ}
    (hc : 0 ≤ c) (hcost : ∀ p, H < p → w p ≤ c * Real.log p) :
    let small := (Finset.range (H + 1)).filter Nat.Prime
    (∑ p ∈ E, w p / (p : ℝ)) ≤ (∑ p ∈ small, w p / (p : ℝ)) + c * (Real.log Q / (H : ℝ)) := by
  intro small
  let lo := E.filter (· ≤ H)
  let hi := E.filter (fun p ↦ ¬p ≤ H)
  have hl : lo ⊆ small := fun p hp ↦
    Finset.mem_filter.mpr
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
  refine
    add_le_add
      (Finset.sum_le_sum_of_subset_of_nonneg hl (fun p _ _ ↦ div_nonneg (hw p) (Nat.cast_nonneg _)))
      ?_
  calc
    _ ≤ ∑ p ∈ hi, c * Real.log p / (H : ℝ) := by
      refine Finset.sum_le_sum fun p hp ↦ ?_
      have h := lt_of_not_ge (Finset.mem_filter.mp hp).2
      exact
        (div_le_div_of_nonneg_right (hcost p h) (Nat.cast_nonneg _)).trans
          (div_le_div_of_nonneg_left (mul_nonneg hc (Real.log_natCast_nonneg _))
            (Nat.cast_pos.mpr hH) (Nat.cast_le.mpr h.le))
    _ = c * ((∑ p ∈ hi, Real.log p) / (H : ℝ)) := by
      simp only [mul_div_assoc, ← Finset.mul_sum, ← Finset.sum_div]
    _ ≤ _ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hm (Nat.cast_nonneg _)) hc

/-- For the affine sieve, every exceptional prime either is at most
twice the number of forms or divides the auxiliary modulus times the
slope and determinant product. Split both costs at any larger cutoff. -/
public theorem maynard_exceptional_prime_bounds {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : ι → ℕ) {W H : ℕ} (hW : W ≠ 0) (hA : affineRootBadProduct Finset.univ A B ≠ 0)
    (hH : 1 < H) (hk : 2 * Fintype.card ι ≤ H) :
    let Q := W * affineRootBadProduct Finset.univ A B
    let E := ((Finset.range (2 * Fintype.card ι + 1)).filter Nat.Prime) ∪ Q.primeFactors
    let small := (Finset.range (H + 1)).filter Nat.Prime
    (∀ p,
        p.Prime →
          p ∉ E →
          2 * Fintype.card ι < p ∧ W.Coprime p ∧ ¬p ∣ affineRootBadProduct Finset.univ A B) ∧
      (∑ p ∈ E, 1 / (p : ℝ)) ≤ (∑ p ∈ small, 1 / (p : ℝ)) + (Real.log Q / H) / Real.log H ∧
      (∑ p ∈ E, Real.log p / (p : ℝ)) ≤ (∑ p ∈ small, Real.log p / (p : ℝ)) + Real.log Q / H := by
  intro Q E small
  have hQ : Q ≠ 0 := mul_ne_zero hW hA
  have hpE (p : ℕ) (hp : p ∈ E) : p.Prime :=
    (Finset.mem_union.mp hp).elim (fun h ↦ (Finset.mem_filter.mp h).2) Nat.prime_of_mem_primeFactors
  have hdiv (p : ℕ) (hp : p ∈ E) (hlt : H < p) : p ∣ Q := by
    rcases Finset.mem_union.mp hp with h | h
    · exact
        ((Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp h).1)).trans hk |>.not_gt
            hlt).elim
    · exact Nat.dvd_of_mem_primeFactors h
  refine ⟨?_, ?_, ?_⟩
  · intro p hp hn
    have hnQ : ¬p ∣ Q := fun hd ↦
      hn (Finset.mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hp, hd, hQ⟩))
    refine
      ⟨lt_of_not_ge
          (fun h ↦
            hn
              (Finset.mem_union_left _
                (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le h), hp⟩))),
        ?_, ?_⟩
    · exact (hp.coprime_iff_not_dvd.mpr (fun hd ↦ hnQ (dvd_mul_of_dvd_left hd _))).symm
    · exact fun hd ↦ hnQ (dvd_mul_of_dvd_right hd _)
  · have hlog := Real.log_pos (Nat.one_lt_cast.mpr hH)
    have hcost (p : ℕ) (hp : H < p) : (1 : ℝ) ≤ (1 / Real.log H) * Real.log p := by
      rw [one_div_mul_eq_div, le_div_iff₀ hlog, one_mul]
      exact Real.log_le_log (Nat.cast_pos.mpr (Nat.zero_lt_of_lt hH)) (Nat.cast_le.mpr hp.le)
    have h :=
      exceptional_recip_sum_le E hQ (Nat.zero_lt_of_lt hH) hpE hdiv (fun _ ↦ 1)
        (fun _ ↦ zero_le_one) (one_div_nonneg.mpr hlog.le) hcost
    simpa only [one_div_mul_eq_div] using h
  · have h :=
      exceptional_recip_sum_le E hQ (Nat.zero_lt_of_lt hH) hpE hdiv (fun p ↦ Real.log p)
        Real.log_natCast_nonneg zero_le_one (fun p _ ↦ (one_mul (Real.log p)).ge)
    simpa only [one_mul] using h

/-- The uniform diagonal comparison with its two exceptional-prime
costs bounded by a cutoff prefix and the logarithm of the affine
exceptional product. The cutoff may vary with the affine data. -/
public theorem maynard_diagonal_modulus_error {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ∃ K L : NNReal,
      ∀ (A B : ι → ℕ) {W H : ℕ},
        (∀ i, (A i).Coprime (B i)) →
          W ≠ 0 →
            affineRootBadProduct Finset.univ A B ≠ 0 →
              1 < H →
                2 * Fintype.card ι ≤ H →
                  ∀ N : ℕ,
                    0 < N →
                      let R := N + 1
                      let P := (Finset.range (R + 1)).filter Nat.Prime
                      let k := Fintype.card ι
                      let C : ℝ := 3 ^ k * (1 + 2 * (k : ℝ))
                      let Q := W * affineRootBadProduct Finset.univ A B
                      let small := (Finset.range (H + 1)).filter Nat.Prime
                      let S :=
                        C *
                          ((∑' p : ℕ, 1 / (p : ℝ) ^ 2) +
                            ((∑ p ∈ small, 1 / (p : ℝ)) + (Real.log Q / H) / Real.log H))
                      let T :=
                        (2 * k * C) *
                          ((∑' p : ℕ, Real.log p / (p : ℝ) ^ 2) +
                            ((∑ p ∈ small, Real.log p / (p : ℝ)) + Real.log Q / H))
                      let t := 1 / Real.log R
                      let J :=
                        ∏ p ∈ P, (1 + ∑ i, maynardEulerAlpha A B W p i) * (1 - (1 : ℝ) / p) ^ k
                      |(∑ r ∈ maynardAffineInput A B W R,
                                maynardLogSample R r ^ 2 /
                                  (sieveLocalDenom (affineSieveRootCount Finset.univ A B)
                                      (∏ i, r i) :
                                    ℝ)) /
                              (Real.log R) ^ k -
                            J * maynardProfileIntegral ι| ≤
                        Real.exp S *
                          ((K : ℝ) * t * T * (1 + t) ^ k + (((1 + t) ^ k - 1) + (L : ℝ) * t)) := by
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
      exact
        div_le_div_of_nonneg_right
          (Real.log_le_log (Nat.cast_pos.mpr hprime.pos)
            (Nat.cast_le.mpr (Nat.le_of_lt_succ (Finset.mem_range.mp hph))))
          (Nat.cast_nonneg _)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hu (Real.log_natCast_nonneg _)

/-- For sufficiently large auxiliary cutoffs, the two exceptional
prime costs are bounded by Mertens' prefix estimate and the logarithm
of the affine exceptional product. All three constants are independent
of the varying affine data and both cutoffs. -/
public theorem maynard_diagonal_mertens_error {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ∃ K L : NNReal,
      ∃ M : ℝ,
        0 ≤ M ∧
          ∀ᶠ H : ℕ in Filter.atTop,
            ∀ (A B : ι → ℕ) {W : ℕ},
              (∀ i, (A i).Coprime (B i)) →
                W ≠ 0 →
                  affineRootBadProduct Finset.univ A B ≠ 0 →
                    ∀ N : ℕ,
                      0 < N →
                        let R := N + 1
                        let P := (Finset.range (R + 1)).filter Nat.Prime
                        let k := Fintype.card ι
                        let C : ℝ := 3 ^ k * (1 + 2 * (k : ℝ))
                        let Q := W * affineRootBadProduct Finset.univ A B
                        let m := Real.log (Real.log H) + M
                        let S :=
                          C * ((∑' p : ℕ, 1 / (p : ℝ) ^ 2) + (m + (Real.log Q / H) / Real.log H))
                        let T :=
                          (2 * k * C) *
                            ((∑' p : ℕ, Real.log p / (p : ℝ) ^ 2) +
                              (Real.log H * m + Real.log Q / H))
                        let t := 1 / Real.log R
                        let J :=
                          ∏ p ∈ P, (1 + ∑ i, maynardEulerAlpha A B W p i) * (1 - (1 : ℝ) / p) ^ k
                        |(∑ r ∈ maynardAffineInput A B W R,
                                  maynardLogSample R r ^ 2 /
                                    (sieveLocalDenom (affineSieveRootCount Finset.univ A B)
                                        (∏ i, r i) :
                                      ℝ)) /
                                (Real.log R) ^ k -
                              J * maynardProfileIntegral ι| ≤
                          Real.exp S *
                            ((K : ℝ) * t * T * (1 + t) ^ k +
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
private theorem maynard_euler_good_ge_one {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : ι → ℕ)
    (W : ℕ) {p : ℕ} (hp : p.Prime) (hAB : ∀ i, (A i).Coprime (B i)) (hl : 2 * Fintype.card ι < p)
    (hW : W.Coprime p) (hb : ¬p ∣ affineRootBadProduct Finset.univ A B) :
    1 ≤ (1 + ∑ i, maynardEulerAlpha A B W p i) * (1 - (1 : ℝ) / p) ^ Fintype.card ι := by
  let k : ℝ := Fintype.card ι
  have hk : 0 ≤ k := Nat.cast_nonneg _
  have hp' : 0 < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hbig : 2 * k < p := by
    dsimp only [k]; exact_mod_cast hl
  have hd : 0 < (p : ℝ) - k := by linarith only [hbig, hk]
  have hx : 0 ≤ 1 - (1 : ℝ) / p :=
    sub_nonneg.mpr (div_le_one_of_le₀ (Nat.one_le_cast.mpr hp.one_le) hp'.le)
  have hs : (∑ i, maynardEulerAlpha A B W p i) = k / ((p : ℝ) - k) := by
    simp only [maynard_euler_alpha_good A B W hp hAB hl hW hb, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one_div, k]
  have hr : 1 + k / ((p : ℝ) - k) = (p : ℝ) / ((p : ℝ) - k) := by
    rw [← div_self hd.ne', ← add_div]
    congr 1
    ring
  rw [hs, hr, div_mul_eq_mul_div, le_div_iff₀ hd, one_mul]
  have hb' :=
    one_add_mul_sub_le_pow
      (show (-1 : ℝ) ≤ 1 - (1 : ℝ) / p from (by norm_num only : (-1 : ℝ) ≤ 0).trans hx)
      (Fintype.card ι)
  have h := mul_le_mul_of_nonneg_left hb' hp'.le
  have hcancel : (p : ℝ) * (1 + k * (1 - (1 : ℝ) / p - 1)) = p - k := by
    rw [mul_add, mul_left_comm (p : ℝ) k, mul_sub (p : ℝ), mul_sub (p : ℝ),
      mul_div_cancel₀ _ hp'.ne']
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
  have hx' : x ≤ 1 / 2 :=
    (div_le_div_iff₀ hp' (by norm_num only)).mpr
      (by
        rw [one_mul, one_mul]; exact_mod_cast hp.two_le)
  have hy : 0 < 1 - x := by linarith only [hx']
  have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr hy)
  rw [Real.log_inv, ← one_div] at hl
  have he : 1 / (1 - x) - 1 = x / (1 - x) := by
    calc
      _ = 1 / (1 - x) - (1 - x) / (1 - x) := by rw [div_self hy.ne']
      _ = _ := by
        rw [← sub_div]; congr 1; ring
  have hd : x / (1 - x) ≤ 2 * x := by
    apply (div_le_iff₀ hy).mpr
    have h : (1 : ℝ) ≤ 2 * (1 - x) := by linarith only [hx']
    nlinarith only [mul_le_mul_of_nonneg_right h hx]
  have hl' : -(2 * x) ≤ Real.log (1 - x) := by linarith only [hl, he, hd]
  calc
    _ ≤ Real.exp ((k : ℝ) * Real.log (1 - x)) :=
      Real.exp_le_exp.mpr
        (by
          rw [show -(2 * (k : ℝ) * x) = (k : ℝ) * -(2 * x) by ring]
          exact mul_le_mul_of_nonneg_left hl' (Nat.cast_nonneg _))
    _ = _ := by rw [← Real.log_pow, Real.exp_log (pow_pos hy _)]

/-- Every local factor is positive and the product can decrease only at
exceptional primes. Their reciprocal sum controls its total decrease. -/
public theorem maynard_euler_product_lower {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : ι → ℕ)
    (W : ℕ) (hAB : ∀ i, (A i).Coprime (B i)) (P E : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (hE :
      ∀ p,
        p.Prime →
          p ∉ E → 2 * Fintype.card ι < p ∧ W.Coprime p ∧ ¬p ∣ affineRootBadProduct Finset.univ A B)
    {s : ℝ} (hs : (∑ p ∈ E, (1 : ℝ) / p) ≤ s) :
    Real.exp (-(2 * (Fintype.card ι : ℝ) * s)) ≤
      ∏ p ∈ P, (1 + ∑ i, maynardEulerAlpha A B W p i) * (1 - (1 : ℝ) / p) ^ Fintype.card ι := by
  let k : ℝ := Fintype.card ι
  let w (p : ℕ) : ℝ := if p ∈ E then 1 / (p : ℝ) else 0
  have hw : (∑ p ∈ P, w p) ≤ s := by
    dsimp only [w]
    rw [← Finset.sum_filter]
    exact
      (Finset.sum_le_sum_of_subset_of_nonneg (fun _ hp ↦ (Finset.mem_filter.mp hp).2)
            (fun p _ _ ↦ one_div_nonneg.mpr (Nat.cast_nonneg p))).trans
        hs
  calc
    _ ≤ Real.exp (-(2 * k * ∑ p ∈ P, w p)) :=
      Real.exp_le_exp.mpr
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
        have hα : 0 ≤ ∑ i, maynardEulerAlpha A B W p i :=
          Finset.sum_nonneg fun i _ ↦ (maynard_euler_alpha_bounds A B W hp' hAB i).1
        have hpow : 0 ≤ (1 - (1 : ℝ) / p) ^ Fintype.card ι :=
          pow_nonneg
            (sub_nonneg.mpr
              (div_le_one_of_le₀ (Nat.one_le_cast.mpr hp'.one_le) (Nat.cast_nonneg p)))
            _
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
    ∃ K L : NNReal,
      ∀ (A B : ι → ℕ) {W : ℕ},
        (∀ i, (A i).Coprime (B i)) →
          ∀ (E : Finset ℕ),
            (∀ p,
                p.Prime →
                  p ∉ E →
                  2 * Fintype.card ι < p ∧
                    W.Coprime p ∧ ¬p ∣ affineRootBadProduct Finset.univ A B) →
              ∀ {S₀ T₀ : ℝ},
                (∑ p ∈ E, 1 / (p : ℝ)) ≤ S₀ →
                  (∑ p ∈ E, Real.log p / (p : ℝ)) ≤ T₀ →
                    ∀ N : ℕ,
                      0 < N →
                        let R := N + 1
                        let P := (Finset.range (R + 1)).filter Nat.Prime
                        let k := Fintype.card ι
                        let C : ℝ := 3 ^ k * (1 + 2 * (k : ℝ))
                        let S := C * ((∑' p : ℕ, 1 / (p : ℝ) ^ 2) + S₀)
                        let T := (2 * k * C) * ((∑' p : ℕ, Real.log p / (p : ℝ) ^ 2) + T₀)
                        let t := 1 / Real.log R
                        let J :=
                          ∏ p ∈ P, (1 + ∑ i, maynardEulerAlpha A B W p i) * (1 - (1 : ℝ) / p) ^ k
                        |(∑ r ∈ maynardAffineInput A B W R,
                                  maynardLogSample R r ^ 2 /
                                    (sieveLocalDenom (affineSieveRootCount Finset.univ A B)
                                        (∏ i, r i) :
                                      ℝ)) /
                                (Real.log R) ^ k /
                                J -
                              maynardProfileIntegral ι| ≤
                          Real.exp (S + 2 * k * S₀) *
                            ((K : ℝ) * t * T * (1 + t) ^ k +
                              (((1 + t) ^ k - 1) + (L : ℝ) * t)) := by
  obtain ⟨K, L, h⟩ := maynard_diagonal_exception_error (ι := ι)
  refine ⟨K, L, ?_⟩
  intro A B W hAB E hE S₀ T₀ hS₀ hT₀ N hN R P k C S T t J
  let X :=
    (∑ r ∈ maynardAffineInput A B W R,
        maynardLogSample R r ^ 2 /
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
    _ ≤ ∑ _i ∈ Finset.range k, (2 : ℝ) ^ k :=
      Finset.sum_le_sum fun i hi ↦
        (pow_le_pow_left₀ h₀ h₁ i).trans
          (pow_le_pow_right₀ (by norm_num only) (Finset.mem_range.mp hi).le)
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- An elementary majorant for the relative error when the exceptional
logarithmic cost grows at most quadratically in the log cutoff. -/
private theorem diagonal_relative_majorant (k : ℕ) {r t a b C K L : ℝ} (hr : 1 ≤ r) (ht : 0 ≤ t)
    (ht' : t ≤ 1) (hC : 0 ≤ C) (hK : 0 ≤ K) (hL : 0 ≤ L) :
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
    _ ≤
        Real.exp (a * Real.log r + b) *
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
public theorem maynard_euler_budget_small {ι : Type*} [Fintype ι] [DecidableEq ι] (j : ℕ)
    {a ε K L : ℝ} (ha : 0 ≤ a) (hε : 0 < ε) (hK : 0 ≤ K) (hL : 0 ≤ L) :
    ∀ᶠ N : ℕ in Filter.atTop,
      0 < N ∧
        1 ≤ Real.log (N + 1 : ℕ) ∧
          ∀ (A B : ι → ℕ) {W : ℕ},
            W ≠ 0 →
              affineRootBadProduct Finset.univ A B ≠ 0 →
                Real.log (W * affineRootBadProduct Finset.univ A B : ℕ) ≤ a * Real.log (N + 1 : ℕ) →
                  ∃ (E : Finset ℕ) (S₀ T₀ : ℝ),
                    (∀ p,
                        p.Prime →
                          p ∉ E →
                          2 * Fintype.card ι < p ∧
                            W.Coprime p ∧ ¬p ∣ affineRootBadProduct Finset.univ A B) ∧
                      (∑ p ∈ E, 1 / (p : ℝ)) ≤ S₀ ∧
                        (∑ p ∈ E, Real.log p / (p : ℝ)) ≤ T₀ ∧
                          let k := Fintype.card ι
                          let C : ℝ := 3 ^ k * (1 + 2 * (k : ℝ))
                          let S := C * ((∑' p : ℕ, 1 / (p : ℝ) ^ 2) + S₀)
                          let T := (2 * k * C) * ((∑' p : ℕ, Real.log p / (p : ℝ) ^ 2) + T₀)
                          let t := 1 / Real.log (N + 1 : ℕ)
                          Real.exp (S + 2 * (j : ℝ) * S₀) *
                              (K * t * T * (1 + t) ^ k + ((1 + t) ^ k - 1 + L * t)) ≤
                            ε := by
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
  have hc : 0 ≤ c :=
    mul_nonneg (pow_nonneg (by norm_num only) _)
      (add_nonneg zero_le_one (mul_nonneg zero_le_two (Nat.cast_nonneg _)))
  have hZ' : 0 ≤ Z' := tsum_nonneg fun p ↦ div_nonneg (Real.log_natCast_nonneg p) (sq_nonneg _)
  have hC : 0 ≤ C :=
    mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _)) hc)
      (add_nonneg (add_nonneg hZ' (add_nonneg zero_le_one hm)) ha)
  have hB₀ : 0 ≤ B₀ :=
    mul_nonneg (Real.exp_pos _).le
      (add_nonneg
        (add_nonneg (mul_nonneg (mul_nonneg hK hC) (pow_nonneg zero_le_two _))
          (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg zero_le_two _)))
        hL)
  have hell : Filter.Tendsto ell Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (Filter.tendsto_add_atTop_nat 1))
  have hH : Filter.Tendsto H Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop.2 fun j ↦
      (hell.eventually_ge_atTop (j : ℝ)).mono fun n hj ↦
        Nat.cast_le.mp (hj.trans (Nat.le_ceil (ell n)))
  have hlim :=
    ((diagonal_log_power_decay (d + 2)).const_mul (2 * B₀)).comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hH)
  have hlimε : 2 * B₀ * 0 < ε := by simpa only [mul_zero] using hε
  have hsmall := hlim.eventually (eventually_lt_nhds hlimε)
  have hsmall' :
    ∀ᶠ N : ℕ in Filter.atTop, (2 * B₀) * (Real.log (H N) ^ (d + 2) / (H N : ℝ)) < ε := by
    simpa only [Function.comp_apply, mul_zero] using hsmall
  have hlogH : Filter.Tendsto (fun N ↦ Real.log (H N)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hH)
  filter_upwards [Filter.eventually_gt_atTop (0 : ℕ), hell.eventually_ge_atTop 1, hH.eventually hp,
    hH.eventually_gt_atTop 1, hH.eventually_ge_atTop (2 * k), hlogH.eventually_ge_atTop 1,
    hsmall'] with N hN hℓ hprefix hlarge hk hr hε'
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
    (div_le_iff₀ (zero_lt_one.trans_le hr)).mpr
      (hq.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hr ha))
  obtain ⟨hE, hs, hcost⟩ := maynard_exceptional_prime_bounds A B hW hA hlarge hk
  have hs₀ : (∑ p ∈ E, 1 / (p : ℝ)) ≤ s₀ := hs.trans (add_le_add hprefix hqr)
  have hprefix' := prime_recip_log_prefix_le hprefix
  have ht₀ : (∑ p ∈ E, Real.log p / (p : ℝ)) ≤ t₀ := hcost.trans (add_le_add hprefix' hq)
  have hfit : (2 * (k : ℝ) * c) * (Z' + t₀) ≤ C * r ^ 2 := by
    have hr' : 0 ≤ r := zero_le_one.trans hr
    have hrs : r ≤ r ^ 2 := by
      have h := mul_le_mul_of_nonneg_left hr hr'
      simpa only [mul_one, pow_two] using h
    have hlog : Real.log r ≤ r :=
      (Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hr)).trans (sub_le_self _ zero_le_one)
    have hl := mul_le_mul_of_nonneg_left hlog hr'
    have hm' := mul_le_mul_of_nonneg_left hrs hm
    have hq' := mul_le_mul_of_nonneg_left (one_le_pow₀ hr (n := 2)) (add_nonneg hZ' ha)
    have hterm : Z' + t₀ ≤ (Z' + (1 + m) + a) * r ^ 2 := by
      dsimp only [t₀]
      nlinarith only [hl, hm', hq']
    have hk' : 0 ≤ (2 : ℝ) * k * c := mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _)) hc
    exact
      (mul_le_mul_of_nonneg_left hterm hk').trans_eq
        (by
          dsimp only [C]; ring)
  have hS : c * (Z + s₀) + 2 * (j : ℝ) * s₀ = d * Real.log r + b := by
    dsimp only [s₀, d, b]; ring
  refine ⟨E, s₀, t₀, hE, hs₀, ht₀, ?_⟩
  change
    Real.exp (c * (Z + s₀) + 2 * (j : ℝ) * s₀) *
        (K * t * ((2 * k * c) * (Z' + t₀)) * (1 + t) ^ k + ((1 + t) ^ k - 1 + L * t)) ≤
      ε
  rw [hS]
  refine LE.le.trans ?_ hε'.le
  calc
    _ ≤
        Real.exp (d * Real.log r + b) *
          (K * t * (C * r ^ 2) * (1 + t) ^ k + ((1 + t) ^ k - 1 + L * t)) :=
      by
      exact
        mul_le_mul_of_nonneg_left
          (add_le_add_left
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfit (mul_nonneg hK ht))
              (pow_nonneg (add_nonneg zero_le_one ht) _))
            _)
          (Real.exp_pos _).le
    _ ≤ B₀ * t * r ^ (d + 2) := diagonal_relative_majorant k hr ht ht' hC hK hL
    _ ≤ B₀ * (2 / (H N : ℝ)) * r ^ (d + 2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htH hB₀)
        (Real.rpow_nonneg (zero_le_one.trans hr) _)
    _ = _ := by
      change B₀ * (2 / (H N : ℝ)) * r ^ (d + 2) = 2 * B₀ * (r ^ (d + 2) / (H N : ℝ)); ring

/-- Every local Euler factor is at least its corresponding harmonic
factor to the power of the dimension. The prime reciprocal prefix
therefore gives a uniform logarithmic lower bound. -/
public theorem maynard_euler_log_lower_eventually {ι : Type*} [Fintype ι] :
    ∃ c : ℝ,
      0 < c ∧
        ∀ᶠ R : ℕ in Filter.atTop,
          ∀ (A B : ι → ℕ) (W : ℕ),
            (∀ i, (A i).Coprime (B i)) →
              let P := (Finset.range (R + 1)).filter Nat.Prime
              let k := Fintype.card ι
              c / (Real.log R) ^ (2 * k) ≤
                ∏ p ∈ P, (1 + ∑ i, maynardEulerAlpha A B W p i) * (1 - 1 / (p : ℝ)) ^ k := by
  obtain ⟨C, _, hprefix⟩ := prime_recip_prefix_eventually_le
  let k := Fintype.card ι
  let c := Real.exp (-(2 * (k : ℝ) * C))
  refine ⟨c, Real.exp_pos _, ?_⟩
  filter_upwards [hprefix, Filter.eventually_gt_atTop (1 : ℕ)] with R hprefix hR
  intro A B W hAB P k'
  have hl : 0 < Real.log (R : ℝ) := Real.log_pos (Nat.one_lt_cast.mpr hR)
  have hlog : Real.exp (2 * (k : ℝ) * Real.log (Real.log R)) = (Real.log R) ^ (2 * k) := by
    rw [mul_comm (2 * (k : ℝ)), ← Real.rpow_def_of_pos hl]
    exact_mod_cast Real.rpow_natCast (Real.log (R : ℝ)) (2 * k)
  calc
    c / (Real.log R) ^ (2 * k) = Real.exp (-(2 * (k : ℝ) * (Real.log (Real.log R) + C))) := by
      rw [← hlog, ← Real.exp_sub]
      congr 1
      ring
    _ ≤ Real.exp (-(2 * (k : ℝ) * ∑ p ∈ P, 1 / (p : ℝ))) :=
      Real.exp_le_exp.mpr
        (neg_le_neg
          (mul_le_mul_of_nonneg_left hprefix (mul_nonneg zero_le_two (Nat.cast_nonneg _))))
    _ = ∏ p ∈ P, Real.exp (-(2 * (k : ℝ) * (1 / (p : ℝ)))) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum]
    _ ≤ _ := by
      refine Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) fun p hp ↦ ?_
      have hp' := (Finset.mem_filter.mp hp).2
      refine (prime_harmonic_pow_lower hp' k).trans ?_
      have hα : 0 ≤ ∑ i, maynardEulerAlpha A B W p i :=
        Finset.sum_nonneg fun i _ ↦ (maynard_euler_alpha_bounds A B W hp' hAB i).1
      have hpow : 0 ≤ (1 - (1 : ℝ) / p) ^ k :=
        pow_nonneg
          (sub_nonneg.mpr (div_le_one_of_le₀ (Nat.one_le_cast.mpr hp'.one_le) (Nat.cast_nonneg p)))
          _
      exact le_mul_of_one_le_left hpow (le_add_of_nonneg_right hα)

/-- With a logarithmic size bound on the exceptional product, the Maynard
diagonal divided by its finite Euler product converges uniformly to the
squared profile integral. The affine forms and auxiliary modulus may vary
with the sieve cutoff. -/
public theorem maynard_diagonal_tendsto_uniform {ι : Type*} [Fintype ι] [DecidableEq ι] {a ε : ℝ}
    (ha : 0 ≤ a) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in Filter.atTop,
      ∀ (A B : ι → ℕ) {W : ℕ},
        (∀ i, (A i).Coprime (B i)) →
          W ≠ 0 →
            affineRootBadProduct Finset.univ A B ≠ 0 →
              Real.log (W * affineRootBadProduct Finset.univ A B : ℕ) ≤ a * Real.log (N + 1 : ℕ) →
                let R := N + 1
                let P := (Finset.range (R + 1)).filter Nat.Prime
                let k := Fintype.card ι
                let J := ∏ p ∈ P, (1 + ∑ i, maynardEulerAlpha A B W p i) * (1 - (1 : ℝ) / p) ^ k
                |(∑ r ∈ maynardAffineInput A B W R,
                          maynardLogSample R r ^ 2 /
                            (sieveLocalDenom (affineSieveRootCount Finset.univ A B) (∏ i, r i) :
                              ℝ)) /
                        (Real.log R) ^ k /
                        J -
                      maynardProfileIntegral ι| ≤
                  ε := by
  obtain ⟨K, L, hKL⟩ := maynard_diagonal_relative_error (ι := ι)
  filter_upwards [maynard_euler_budget_small (ι := ι) (Fintype.card ι) ha hε K.coe_nonneg
      L.coe_nonneg] with
    N hN
  intro A B W hAB hW hA hQ
  obtain ⟨E, S₀, T₀, hE, hS, hT, hb⟩ := hN.2.2 A B hW hA hQ
  exact (hKL A B hAB E hE hS hT N hN.1).trans hb

/-- The all-parameter progression main term with the concrete
Maynard coefficients, restricted to one initial residue class. -/
@[expose]
public noncomputable def maynardParamMain {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : ι → ℕ)
    (W v R Y : ℕ) : ℝ :=
  let D := maynardDivisorTuples (maynardAffineInput A B W R) R
  let c := maynardAffineCoeff A B W R
  ∑ d ∈ D,
    ∑ e ∈ D,
      c d * c e *
        ((tuplePairRoot Finset.univ A B d e W v).elim 0
          (fun _ ↦ (Y : ℝ) / tuplePairModulus Finset.univ W d e))

/-- The full all-parameter main term is uniformly approximated by the
profile integral times the interval, initial progression, sieve
logarithm and Euler factors. -/
public theorem maynard_param_main_eventually {ι : Type*} [Fintype ι] [DecidableEq ι] {a ε : ℝ}
    (ha : 0 ≤ a) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ∀ (A B : ι → ℕ) (W v Y : ℕ),
        (∀ i, (A i).Coprime (B i)) →
          W ≠ 0 →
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
  let D :=
    ∑ r ∈ maynardAffineInput A B W R,
      maynardLogSample R r ^ 2 /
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
  have hS₁ : 0 ≤ S₁ :=
    mul_nonneg
      (mul_nonneg (pow_nonneg (by norm_num only) _)
        (add_nonneg zero_le_one (mul_nonneg zero_le_two (Nat.cast_nonneg _))))
      (add_nonneg (tsum_nonneg fun _ ↦ one_div_nonneg.mpr (sq_nonneg _)) hS₀)
  have hmesh : 0 ≤ (1 + t) ^ k - 1 := sub_nonneg.mpr (one_le_pow₀ (le_add_of_nonneg_right ht₀))
  have hsmall : L * t * J⁻¹ ≤ ε / 2 := by
    calc
      _ ≤ L * t * Real.exp (2 * (k : ℝ) * S₀) := mul_le_mul_of_nonneg_left hi (mul_nonneg hL ht₀)
      _ ≤ Real.exp (S₁ + 2 * (k : ℝ) * S₀) * ((1 + t) ^ k - 1 + L * t) := by
        rw [mul_comm (L * t)]
        exact
          mul_le_mul (Real.exp_le_exp.mpr (le_add_of_nonneg_left hS₁)) (le_add_of_nonneg_left hmesh)
            (mul_nonneg hL ht₀) (Real.exp_pos _).le
      _ ≤ _ := by
        dsimp only at hbudget; simpa only [zero_mul, zero_add] using hbudget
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
        exact
          mul_le_mul_of_nonneg_right
            ((mul_le_mul_of_nonneg_left hpow (mul_nonneg hC ht₀)).trans_eq
              (by
                dsimp only [L]; ring))
            (pow_nonneg hl₀.le _)
      _ ≤ _ :=
        (mul_le_mul_of_nonneg_right hrat (pow_nonneg hl₀.le _)).trans_eq
          (by
            dsimp only [U]; ring)
  have hB₀ : 0 ≤ B₀ := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have h₁ : |maynardParamMain A B W v R Y - B₀ * D| ≤ (ε / 2) * S := by
    have hraw := hrow A B W v R Y hAB hR
    dsimp only at hraw
    rw [← Finset.mul_sum] at hraw
    exact
      (hraw.trans (mul_le_mul_of_nonneg_left hrow₀ hB₀)).trans_eq
        (by
          dsimp only [S, U]; ring)
  have h₂ : |B₀ * D - S * maynardProfileIntegral ι| ≤ (ε / 2) * S := by
    have h := hI A B hAB hW hbad hlog
    change |D / l ^ k / J - maynardProfileIntegral ι| ≤ ε / 2 at h
    have hU : 0 < U := mul_pos (pow_pos hl₀ _) hJ₀
    have he : D / U - maynardProfileIntegral ι = (D - U * maynardProfileIntegral ι) / U := by
      rw [sub_div, mul_comm U, mul_div_cancel_right₀ _ hU.ne']
    rw [div_div] at h
    change |D / U - maynardProfileIntegral ι| ≤ ε / 2 at h
    rw [he, abs_div, abs_of_pos hU] at h
    have hrew :
      B₀ * D - S * maynardProfileIntegral ι = B₀ * (D - U * maynardProfileIntegral ι) := by
      dsimp only [S, U]; ring
    rw [hrew, abs_mul, abs_of_nonneg hB₀]
    exact
      (mul_le_mul_of_nonneg_left ((div_le_iff₀ hU).mp h) hB₀).trans_eq
        (by
          dsimp only [S, U]; ring)
  exact ((abs_sub_le _ (B₀ * D) _).trans (add_le_add h₁ h₂)).trans_eq (by ring)

/-- A common bound for the affine coefficients and the auxiliary
modulus bounds the exceptional product by a fixed power. The exponent
comes from the slopes and the ordered pairs of forms. -/
public theorem affine_exception_product_le {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : ι → ℕ)
    {W U : ℕ} (hU : 1 ≤ U) (hW : W ≤ U) (hA : ∀ i, A i ≤ U) (hB : ∀ i, B i ≤ U) :
    W * affineRootBadProduct Finset.univ A B ≤
      U ^ (1 + Fintype.card ι + 2 * Fintype.card ι ^ 2) := by
  let k := Fintype.card ι
  have hslopes : (∏ i, A i) ≤ U ^ k := by
    simpa only [Finset.prod_const, Finset.card_univ] using
      (Finset.prod_le_prod (s := (Finset.univ : Finset ι)) (g := fun _ ↦ U) (fun i _ ↦ hA i))
  have hdist (u : ι × ι) : Nat.dist (A u.1 * B u.2) (A u.2 * B u.1) ≤ U ^ 2 := by
    rw [Nat.dist_eq_max_sub_min, pow_two]
    exact
      (Nat.sub_le _ _).trans (max_le (Nat.mul_le_mul (hA _) (hB _)) (Nat.mul_le_mul (hA _) (hB _)))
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
public theorem affine_exception_log_le {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : ι → ℕ)
    {W U R : ℕ} {η : ℝ} (hU : 1 ≤ U) (hW : W ≤ U) (hA : ∀ i, A i ≤ U) (hB : ∀ i, B i ≤ U)
    (hQ : W * affineRootBadProduct Finset.univ A B ≠ 0) (hR : 0 < R) (hη : (U : ℝ) ≤ (R : ℝ) ^ η) :
    Real.log (W * affineRootBadProduct Finset.univ A B : ℕ) ≤
      ((1 + Fintype.card ι + 2 * Fintype.card ι ^ 2 : ℕ) : ℝ) * η * Real.log R := by
  let d := 1 + Fintype.card ι + 2 * Fintype.card ι ^ 2
  calc
    _ ≤ Real.log ((U : ℝ) ^ d) := by
      refine Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hQ)) ?_
      rw [← Nat.cast_pow]
      exact Nat.cast_le.mpr (affine_exception_product_le A B hU hW hA hB)
    _ = (d : ℝ) * Real.log U := Real.log_pow _ _
    _ ≤ (d : ℝ) * Real.log ((R : ℝ) ^ η) :=
      mul_le_mul_of_nonneg_left (Real.log_le_log (Nat.cast_pos.mpr (Nat.zero_lt_of_lt hU)) hη)
        (Nat.cast_nonneg _)
    _ = _ := by rw [Real.log_rpow (Nat.cast_pos.mpr hR), mul_assoc]

/-- On the half-unit interval the inverse harmonic factor costs at most
one linear term and a summable quadratic term in its logarithm. -/
private theorem harmonic_inv_le_exp {x : ℝ} (hh : 2 * x ≤ 1) :
    (1 - x)⁻¹ ≤ Real.exp (x + 2 * x ^ 2) := by
  have hp : 0 < 1 - x := by linarith only [hh]
  have hquad : 0 ≤ x ^ 2 * (1 - 2 * x) := mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hh)
  apply (inv_le_iff_one_le_mul₀ hp).mpr
  refine (show 1 ≤ (x + 2 * x ^ 2 + 1) * (1 - x) by nlinarith only [hquad]).trans ?_
  exact mul_le_mul_of_nonneg_right (Real.add_one_le_exp (x + 2 * x ^ 2)) hp.le

/-- Mertens' reciprocal-prime bound and the summable quadratic remainder
bound the product of inverse harmonic factors by a constant times `log R`. -/
public theorem prime_harmonic_inv_prod_eventually :
    ∃ C : ℝ,
      0 < C ∧
        ∀ᶠ R : ℕ in Filter.atTop,
          let P := (Finset.range (R + 1)).filter Nat.Prime
          (∏ p ∈ P, (1 - 1 / (p : ℝ))⁻¹) ≤ C * Real.log R := by
  obtain ⟨M, _, hM⟩ := prime_recip_prefix_eventually_le
  let σ := ∑' p : ℕ, (1 : ℝ) / (p : ℝ) ^ 2
  have hσ : Summable (fun p : ℕ ↦ (1 : ℝ) / (p : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)
  refine ⟨Real.exp (M + 2 * σ), Real.exp_pos _, ?_⟩
  filter_upwards [hM, Filter.eventually_gt_atTop (1 : ℕ)] with R hR hR'
  intro P
  have hlog : 0 < Real.log (R : ℝ) := Real.log_pos (Nat.one_lt_cast.mpr hR')
  have hprime (p : ℕ) (hp : p ∈ P) := (Finset.mem_filter.mp hp).2
  calc
    _ ≤ ∏ p ∈ P, Real.exp (1 / (p : ℝ) + 2 * (1 / (p : ℝ)) ^ 2) := by
      refine Finset.prod_le_prod₀ (fun p hp ↦ ?_) fun p hp ↦ ?_
      · exact
          inv_nonneg.mpr
            (sub_nonneg.mpr
              (div_le_one_of_le₀ (Nat.one_le_cast.mpr (hprime p hp).one_le) (Nat.cast_nonneg _)))
      · have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (hprime p hp).two_le
        refine harmonic_inv_le_exp ?_
        rwa [mul_one_div, div_le_one (Nat.cast_pos.mpr (hprime p hp).pos)]
    _ ≤ Real.exp (Real.log (Real.log R) + (M + 2 * σ)) := by
      rw [← Real.exp_sum, Real.exp_le_exp, Finset.sum_add_distrib, ← Finset.mul_sum]
      simp only [div_pow, one_pow]
      have h := hσ.sum_le_tsum P (fun p _ ↦ div_nonneg zero_le_one (sq_nonneg (p : ℝ)))
      linarith only [h, hR]
    _ = _ := by rw [Real.exp_add, Real.exp_log hlog, mul_comm]

/-- For a primitive tuple, each normalized Euler factor is at most the
exponential of a reciprocal-square error. Where a prime is active, the
root count is at most the dimension, cancelling the linear logarithm. -/
private theorem maynard_local_euler_le {ι : Type*} [Fintype ι] (A B : ι → ℕ) (W : ℕ)
    (hAB : ∀ i, (A i).Coprime (B i)) {p : ℕ} (hp : p.Prime) :
    let k := Fintype.card ι
    (1 + ∑ i, maynardEulerAlpha A B W p i) * (1 - 1 / (p : ℝ)) ^ k ≤
      Real.exp (2 * ((k : ℝ) / p) ^ 2) := by
  intro k
  have hp₀ : 0 < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hx₁ : 1 / (p : ℝ) ≤ 1 := div_le_one_of_le₀ (Nat.one_le_cast.mpr hp.one_le) hp₀.le
  have hpow : (1 - 1 / (p : ℝ)) ^ k ≤ Real.exp (-(k / (p : ℝ))) := by
    have hb : 1 - 1 / (p : ℝ) ≤ Real.exp (-(1 / (p : ℝ))) := by
      simpa only [neg_add_eq_sub] using Real.add_one_le_exp (-(1 / (p : ℝ)))
    calc
      _ ≤ Real.exp (-(1 / (p : ℝ))) ^ k := pow_le_pow_left₀ (sub_nonneg.mpr hx₁) hb _
      _ = _ := by
        rw [← Real.exp_natCast_mul]; congr 1; ring
  by_cases h : 2 * k < p ∧ W.Coprime p
  · let ω := affineSieveRootCount Finset.univ A B p
    have hcount : ω ≤ k :=
      (affine_sieve_root_count_le Finset.univ A B hp (fun i _ ↦ hAB i)).trans_eq Finset.card_univ
    have hωp : (ω : ℝ) < p :=
      Nat.cast_lt.mpr
        (hcount.trans_lt ((Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans_lt h.1))
    have hω : (ω : ℝ) / p ≤ (k : ℝ) / p :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr hcount) hp₀.le
    have hz : 2 * ((ω : ℝ) / p) ≤ 1 := by
      rw [← mul_div_assoc, div_le_one hp₀]
      exact_mod_cast (Nat.mul_le_mul_left 2 hcount).trans h.1.le
    have he : (1 + (ω : ℝ) / ((p : ℝ) - ω)) = (1 - (ω : ℝ) / p)⁻¹ := by
      have hd : (p : ℝ) - ω ≠ 0 := (sub_pos.mpr hωp).ne'
      have he' : 1 - (ω : ℝ) / p = ((p : ℝ) - ω) / p := by rw [sub_div, div_self hp₀.ne']
      rw [he', inv_div]
      calc
        _ = ((p : ℝ) - ω + ω) / ((p : ℝ) - ω) := by rw [add_div, div_self hd]
        _ = _ := by rw [sub_add_cancel]
    rw [maynard_euler_alpha_sum A B W hp hAB h.1 h.2]
    change (1 + (ω : ℝ) / ((p : ℝ) - ω)) * (1 - 1 / (p : ℝ)) ^ k ≤ _
    rw [he]
    calc
      _ ≤ Real.exp ((ω : ℝ) / p + 2 * ((ω : ℝ) / p) ^ 2) * Real.exp (-(k / (p : ℝ))) :=
        mul_le_mul (harmonic_inv_le_exp hz) hpow (pow_nonneg (sub_nonneg.mpr hx₁) _)
          (Real.exp_pos _).le
      _ ≤ _ := by
        rw [← Real.exp_add, Real.exp_le_exp]
        have hs := pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg ω) hp₀.le) hω 2
        linarith only [hs, hω]
  · have ha (i : ι) : maynardEulerAlpha A B W p i = 0 := by
      rw [maynardEulerAlpha, ite_eq_right (fun h' ↦ h ⟨h'.1, h'.2.1⟩)]
    simp only [ha, Finset.sum_const_zero, add_zero, one_mul]
    refine hpow.trans (Real.exp_le_exp.mpr ?_)
    exact
      (neg_nonpos.mpr (div_nonneg (Nat.cast_nonneg k) hp₀.le)).trans
        (mul_nonneg zero_le_two (sq_nonneg _))

/-- All finite normalized Euler products for primitive tuples of a fixed
dimension have one uniform upper bound. The local errors are a
summable reciprocal-square series even at primes with missing roots. -/
public theorem maynard_euler_uniform_upper {ι : Type*} [Fintype ι] :
    ∃ C : ℝ,
      0 < C ∧
        ∀ (A B : ι → ℕ) (W : ℕ),
          (∀ i, (A i).Coprime (B i)) →
            ∀ P : Finset ℕ,
              (∀ p ∈ P, p.Prime) →
                (∏ p ∈ P,
                    (1 + ∑ i, maynardEulerAlpha A B W p i) * (1 - 1 / (p : ℝ)) ^ Fintype.card ι) ≤
                  C := by
  let k : ℝ := Fintype.card ι
  let f (p : ℕ) : ℝ := 2 * (k / (p : ℝ)) ^ 2
  have hf : Summable f := by
    have hg : Summable (fun p : ℕ ↦ (1 : ℝ) / (p : ℝ) ^ 2) :=
      Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)
    change Summable (fun p : ℕ ↦ 2 * (k / (p : ℝ)) ^ 2)
    refine (hg.mul_left (2 * k ^ 2)).congr fun p ↦ ?_
    rw [div_pow, mul_one_div, mul_div_assoc]
  refine ⟨Real.exp (∑' p : ℕ, f p), Real.exp_pos _, ?_⟩
  intro A B W hAB P hp
  calc
    _ ≤ ∏ p ∈ P, Real.exp (f p) := by
      refine Finset.prod_le_prod₀ (fun p h ↦ ?_) fun p h ↦ maynard_local_euler_le A B W hAB (hp p h)
      exact
        mul_nonneg
          (add_nonneg zero_le_one
            (Finset.sum_nonneg fun i _ ↦ (maynard_euler_alpha_bounds A B W (hp p h) hAB i).1))
          (pow_nonneg
            (sub_nonneg.mpr
              (div_le_one_of_le₀ (Nat.one_le_cast.mpr (hp p h).one_le) (Nat.cast_nonneg _)))
            _)
    _ ≤ _ := by
      rw [← Real.exp_sum, Real.exp_le_exp]
      exact hf.sum_le_tsum P (fun p _ ↦ mul_nonneg zero_le_two (sq_nonneg _))

/-- Bound the unnormalized seed Euler product by its normalized product
and the harmonic volume up to the divisor cutoff. -/
private theorem maynard_seed_euler_log_le {ι : Type*} [Fintype ι] :
    ∃ C : ℝ,
      0 < C ∧
        ∀ᶠ R : ℕ in Filter.atTop,
          ∀ (A B : ι → ℕ) (W : ℕ),
            (∀ i, (A i).Coprime (B i)) →
              let P := (Finset.range (R + 1)).filter Nat.Prime
              let J :=
                ∏ p ∈ P, (1 + ∑ i, maynardEulerAlpha A B W p i) * (1 - 1 / (p : ℝ)) ^ Fintype.card ι
              (∏ p ∈ P, (1 + ∑ i, maynardEulerAlpha A B W p i)) ≤
                C * (Real.log R ^ Fintype.card ι * J) := by
  obtain ⟨C, hC, hprod⟩ := prime_harmonic_inv_prod_eventually
  let k := Fintype.card ι
  refine ⟨C ^ k, pow_pos hC _, ?_⟩
  filter_upwards [hprod] with R hprod
  intro A B W hAB P J
  let g (p : ℕ) : ℝ := 1 - 1 / (p : ℝ)
  let a (p : ℕ) : ℝ := 1 + ∑ i, maynardEulerAlpha A B W p i
  have hprime (p : ℕ) (hp : p ∈ P) := (Finset.mem_filter.mp hp).2
  have hg (p : ℕ) (hp : p ∈ P) : 0 < g p :=
    sub_pos.mpr
      ((div_lt_one (Nat.cast_pos.mpr (hprime p hp).pos)).mpr
        (Nat.one_lt_cast.mpr (hprime p hp).one_lt))
  have hJ : 0 ≤ J := by
    refine Finset.prod_nonneg fun p hp ↦ mul_nonneg ?_ (pow_nonneg (hg p hp).le _)
    exact
      add_nonneg zero_le_one
        (Finset.sum_nonneg fun i _ ↦ (maynard_euler_alpha_bounds A B W (hprime p hp) hAB i).1)
  change (∏ p ∈ P, a p) ≤ _
  calc
    _ = J * (∏ p ∈ P, (g p)⁻¹) ^ k := by
      change _ = (∏ p ∈ P, a p * (g p) ^ k) * (∏ p ∈ P, (g p)⁻¹) ^ k
      rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun p hp ↦ ?_
      rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ (hg p hp).ne', one_pow, mul_one]
    _ ≤ J * (C * Real.log R) ^ k := by
      apply mul_le_mul_of_nonneg_left _ hJ
      exact pow_le_pow_left₀ (Finset.prod_nonneg fun p hp ↦ (inv_pos.mpr (hg p hp)).le) hprod _
    _ = _ := by
      rw [mul_pow]; ac_rfl

/-- The reciprocal seed mass is bounded by the same logarithmic volume
and Euler factor as the main term, uniformly in the affine input. -/
public theorem maynard_seed_mass_log_le {ι : Type*} [Fintype ι] :
    ∃ C : ℝ,
      0 < C ∧
        ∀ᶠ R : ℕ in Filter.atTop,
          ∀ (A B : ι → ℕ) (W : ℕ),
            (∀ i, (A i).Coprime (B i)) →
              let P := (Finset.range (R + 1)).filter Nat.Prime
              let J :=
                ∏ p ∈ P, (1 + ∑ i, maynardEulerAlpha A B W p i) * (1 - 1 / (p : ℝ)) ^ Fintype.card ι
              (∑ r ∈ maynardAffineInput A B W R,
                  (1 : ℝ) / sieveLocalDenom (affineSieveRootCount Finset.univ A B) (∏ i, r i)) ≤
                C * (Real.log R ^ Fintype.card ι * J) := by
  obtain ⟨C, hC, h⟩ := maynard_seed_euler_log_le (ι := ι)
  refine ⟨C, hC, ?_⟩
  filter_upwards [h] with R h
  intro A B W hAB P J
  exact
    (maynard_seed_mass_le_euler A B W R hAB P (fun _ hp ↦ (Finset.mem_filter.mp hp).2)
          (fun p hp hR ↦
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hR), hp⟩)).trans
      (h A B W hAB)

/-- For a prime in a supported product, the local absolute row factor
is bounded by its usual denominator times one reciprocal-prime correction. -/
private theorem abs_row_factor_le {p k w : ℝ} (hk : 0 ≤ k) (hw : w ≤ k) (hp : 2 * k < p) :
    p + w - 2 ≤ (1 + 4 * k / p) * (p - w) := by
  have hp₀ : 0 < p := (mul_nonneg zero_le_two hk).trans_lt hp
  have hs : p ≤ 2 * (p - w) := by linarith only [hp, hw]
  have hb : 2 * k ≤ (4 * k / p) * (p - w) := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hp₀).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hs (mul_nonneg zero_le_two hk)]
  rw [add_mul, one_mul]
  linarith only [hb, hw]

/-- The correction in the absolute row Euler product costs only a
reciprocal square per prime. The unweighted local factor is at least one. -/
private theorem abs_row_euler_factor_le {a k : ℝ} {p : ℕ} (ha : 0 ≤ a) (hk : 0 ≤ k) (hp : p.Prime)
    (ha' : a ≤ 2 * k / p) :
    1 + (1 + 4 * k / (p : ℝ)) * a ≤ (1 + a) * Real.exp (8 * k ^ 2 / (p : ℝ) ^ 2) := by
  have hp₀ : 0 < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hq : 0 ≤ 8 * k ^ 2 / (p : ℝ) ^ 2 :=
    div_nonneg (mul_nonneg (by norm_num only) (sq_nonneg _)) (sq_nonneg _)
  have hc : (4 * k / (p : ℝ)) * a ≤ 8 * k ^ 2 / (p : ℝ) ^ 2 := by
    refine
      (mul_le_mul_of_nonneg_left ha'
            (div_nonneg (mul_nonneg (by norm_num only) hk) hp₀.le)).trans_eq
        ?_
    rw [div_mul_div_comm, ← pow_two]
    congr 1
    ring
  have hd : 8 * k ^ 2 / (p : ℝ) ^ 2 ≤ (1 + a) * (8 * k ^ 2 / (p : ℝ) ^ 2) :=
    le_mul_of_one_le_left hq (le_add_of_nonneg_right ha)
  calc
    _ ≤ (1 + a) * (8 * k ^ 2 / (p : ℝ) ^ 2 + 1) := by
      rw [add_mul, one_mul, mul_add, mul_one]
      linarith only [hc, hd]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (add_nonneg zero_le_one ha)

/-- The normalized absolute row mass is bounded by the same Euler scale
as the ordinary seed mass. The bound is uniform in the forms and initial
modulus, so it also applies after adjoining a specified prime. -/
public theorem maynard_abs_row_log_le {ι : Type*} [Fintype ι] :
    ∃ C : ℝ,
      0 < C ∧
        ∀ᶠ R : ℕ in Filter.atTop,
          ∀ (A B : ι → ℕ) (W : ℕ),
            (∀ i, (A i).Coprime (B i)) →
              let P := (Finset.range (R + 1)).filter Nat.Prime
              let J :=
                ∏ p ∈ P, (1 + ∑ i, maynardEulerAlpha A B W p i) * (1 - 1 / (p : ℝ)) ^ Fintype.card ι
              let ω := affineSieveRootCount Finset.univ A B
              (∑ r ∈ maynardAffineInput A B W R,
                  (∏ q ∈ (∏ j, r j : ℕ).primeFactors, ((q : ℝ) + ω q - 2)) /
                    (sieveLocalDenom ω (∏ j, r j) : ℝ) ^ 2) ≤
                C * (Real.log R ^ Fintype.card ι * J) := by
  obtain ⟨C, hC, heuler⟩ := maynard_seed_euler_log_le (ι := ι)
  let k : ℝ := Fintype.card ι
  let β (p : ℕ) : ℝ := 1 + 4 * k / p
  let e (p : ℕ) : ℝ := 8 * k ^ 2 / (p : ℝ) ^ 2
  let K := Real.exp (∑' p : ℕ, e p)
  have hK : 0 < K := Real.exp_pos _
  have hk : 0 ≤ k := Nat.cast_nonneg _
  have he₀ (p : ℕ) : 0 ≤ e p :=
    div_nonneg (mul_nonneg (by norm_num only) (sq_nonneg _)) (sq_nonneg _)
  have he : Summable e := by
    have h : Summable (fun p : ℕ ↦ (1 : ℝ) / (p : ℝ) ^ 2) :=
      Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)
    refine (h.mul_left (8 * k ^ 2)).congr fun p ↦ ?_
    change (8 * k ^ 2) * (1 / (p : ℝ) ^ 2) = 8 * k ^ 2 / (p : ℝ) ^ 2
    rw [mul_one_div]
  have hβ (p : ℕ) : 0 ≤ β p :=
    add_nonneg zero_le_one (div_nonneg (mul_nonneg (by norm_num only) hk) (Nat.cast_nonneg _))
  refine ⟨C * K, mul_pos hC hK, ?_⟩
  filter_upwards [heuler] with R hprod
  intro A B W hAB P J ω
  classical
  let S := maynardAffineInput A B W R
  let α := maynardEulerAlpha A B W
  let a (p : ℕ) := 1 + ∑ i, α p i
  have hP (p : ℕ) (hp : p ∈ P) := (Finset.mem_filter.mp hp).2
  have hcover (p : ℕ) (hp : p.Prime) (hpR : p ≤ R) : p ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hpR), hp⟩
  change (∑ r ∈ S, _) ≤ _
  calc
    _ ≤ ∑ r ∈ S, (∏ q ∈ (∏ j, r j : ℕ).primeFactors, β q) / sieveLocalDenom ω (∏ j, r j) := by
      refine Finset.sum_le_sum fun r hr ↦ ?_
      let n := ∏ j, r j
      let d := (sieveLocalDenom ω n : ℝ)
      have hlarge (q : ℕ) (hq : q ∈ n.primeFactors) : 2 * Fintype.card ι < q :=
        (Finset.mem_filter.mp hr).2.2.2.1 q hq
      have hω (q : ℕ) (hq : q ∈ n.primeFactors) : ω q ≤ Fintype.card ι := by
        have h :=
          affine_sieve_root_count_le Finset.univ A B (Nat.mem_primeFactors.mp hq).1
            (fun i _ ↦ hAB i)
        exact h.trans_eq Finset.card_univ
      have hw (q : ℕ) (hq : q ∈ n.primeFactors) : ω q < q :=
        (hω q hq).trans_lt ((Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans_lt (hlarge q hq))
      have hd : 0 < d := Nat.cast_pos.mpr (sieve_local_denom_pos ω hw)
      have hnum :
        (∏ q ∈ n.primeFactors, ((q : ℝ) + ω q - 2)) ≤ (∏ q ∈ n.primeFactors, β q) * d := by
        rw [show d = ∏ q ∈ n.primeFactors, ((q - ω q : ℕ) : ℝ) from Nat.cast_prod _ _, ←
          Finset.prod_mul_distrib]
        refine Finset.prod_le_prod₀ (fun q hq ↦ ?_) fun q hq ↦ ?_
        · have hq₂ : (2 : ℝ) ≤ q := by exact_mod_cast (Nat.mem_primeFactors.mp hq).1.two_le
          exact sub_nonneg.mpr (hq₂.trans (le_add_of_nonneg_right (Nat.cast_nonneg _)))
        · rw [Nat.cast_sub (hw q hq).le]
          exact
            abs_row_factor_le hk (Nat.cast_le.mpr (hω q hq))
              (by
                change (2 : ℝ) * (Fintype.card ι : ℝ) < q
                exact_mod_cast hlarge q hq)
      change _ / d ^ 2 ≤ _
      refine (div_le_div_of_nonneg_right hnum (sq_nonneg d)).trans_eq ?_
      rw [pow_two, mul_div_mul_right _ _ hd.ne']
    _ ≤ ∏ q ∈ P, (1 + ∑ i, β q * α q i) :=
      maynard_weighted_seed_mass_le A B W R hAB P hP hcover β (fun q _ ↦ hβ q)
    _ ≤ (∏ q ∈ P, a q) * K := by
      have hα (q : ℕ) (hq : q ∈ P) (i : ι) := maynard_euler_alpha_bounds A B W (hP q hq) hAB i
      have ha (q : ℕ) (hq : q ∈ P) : 0 ≤ a q :=
        add_nonneg zero_le_one (Finset.sum_nonneg fun i _ ↦ (hα q hq i).1)
      have hlocal (q : ℕ) (hq : q ∈ P) : 1 + (∑ i, β q * α q i) ≤ a q * Real.exp (e q) := by
        rw [← Finset.mul_sum]
        refine abs_row_euler_factor_le (Finset.sum_nonneg fun i _ ↦ (hα q hq i).1) hk (hP q hq) ?_
        calc
          _ ≤ ∑ _i : ι, 2 * (1 / (q : ℝ)) := Finset.sum_le_sum fun i _ ↦ (hα q hq i).2
          _ = _ := by
            rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]; simp only [k]; ring
      calc
        _ ≤ ∏ q ∈ P, a q * Real.exp (e q) :=
          Finset.prod_le_prod₀
            (fun q hq ↦
              add_nonneg zero_le_one (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hβ q) (hα q hq i).1))
            hlocal
        _ ≤ _ := by
          rw [Finset.prod_mul_distrib, ← Real.exp_sum]
          exact
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (he.sum_le_tsum P (fun q _ ↦ he₀ q)))
              (Finset.prod_nonneg ha)
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_right (hprod A B W hAB) hK.le
      exact h.trans_eq (by ring)

/-- Enlarging the initial modulus by divisibility can only remove local
choices. The normalized Euler factor therefore decreases. -/
private theorem maynard_euler_le_of_dvd {ι : Type*} [Fintype ι] (A B : ι → ℕ)
    (hAB : ∀ i, (A i).Coprime (B i)) {W W' : ℕ} (hW : W ∣ W') (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) :
    (∏ p ∈ P, (1 + ∑ i, maynardEulerAlpha A B W' p i) * (1 - 1 / (p : ℝ)) ^ Fintype.card ι) ≤
      ∏ p ∈ P, (1 + ∑ i, maynardEulerAlpha A B W p i) * (1 - 1 / (p : ℝ)) ^ Fintype.card ι := by
  have hg (p : ℕ) (hp : p ∈ P) : 0 ≤ (1 - 1 / (p : ℝ)) ^ Fintype.card ι :=
    pow_nonneg
      (sub_nonneg.mpr
        (div_le_one_of_le₀ (Nat.one_le_cast.mpr (hP p hp).one_le) (Nat.cast_nonneg _)))
      _
  refine Finset.prod_le_prod₀ (fun p hp ↦ ?_) fun p hp ↦ ?_
  · exact
      mul_nonneg
        (add_nonneg zero_le_one
          (Finset.sum_nonneg fun i _ ↦ (maynard_euler_alpha_bounds A B W' (hP p hp) hAB i).1))
        (hg p hp)
  · refine
      mul_le_mul_of_nonneg_right (add_le_add (le_refl _) (Finset.sum_le_sum fun i _ ↦ ?_)) (hg p hp)
    by_cases h : 2 * Fintype.card ι < p ∧ W'.Coprime p ∧ i ∈ sievePrimeChoices Finset.univ A B p
    · rw [maynardEulerAlpha, ite_eq_left h, maynardEulerAlpha,
        ite_eq_left ⟨h.1, h.2.1.of_dvd_left hW, h.2.2⟩]
    · rw [maynardEulerAlpha, ite_eq_right h]
      exact (maynard_euler_alpha_bounds A B W (hP p hp) hAB i).1

/-- The fixed-root quadratic main term on the refined class of modulus
`W * p` costs at most the ordinary main-term scale times
`(log p / log R)^2 / p`. The constant is uniform in the prime and forms. -/
public theorem maynard_root_main_euler_le {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ∃ C : ℝ,
      0 ≤ C ∧
        ∀ᶠ R : ℕ in Filter.atTop,
          ∀ (A B : ι → ℕ) (W v Y p : ℕ),
            (∀ i, (A i).Coprime (B i)) →
              1 ≤ p →
                p ≤ R →
                  ∀ (U : Finset ι) {i : ι},
                    i ∈ U →
                      2 * U.card < p →
                        let P := (Finset.range (R + 1)).filter Nat.Prime
                        let J :=
                          ∏ q ∈ P,
                            (1 + ∑ i, maynardEulerAlpha A B W q i) *
                              (1 - 1 / (q : ℝ)) ^ Fintype.card ι
                        let S := maynardAffineInput A B (W * p) R
                        let D := maynardDivisorTuples S R
                        let ω := affineSieveRootCount Finset.univ A B
                        let coeff := maynardTupleCoeff S ω (maynardRootSample R p U i)
                        |∑ d ∈ D,
                              ∑ e ∈ D,
                                coeff d * coeff e *
                                  ((tuplePairRoot Finset.univ A B d e (W * p) v).elim 0
                                    (fun _ ↦ (Y : ℝ) / tuplePairModulus Finset.univ (W * p) d e))| ≤
                          C * ((Real.log p / Real.log R) ^ 2 / (p : ℝ)) *
                            (((Y : ℝ) / W) * (Real.log R ^ Fintype.card ι * J)) := by
  obtain ⟨C, hC, hmass⟩ := maynard_abs_row_log_le (ι := ι)
  obtain ⟨K, _, hroot⟩ := maynard_root_main_abs_le (ι := ι)
  refine ⟨C * K ^ 2, mul_nonneg hC.le (sq_nonneg _), ?_⟩
  filter_upwards [hmass, Filter.eventually_gt_atTop (1 : ℕ)] with R hmass hR
  intro A B W v Y p hAB hp hpR U i hi hsize P J S D ω coeff
  let J' :=
    ∏ q ∈ P, (1 + ∑ i, maynardEulerAlpha A B (W * p) q i) * (1 - 1 / (q : ℝ)) ^ Fintype.card ι
  let l := Real.log p / Real.log R
  have hJ : J' ≤ J :=
    maynard_euler_le_of_dvd A B hAB (dvd_mul_right W p) P (fun _ hq ↦ (Finset.mem_filter.mp hq).2)
  have hlog : 0 ≤ Real.log (R : ℝ) ^ Fintype.card ι :=
    pow_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr hR.le)) _
  have hm :=
    (hmass A B (W * p) hAB).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hJ hlog) hC.le)
  have hY : 0 ≤ (Y : ℝ) / (W * p : ℕ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  refine (hroot A B (W * p) v R Y p hAB hR hp hpR U hi hsize).trans ?_
  calc
    _ ≤ ((Y : ℝ) / (W * p : ℕ)) * (K * l) ^ 2 * (C * (Real.log R ^ Fintype.card ι * J)) :=
      mul_le_mul_of_nonneg_left hm (mul_nonneg hY (sq_nonneg _))
    _ = _ := by
      simp only [Nat.cast_mul, div_eq_mul_inv, mul_inv_rev, mul_pow]; ring

/-- At rough parameters the concrete Maynard weight has a uniform
pointwise upper bound at the scale of the main-term Euler factor.
The constant only depends on the tuple dimension and prime-factor bounds. -/
public theorem maynard_rough_weight_log_le {ι : Type*} [Fintype ι] (b c : ℕ) :
    ∃ C : ℝ,
      0 < C ∧
        ∀ᶠ R : ℕ in Filter.atTop,
          ∀ (A B : ι → ℕ) (W : ℕ),
            (∀ i, (A i).Coprime (B i)) →
              let P := (Finset.range (R + 1)).filter Nat.Prime
              let J :=
                ∏ p ∈ P, (1 + ∑ i, maynardEulerAlpha A B W p i) * (1 - 1 / (p : ℝ)) ^ Fintype.card ι
              let S := maynardAffineInput A B W R
              ∀ {t : ℕ} {z : ℝ},
                1 < z →
                  (∀ i, 0 < A i * t + B i ∧ ((A i * t + B i : ℕ) : ℝ) ≤ z ^ b) →
                  (∀ i, ∀ p ∈ (A i * t + B i).primeFactors, z ≤ (p : ℝ)) →
                  (∏ i, (A i * t + B i) : ℕ).primeFactors.card ≤ c →
                  tupleSieveWeight Finset.univ (maynardDivisorTuples S R) (fun i n ↦ A i * n + B i)
                      (maynardAffineCoeff A B W R) t ≤
                    C * (Real.log R ^ Fintype.card ι * J) ^ 2 := by
  obtain ⟨K, hK, hmass⟩ := maynard_seed_mass_log_le (ι := ι)
  let a : ℝ := 2 ^ (b * Fintype.card ι) * 2 ^ c
  have ha : 0 < a := mul_pos (pow_pos zero_lt_two _) (pow_pos zero_lt_two _)
  refine ⟨(a * K) ^ 2, pow_pos (mul_pos ha hK) _, ?_⟩
  filter_upwards [hmass, Filter.eventually_ge_atTop (1 : ℕ)] with R hm hR
  intro A B W hAB P J S t z hz hL hrough hc
  let H := ∑ r ∈ S, (1 : ℝ) / sieveLocalDenom (affineSieveRootCount Finset.univ A B) (∏ i, r i)
  have hH : 0 ≤ H := Finset.sum_nonneg fun _ _ ↦ div_nonneg zero_le_one (Nat.cast_nonneg _)
  have hmass' : H ≤ K * (Real.log R ^ Fintype.card ι * J) := hm A B W hAB
  refine (maynard_affine_rough_weight_le A B W R hAB hR hz hL hrough hc).trans ?_
  change ((2 : ℝ) ^ (b * Fintype.card ι) * (2 ^ c * H)) ^ 2 ≤ _
  calc
    _ = (a * H) ^ 2 := by rw [← mul_assoc]
    _ ≤ (a * (K * (Real.log R ^ Fintype.card ι * J))) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg ha.le hH) (mul_le_mul_of_nonneg_left hmass' ha.le) 2
    _ = _ := by rw [← mul_assoc, mul_pow]

/-- A positive margin on the main-term scale after the small-factor loss
gives the desired logarithmic count. The common Euler factor in the
pointwise weight cap allows this comparison even when that factor is small. -/
public theorem maynard_five_count_of_margin {ι : Type*} [Fintype ι] (b c W : ℕ)
    (hk : 0 < Fintype.card ι) (hW : 0 < W) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ,
      0 < δ ∧
        ∀ᶠ R : ℕ in Filter.atTop,
          ∀ (A B : ι → ℕ),
            (∀ i, (A i).Coprime (B i)) →
              let k := Fintype.card ι
              let P := (Finset.range (R + 1)).filter Nat.Prime
              let J := ∏ p ∈ P, (1 + ∑ i, maynardEulerAlpha A B W p i) * (1 - 1 / (p : ℝ)) ^ k
              let S := maynardAffineInput A B W R
              let L (i : ι) (t : ℕ) := A i * t + B i
              let w :=
                tupleSieveWeight Finset.univ (maynardDivisorTuples S R) L
                  (maynardAffineCoeff A B W R)
              let hits (t : ℕ) := (Finset.univ.filter fun i ↦ (L i t).Prime).card
              ∀ (T : Finset ℕ) (bad : ℕ → Prop) [DecidablePred bad],
                ∀ {Y : ℕ} {z : ℝ},
                  R ≤ Y →
                    1 < z →
                    (∀ t ∈ T, ∀ i, 0 < L i t ∧ (L i t : ℝ) ≤ z ^ b) →
                    (∀ t ∈ T, ¬bad t → ∀ i, ∀ p ∈ (L i t).primeFactors, z ≤ (p : ℝ)) →
                    (∀ t ∈ T, ¬bad t → (∏ i, L i t : ℕ).primeFactors.card ≤ c) →
                    η * ((Y : ℝ) / W) * (Real.log R ^ k * J) + 4 * (∑ t ∈ T, w t) +
                        (k : ℝ) * (∑ t ∈ T with bad t, w t) ≤
                      ∑ t ∈ T, w t * hits t →
                    δ * ((Y : ℝ) / Real.log Y ^ k) ≤
                      ((T.filter (fun t ↦ 5 ≤ hits t)).card : ℝ) := by
  obtain ⟨C, hC, hcap⟩ := maynard_rough_weight_log_le (ι := ι) b c
  obtain ⟨J₀, hJ₀, hupper⟩ := maynard_euler_uniform_upper (ι := ι)
  let k : ℝ := Fintype.card ι
  let δ := η / (k * C * J₀ * (W : ℝ))
  have hk₀ : 0 < k := Nat.cast_pos.mpr hk
  have hW₀ : 0 < (W : ℝ) := Nat.cast_pos.mpr hW
  have hd : 0 < k * C * J₀ * (W : ℝ) := mul_pos (mul_pos (mul_pos hk₀ hC) hJ₀) hW₀
  refine ⟨δ, div_pos hη hd, ?_⟩
  filter_upwards [hcap, Filter.eventually_gt_atTop (1 : ℕ)] with R hcap hR
  intro A B hAB n P J S L w hits T bad _ Y z hRY hz hL hrough hcard hmoment
  let V := Real.log R ^ n * J
  have hlog : 0 < Real.log (R : ℝ) := Real.log_pos (Nat.one_lt_cast.mpr hR)
  have hlogY : 0 < Real.log (Y : ℝ) := Real.log_pos (Nat.one_lt_cast.mpr (hR.trans_le hRY))
  have hP (p : ℕ) (hp : p ∈ P) := (Finset.mem_filter.mp hp).2
  have hJ : 0 < J := by
    refine Finset.prod_pos fun p hp ↦ mul_pos ?_ (pow_pos ?_ _)
    · exact
        add_pos_of_pos_of_nonneg zero_lt_one
          (Finset.sum_nonneg fun i _ ↦ (maynard_euler_alpha_bounds A B W (hP p hp) hAB i).1)
    · exact
        sub_pos.mpr
          ((div_lt_one (Nat.cast_pos.mpr (hP p hp).pos)).mpr (Nat.one_lt_cast.mpr (hP p hp).one_lt))
  have hV : 0 < V := mul_pos (pow_pos hlog _) hJ
  have hvol : V ≤ Real.log Y ^ n * J₀ := by
    have hlogle := Real.log_le_log (Nat.cast_pos.mpr (zero_lt_one.trans hR)) (Nat.cast_le.mpr hRY)
    exact
      mul_le_mul (pow_le_pow_left₀ hlog.le hlogle _) (hupper A B W hAB P hP) hJ.le
        (pow_nonneg hlogY.le _)
  have hscale :
    δ * ((Y : ℝ) / Real.log Y ^ n) * ((n : ℝ) * (C * V ^ 2)) ≤ η * ((Y : ℝ) / W) * V := by
    have haux : V / (Real.log Y ^ n * J₀) ≤ 1 :=
      (div_le_one (mul_pos (pow_pos hlogY _) hJ₀)).mpr hvol
    calc
      _ = η * ((Y : ℝ) / W) * V * (V / (Real.log Y ^ n * J₀)) := by
        change η / (k * C * J₀ * (W : ℝ)) * ((Y : ℝ) / Real.log Y ^ n) * (k * (C * V ^ 2)) = _
        simp only [div_eq_mul_inv, mul_inv_rev, pow_two]
        calc
          _ =
              η * ((Y : ℝ) * (W : ℝ)⁻¹) * V * (V * ((Real.log Y ^ n)⁻¹ * J₀⁻¹)) * (C⁻¹ * C) *
                (k⁻¹ * k) :=
            by ring
          _ = _ := by
            simp only [inv_mul_cancel₀ hC.ne', inv_mul_cancel₀ hk₀.ne', mul_one]
            ring
      _ ≤ _ :=
        mul_le_of_le_one_right
          (mul_nonneg (mul_nonneg hη.le (div_nonneg (Nat.cast_nonneg _) hW₀.le)) hV.le) haux
  refine
    five_count_of_penalized_moments T hits w bad hk (mul_pos hC (sq_pos_of_pos hV))
      (fun t _ ↦ tuple_sieve_weight_nonneg _ _ _ _ t) (fun _ _ ↦ Finset.card_filter_le _ _) ?_ ?_
  · exact fun t ht hbad _ ↦ hcap A B W hAB hz (hL t ht) (hrough t ht hbad) (hcard t ht hbad)
  · exact (add_le_add (add_le_add hscale (le_refl _)) (le_refl _)).trans hmoment

/-- The prime prefix weighted by squared logarithms is at most twice
the squared logarithm of the cutoff. Counting multiples turns the
first logarithmic weight into the product of the distinct divisors of
each integer, which is bounded by that integer. -/
public theorem prime_log_sq_recip_prefix_le {H : ℕ} (hH : 0 < H) :
    (∑ p ∈ (Finset.range (H + 1)).filter Nat.Prime, Real.log p ^ 2 / (p : ℝ)) ≤
      2 * Real.log H ^ 2 := by
  let P := (Finset.range (H + 1)).filter Nat.Prime
  let T := Finset.Ioc 0 H
  have hH₀ : 0 < (H : ℝ) := Nat.cast_pos.mpr hH
  have hlog : 0 ≤ Real.log (H : ℝ) := Real.log_natCast_nonneg _
  have hP (p : ℕ) (hp : p ∈ P) : p.Prime ∧ p ≤ H := by
    have h := Finset.mem_filter.mp hp
    exact ⟨h.2, Nat.lt_succ_iff.mp (Finset.mem_range.mp h.1)⟩
  have hdivsum : (∑ p ∈ P, ((H / p : ℕ) : ℝ) * Real.log p) ≤ H * Real.log H := by
    have hconv (p : ℕ) :
      ((H / p : ℕ) : ℝ) * Real.log p = ∑ n ∈ T, if p ∣ n then Real.log p else 0 := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Nat.Ioc_filter_dvd_card_eq_div]
    simp only [hconv]
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ _n ∈ T, Real.log H := by
        refine Finset.sum_le_sum fun n hn ↦ ?_
        have hn' := Finset.mem_Ioc.mp hn
        have hset : P.filter (fun p ↦ p ∣ n) = n.primeFactors := by
          ext p
          rw [Finset.mem_filter, Nat.mem_primeFactors]
          exact
            ⟨fun h ↦ ⟨(hP p h.1).1, h.2, hn'.1.ne'⟩, fun h ↦
              ⟨Finset.mem_filter.mpr
                  ⟨Finset.mem_range.mpr
                      (Nat.lt_succ_of_le ((Nat.le_of_dvd hn'.1 h.2.1).trans hn'.2)),
                    h.1⟩,
                h.2.1⟩⟩
        rw [← Finset.sum_filter, hset, ← Real.log_prod]
        · rw [← Nat.cast_prod]
          have hd := Nat.prod_primeFactors_dvd n
          have hpos : 0 < (∏ p ∈ n.primeFactors, p : ℕ) := Nat.pos_of_dvd_of_pos hd hn'.1
          exact
            Real.log_le_log (Nat.cast_pos.mpr hpos)
              (Nat.cast_le.mpr ((Nat.le_of_dvd hn'.1 hd).trans hn'.2))
        · exact fun p hp ↦ Nat.cast_ne_zero.mpr (Nat.mem_primeFactors.mp hp).1.ne_zero
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ioc, Nat.sub_zero]
  have hlinear : (∑ p ∈ P, Real.log p / (p : ℝ)) ≤ 2 * Real.log H := by
    apply le_of_mul_le_mul_left _ hH₀
    calc
      _ ≤ 2 * ∑ p ∈ P, ((H / p : ℕ) : ℝ) * Real.log p := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_le_sum fun p hp ↦ ?_
        obtain ⟨hpp, hpH⟩ := hP p hp
        have hquot : 1 ≤ H / p :=
          (Nat.le_div_iff_mul_le hpp.pos).mpr (by simpa only [one_mul] using hpH)
        have hmul : H ≤ 2 * (H / p) * p := by
          have hqp : p ≤ (H / p) * p := by simpa only [one_mul] using Nat.mul_le_mul_right p hquot
          have hrem := (Nat.mod_lt H hpp.pos).le.trans hqp
          have he := Nat.mod_add_div H p
          rw [mul_comm p] at he
          calc
            H = H % p + (H / p) * p := he.symm
            _ ≤ (H / p) * p + (H / p) * p := Nat.add_le_add_right hrem _
            _ = _ := by rw [two_mul, add_mul]
        have hh : (H : ℝ) / p ≤ 2 * ((H / p : ℕ) : ℝ) := by
          apply (div_le_iff₀ (Nat.cast_pos.mpr hpp.pos)).mpr
          exact_mod_cast hmul
        calc
          _ = ((H : ℝ) / p) * Real.log p := by
            rw [div_eq_mul_inv, div_eq_mul_inv]; ring
          _ ≤ _ := by
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right hh (Real.log_natCast_nonneg _)
      _ ≤ _ := by
        rw [mul_left_comm (H : ℝ) 2]
        exact mul_le_mul_of_nonneg_left hdivsum zero_le_two
  change (∑ p ∈ P, _) ≤ _
  calc
    _ ≤ Real.log H * ∑ p ∈ P, Real.log p / (p : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun p hp ↦ ?_
      rw [pow_two, mul_div_assoc]
      exact
        mul_le_mul_of_nonneg_right
          (Real.log_le_log (Nat.cast_pos.mpr (hP p hp).1.pos) (Nat.cast_le.mpr (hP p hp).2))
          (div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _))
    _ ≤ Real.log H * (2 * Real.log H) := mul_le_mul_of_nonneg_left hlinear hlog
    _ = _ := by ring

/-- For any set of tested primes through a cutoff at most `R^ε`,
the sum of the fixed-root logarithmic factors is at most `2 * ε^2`.
This is the total small-factor saving after the individual main terms
have been written in the fixed-root form. -/
public theorem prime_root_cost_sum_le {R H : ℕ} (hR : 1 < R) (hH : 0 < H) {ε : ℝ}
    (hcut : (H : ℝ) ≤ (R : ℝ) ^ ε) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ p ≤ H) :
    (∑ p ∈ P, (Real.log p / Real.log R) ^ 2 / (p : ℝ)) ≤ 2 * ε ^ 2 := by
  have hlog : 0 < Real.log (R : ℝ) := Real.log_pos (Nat.one_lt_cast.mpr hR)
  have hHlog : 0 ≤ Real.log (H : ℝ) := Real.log_natCast_nonneg _
  have hlogle : Real.log (H : ℝ) ≤ ε * Real.log R := by
    have h := Real.log_le_log (Nat.cast_pos.mpr hH) hcut
    rwa [Real.log_rpow (Nat.cast_pos.mpr (zero_lt_one.trans hR))] at h
  have hnorm : Real.log (H : ℝ) / Real.log R ≤ ε := (div_le_iff₀ hlog).mpr hlogle
  have hsub : P ⊆ (Finset.range (H + 1)).filter Nat.Prime := fun p hp ↦
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hP p hp).2), (hP p hp).1⟩
  calc
    _ = (∑ p ∈ P, Real.log p ^ 2 / (p : ℝ)) / Real.log R ^ 2 := by
      rw [Finset.sum_div]
      exact
        Finset.sum_congr rfl fun p _ ↦ by
          simp only [div_eq_mul_inv]
          ring
    _ ≤ (2 * Real.log H ^ 2) / Real.log R ^ 2 := by
      refine
        div_le_div_of_nonneg_right (le_trans ?_ (prime_log_sq_recip_prefix_le hH)) (sq_nonneg _)
      exact
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ ↦
          div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
    _ = 2 * (Real.log H / Real.log R) ^ 2 := by rw [div_pow, mul_div_assoc]
    _ ≤ _ :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg hHlog hlog.le) hnorm _) zero_le_two

/-- The deterministic root selector depends only on the parameter
modulo the tested prime. The set of vanishing affine forms is unchanged. -/
private theorem affine_root_index_eq_of_mod {ι : Type*} (I : Finset ι) (A B : ι → ℕ) {p r s : ℕ}
    (h : r ≡ s [MOD p]) :
    sieveRootIndex I (fun k t ↦ A k * t + B k) p r =
      sieveRootIndex I (fun k t ↦ A k * t + B k) p s := by
  classical
  have he : (fun k ↦ k ∈ I ∧ p ∣ A k * r + B k) = (fun k ↦ k ∈ I ∧ p ∣ A k * s + B k) := by
    funext k
    apply propext
    have h' := (h.mul_left (A k)).add_right (B k)
    exact
      and_congr_right fun _ ↦
        ⟨fun hr ↦ Nat.modEq_zero_iff_dvd.mp (h'.symm.trans (Nat.modEq_zero_iff_dvd.mpr hr)),
          fun hs ↦ Nat.modEq_zero_iff_dvd.mp (h'.trans (Nat.modEq_zero_iff_dvd.mpr hs))⟩
  unfold sieveRootIndex
  convert congrArg (fun f : ι → Prop ↦ if h : ∃ k, f k then some h.choose else none) he using 1 <;>
    congr 1

/-- A tested prime that already divides the initial modulus has no
compatible root on a residue avoiding that prime. -/
private theorem affine_factor_root_none_of_dvd {A B W v p : ℕ} (hp : p.Prime) (hW : p ∣ W)
    (hv : (A * v + B).Coprime W) : affineFactorRoot A B W v p = none := by
  classical
  refine dite_eq_right ?_
  rintro ⟨r, hr, hdiv⟩
  have h := ((hr.of_dvd hW).mul_left A).add_right B
  exact
    (hp.coprime_iff_not_dvd.mp ((hv.of_dvd_right hW).symm))
      (Nat.modEq_zero_iff_dvd.mp (h.symm.trans (Nat.modEq_zero_iff_dvd.mpr hdiv)))

/-- Each specified prime factor costs at most the ordinary Euler scale
times the fixed-root logarithmic saving. The initial modulus contains
all primes through twice the dimension, and its chosen residue
avoids those primes in every form. -/
public theorem maynard_factor_main_euler_le {ι : Type*} [Fintype ι] :
    ∃ C : ℝ,
      0 ≤ C ∧
        ∀ᶠ R : ℕ in Filter.atTop,
          ∀ (A B : ι → ℕ) (W v Y : ℕ),
            (∀ k, (A k).Coprime (B k)) →
              (∀ k, (A k * v + B k).Coprime W) →
                (∀ p, p.Prime → p ≤ 2 * Fintype.card ι → p ∣ W) →
                  ∀ (j : ι) {p : ℕ},
                    p.Prime →
                      p ≤ R →
                        let P := (Finset.range (R + 1)).filter Nat.Prime
                        let J :=
                          ∏ q ∈ P,
                            (1 + ∑ k, maynardEulerAlpha A B W q k) *
                              (1 - 1 / (q : ℝ)) ^ Fintype.card ι
                        let S := maynardAffineInput A B W R
                        let D := maynardDivisorTuples S R
                        let c := maynardAffineCoeff A B W R
                        |dyadicTupleFactorMain D A B c W v Y j p| ≤
                          C * ((Real.log p / Real.log R) ^ 2 / (p : ℝ)) *
                            (((Y : ℝ) / W) * (Real.log R ^ Fintype.card ι * J)) := by
  classical
  obtain ⟨C, hC, hroot⟩ := maynard_root_main_euler_le (ι := ι)
  refine ⟨C, hC, ?_⟩
  filter_upwards [hroot, Filter.eventually_gt_atTop (1 : ℕ)] with R hroot hR
  intro A B W v Y hAB hv hsmall j p hp hpR P J S D c
  have hJ : 0 ≤ J :=
    Finset.prod_nonneg fun q hq ↦ by
      have hprime := (Finset.mem_filter.mp hq).2
      exact
        mul_nonneg
          (add_nonneg zero_le_one
            (Finset.sum_nonneg fun k _ ↦ (maynard_euler_alpha_bounds A B W hprime hAB k).1))
          (pow_nonneg
            (sub_nonneg.mpr
              (div_le_one_of_le₀ (Nat.one_le_cast.mpr hprime.one_le) (Nat.cast_nonneg _)))
            _)
  have hpos :
    0 ≤
      C * ((Real.log p / Real.log R) ^ 2 / (p : ℝ)) *
        (((Y : ℝ) / W) * (Real.log R ^ Fintype.card ι * J)) :=
    mul_nonneg (mul_nonneg hC (div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)))
      (mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        (mul_nonneg (pow_nonneg (Real.log_natCast_nonneg _) _) hJ))
  by_cases hpW : p ∣ W
  · rw [dyadicTupleFactorMain, affine_factor_root_none_of_dvd hp hpW (hv j), Option.elim_none,
      abs_zero]
    exact hpos
  have hWp : W.Coprime p := (hp.coprime_iff_not_dvd.mpr hpW).symm
  have hlarge : 2 * Fintype.card ι < p := lt_of_not_ge (fun h ↦ hpW (hsmall _ hp h))
  by_cases h : ∃ t : ℕ, t ≡ v [MOD W] ∧ p ∣ A j * t + B j
  · let r := h.choose
    have hr : affineFactorRoot (A j) (B j) W v p = some r := dite_eq_left h
    obtain ⟨i, _, hi, hik⟩ :=
      sieve_root_index_exists (I := Finset.univ) (L := fun k u ↦ A k * u + B k) (r := r) (p := p)
        ⟨j, Finset.mem_univ j, h.choose_spec.2⟩
    let U := sievePrimeChoices Finset.univ A B p
    have hU : i ∈ U :=
      Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, r % p, Finset.mem_range.mpr (Nat.mod_lt _ hp.pos),
          (affine_root_index_eq_of_mod Finset.univ A B (Nat.mod_modEq r p)).trans hik⟩
    have hcard : U.card ≤ Fintype.card ι := Finset.card_le_univ _
    have hsize : 2 * U.card < p := (Nat.mul_le_mul_left 2 hcard).trans_lt hlarge
    rw [maynard_factor_main_eq_root A B W v R Y j hp hWp hlarge hAB hR hr hik hi]
    exact hroot A B W r Y p hAB hp.one_le hpR U hU hsize
  · have hr : affineFactorRoot (A j) (B j) W v p = none := dite_eq_right h
    rw [dyadicTupleFactorMain, hr, Option.elim_none, abs_zero]
    exact hpos

/-- Sum the small-factor main terms over all tested primes and forms.
For primes through `R^ε` the loss is at most a constant times
`ε²` of the common scale. The constant depends only on the dimension. -/
public theorem maynard_factor_main_sum_le {ι : Type*} [Fintype ι] :
    ∃ C : ℝ,
      0 ≤ C ∧
        ∀ᶠ R : ℕ in Filter.atTop,
          ∀ (A B : ι → ℕ) (W v Y : ℕ),
            (∀ k, (A k).Coprime (B k)) →
              (∀ k, (A k * v + B k).Coprime W) →
                (∀ p, p.Prime → p ≤ 2 * Fintype.card ι → p ∣ W) →
                  ∀ {H : ℕ} {ε : ℝ},
                    0 < H →
                      H ≤ R →
                        (H : ℝ) ≤ (R : ℝ) ^ ε →
                          ∀ Q : Finset ℕ,
                            (∀ p ∈ Q, p.Prime ∧ p ≤ H) →
                              let P := (Finset.range (R + 1)).filter Nat.Prime
                              let J :=
                                ∏ q ∈ P,
                                  (1 + ∑ k, maynardEulerAlpha A B W q k) *
                                    (1 - 1 / (q : ℝ)) ^ Fintype.card ι
                              let S := maynardAffineInput A B W R
                              let D := maynardDivisorTuples S R
                              let c := maynardAffineCoeff A B W R
                              (∑ j : ι, ∑ p ∈ Q, dyadicTupleFactorMain D A B c W v Y j p) ≤
                                C * ε ^ 2 *
                                  (((Y : ℝ) / W) * (Real.log R ^ Fintype.card ι * J)) := by
  obtain ⟨C, hC, hbound⟩ := maynard_factor_main_euler_le (ι := ι)
  let k : ℝ := Fintype.card ι
  have hk : 0 ≤ k := Nat.cast_nonneg _
  refine ⟨k * C * 2, mul_nonneg (mul_nonneg hk hC) zero_le_two, ?_⟩
  filter_upwards [hbound, Filter.eventually_gt_atTop (1 : ℕ)] with R hbound hR
  intro A B W v Y hAB hv hsmall H ε hH hHR hcut Q hQ P J S D c
  let V := ((Y : ℝ) / W) * (Real.log R ^ Fintype.card ι * J)
  let a (p : ℕ) := (Real.log p / Real.log R) ^ 2 / (p : ℝ)
  have hJ : 0 ≤ J :=
    Finset.prod_nonneg fun q hq ↦ by
      have hprime := (Finset.mem_filter.mp hq).2
      exact
        mul_nonneg
          (add_nonneg zero_le_one
            (Finset.sum_nonneg fun j _ ↦ (maynard_euler_alpha_bounds A B W hprime hAB j).1))
          (pow_nonneg
            (sub_nonneg.mpr
              (div_le_one_of_le₀ (Nat.one_le_cast.mpr hprime.one_le) (Nat.cast_nonneg _)))
            _)
  have hV : 0 ≤ V :=
    mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (mul_nonneg (pow_nonneg (Real.log_natCast_nonneg _) _) hJ)
  have hs : (∑ p ∈ Q, a p) ≤ 2 * ε ^ 2 := prime_root_cost_sum_le hR hH hcut Q hQ
  calc
    _ ≤ ∑ _j : ι, ∑ p ∈ Q, C * a p * V := by
      refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun p h ↦ ?_
      exact
        (le_abs_self _).trans (hbound A B W v Y hAB hv hsmall j (hQ p h).1 ((hQ p h).2.trans hHR))
    _ = k * (C * (∑ p ∈ Q, a p) * V) := by
      have he : (∑ p ∈ Q, C * a p * V) = C * (∑ p ∈ Q, a p) * V := by
        rw [Finset.mul_sum, Finset.sum_mul]
      rw [he, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    _ ≤ k * (C * (2 * ε ^ 2) * V) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs hC) hV) hk
    _ = _ := by ring

end PseudoPrime.AnalyticNumberTheory.AGP
