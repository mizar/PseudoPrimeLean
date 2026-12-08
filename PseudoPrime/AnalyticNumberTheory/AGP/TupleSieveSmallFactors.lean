/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.AGP.TupleSieveMoments

/-! # Small-factor losses for multidimensional Selberg weights -/

namespace PseudoPrime.AnalyticNumberTheory.AGP

/-- The sum of the squared pair-weight bounds through `N` is at most `C² N`
times a fixed power of `1 + log N`. Insert a reciprocal modulus and bound the
result by the harmonic estimate for distinct-prime-factor weights. -/
private theorem dyadic_tuple_class_budget_le (k : ℕ) {N : ℕ} {Q : Finset ℕ} {C : ℝ}
    (hN : 1 ≤ N) (hQ : Q ⊆ Finset.Icc 1 N) :
    (∑ q ∈ Q, ((2 : ℝ) ^ (q.primeFactors.card * k) * C) ^ 2) ≤
      C ^ 2 * ((N : ℝ) * (1 + Real.log N) ^ (2 ^ (2 * k) : ℕ)) := by
  let b : ℕ := 2 ^ (2 * k)
  have hweight (q : ℕ) : ((2 : ℝ) ^ (q.primeFactors.card * k)) ^ 2 =
      (b : ℝ) ^ q.primeFactors.card := by
    simp only [b, ← pow_mul, Nat.cast_pow, Nat.cast_ofNat]
    congr 1
    ring
  calc
    _ = C ^ 2 * ∑ q ∈ Q, (b : ℝ) ^ q.primeFactors.card := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun q _ ↦ by
        rw [mul_pow, hweight, mul_comm]
    _ ≤ C ^ 2 * ((N : ℝ) * ∑ q ∈ Q, (b : ℝ) ^ q.primeFactors.card / q) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg C)
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro q hq
      have hmem := Finset.mem_Icc.mp (hQ hq)
      have hq' : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hmem.1)
      calc
        _ = (q : ℝ) * ((b : ℝ) ^ q.primeFactors.card / q) := by
          rw [mul_comm, div_mul_cancel₀ _ hq']
        _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hmem.2)
          (div_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg _))
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (Arithmetic.prime_factor_weight_recip_sum_le hN hQ b)
        (Nat.cast_nonneg _)) (sq_nonneg C)

/-- The dyadic parameter moment differs from its compatible-class main terms
by at most the sum of the absolute pair weights. Each integer residue count
has error at most one, so only a positive bound on the combined moduli is needed. -/
public theorem dyadic_tuple_count_error {ι : Type*} [Fintype ι]
    (D : Finset (ι → ℕ)) (A B : ι → ℕ) (coeff : (ι → ℕ) → ℝ) (W v Y : ℕ)
    (Q : Finset ℕ) {N : ℕ} {C : ℝ} (hN : 1 ≤ N) (hcut : Q ⊆ Finset.Icc 1 N)
    (hC : 0 ≤ C) (hc : ∀ d ∈ D, |coeff d| ≤ C)
    (hD : ∀ d ∈ D, ∀ i, Squarefree (d i))
    (hA : ∀ d ∈ D, ∀ i, (d i).Coprime (A i))
    (hQ : ∀ d ∈ D, ∀ e ∈ D, tuplePairModulus Finset.univ W d e ∈ Q) :
    |(∑ t ∈ Finset.Ico Y (2 * Y) with t ≡ v [MOD W],
      tupleSieveWeight Finset.univ D (fun i n ↦ A i * n + B i) coeff t) -
      ∑ d ∈ D, ∑ e ∈ D, coeff d * coeff e *
        ((tuplePairRoot Finset.univ A B d e W v).elim 0
          (fun _ ↦ (Y : ℝ) / tuplePairModulus Finset.univ W d e))| ≤
      C ^ 2 * ((N : ℝ) * (1 + Real.log N) ^ (2 ^ (2 * Fintype.card ι) : ℕ)) := by
  have hm := tuple_sieve_moment_error Finset.univ D A B coeff W v (Finset.Ico Y (2 * Y))
    (fun _ ↦ 1) Q (fun q _ ↦ (Y : ℝ) / q) (fun _ ↦ 1)
    (fun d hd i _ ↦ hA d hd i) hQ (fun _ _ ↦ zero_le_one) (fun d hd e he r _ ↦ by
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
      exact dyadic_residue_error Y _ r (Finset.mem_Icc.mp (hcut (hQ d hd e he))).1)
  simp only [mul_one] at hm
  exact hm.trans ((Finset.sum_le_sum fun q hq ↦
    tuple_pair_fiber_weight_le D coeff W (Finset.mem_Icc.mp (hcut hq)).1 hC hc hD).trans
    (dyadic_tuple_class_budget_le _ hN hcut))

/-- Choose a representative of the initial residue class on which the tested
factor divides the affine value. Return `none` if the two tests are incompatible. -/
@[expose] public noncomputable def affineFactorRoot (A B W v p : ℕ) : Option ℕ := by
  classical
  exact if h : ∃ t : ℕ, t ≡ v [MOD W] ∧ p ∣ A * t + B then some h.choose else none

/-- For an invertible slope, the two tests select one class modulo the least common multiple. -/
private theorem affine_factor_class_iff {A B W v p r : ℕ}
    (hr : r ≡ v [MOD W]) (hd : p ∣ A * r + B) (hA : p.Coprime A) (t : ℕ) :
    (t ≡ v [MOD W] ∧ p ∣ A * t + B) ↔ t ≡ r [MOD Nat.lcm W p] := by
  have he : p ∣ A * t + B ↔ t ≡ r [MOD p] := by
    constructor
    · intro ht
      have h := (Nat.modEq_zero_iff_dvd.mpr ht).trans (Nat.modEq_zero_iff_dvd.mpr hd).symm
      exact Nat.ModEq.cancel_left_of_coprime hA (h.add_right_cancel' B)
    · intro ht
      exact Nat.modEq_zero_iff_dvd.mp
        (((ht.mul_left A).add_right B).trans (Nat.modEq_zero_iff_dvd.mpr hd))
  rw [he, ← Nat.modEq_and_modEq_iff_modEq_lcm]
  exact and_congr_left' ⟨fun h ↦ h.trans hr.symm, fun h ↦ h.trans hr⟩

/-- The dyadic main term for the weighted mass with `p` dividing the `i`th form.
Refine the initial congruence by the divisibility condition before evaluating
the two-tuple main term. An incompatible refinement contributes zero. -/
@[expose] public noncomputable def dyadicTupleFactorMain {ι : Type*} [Fintype ι]
    (D : Finset (ι → ℕ)) (A B : ι → ℕ) (coeff : (ι → ℕ) → ℝ) (W v Y : ℕ)
    (i : ι) (p : ℕ) : ℝ :=
  (affineFactorRoot (A i) (B i) W v p).elim 0 fun r ↦
    ∑ d ∈ D, ∑ e ∈ D, coeff d * coeff e *
      ((tuplePairRoot Finset.univ A B d e (Nat.lcm W p) r).elim 0
        (fun _ ↦ (Y : ℝ) / tuplePairModulus Finset.univ (Nat.lcm W p) d e))

/-- Approximate the dyadic weighted mass for a specified prime factor by its
refined-class main term. A compatible root gives the ordinary integer moment
with base modulus `lcm W p`; an incompatible root gives zero mass. -/
public theorem dyadic_tuple_factor_error {ι : Type*} [Fintype ι]
    (D : Finset (ι → ℕ)) (A B : ι → ℕ) (coeff : (ι → ℕ) → ℝ)
    (W v Y : ℕ) (i : ι) {p N : ℕ} {C : ℝ}
    (hp : p.Prime) (hAB : (A i).Coprime (B i)) (hN : 1 ≤ N)
    (hC : 0 ≤ C) (hc : ∀ d ∈ D, |coeff d| ≤ C)
    (hD : ∀ d ∈ D, ∀ j, Squarefree (d j))
    (hA : ∀ d ∈ D, ∀ j, (d j).Coprime (A j))
    (hQ : ∀ d ∈ D, ∀ e ∈ D,
      tuplePairModulus Finset.univ (Nat.lcm W p) d e ∈ Finset.Icc 1 N) :
    |(∑ t ∈ Finset.Ico Y (2 * Y) with t ≡ v [MOD W] ∧ p ∣ A i * t + B i,
      tupleSieveWeight Finset.univ D (fun j n ↦ A j * n + B j) coeff t) -
      dyadicTupleFactorMain D A B coeff W v Y i p| ≤
        C ^ 2 * ((N : ℝ) * (1 + Real.log N) ^ (2 ^ (2 * Fintype.card ι) : ℕ)) := by
  classical
  by_cases hr : ∃ r : ℕ, r ≡ v [MOD W] ∧ p ∣ A i * r + B i
  · simp only [dyadicTupleFactorMain, affineFactorRoot, dite_eq_left hr, Option.elim_some]
    have hpA := affine_root_coprime_slope hp hAB hr.choose_spec.2
    rw [Finset.filter_congr (fun t _ ↦
      affine_factor_class_iff hr.choose_spec.1 hr.choose_spec.2 hpA t)]
    exact dyadic_tuple_count_error D A B coeff (Nat.lcm W p) hr.choose Y
      (Finset.Icc 1 N) hN (fun _ h ↦ h) hC hc hD hA hQ
  · have he : (Finset.Ico Y (2 * Y)).filter (fun t ↦ t ≡ v [MOD W] ∧ p ∣ A i * t + B i) = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun t ht ↦ hr ⟨t, (Finset.mem_filter.mp ht).2⟩
    rw [he, Finset.sum_empty]
    simp only [dyadicTupleFactorMain, affineFactorRoot, dite_eq_right hr, Option.elim_none,
      sub_zero, abs_zero]
    exact mul_nonneg (sq_nonneg _) (mul_nonneg (Nat.cast_nonneg _)
      (pow_nonneg (add_nonneg zero_le_one (Real.log_nonneg (Nat.one_le_cast.mpr hN))) _))

/-- Sum the estimates for all tested prime divisors of all forms. A common
cutoff `N` above `W * z * R²` controls every refined modulus, so the additive
error is the per-test error multiplied by the number of tests. -/
public theorem dyadic_small_factor_sum_le {ι : Type*} [Fintype ι]
    (D : Finset (ι → ℕ)) (A B : ι → ℕ) (coeff : (ι → ℕ) → ℝ)
    (W v Y : ℕ) (P : Finset ℕ) {R z N : ℕ} {C : ℝ}
    (hW : 0 < W) (hN : 1 ≤ N) (hsize : W * z * R ^ 2 ≤ N)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≤ z) (hAB : ∀ i, (A i).Coprime (B i))
    (hC : 0 ≤ C) (hc : ∀ d ∈ D, |coeff d| ≤ C)
    (hD : ∀ d ∈ D, ∀ i, Squarefree (d i))
    (hA : ∀ d ∈ D, ∀ i, (d i).Coprime (A i))
    (hR : ∀ d ∈ D, (∏ i : ι, d i) ≤ R) :
    (∑ i : ι, ∑ p ∈ P, ∑ t ∈ Finset.Ico Y (2 * Y) with
      t ≡ v [MOD W] ∧ p ∣ A i * t + B i,
        tupleSieveWeight Finset.univ D (fun i n ↦ A i * n + B i) coeff t) ≤
      (∑ i : ι, ∑ p ∈ P, dyadicTupleFactorMain D A B coeff W v Y i p) +
        ((Fintype.card ι : ℝ) * P.card) *
          (C ^ 2 * ((N : ℝ) * (1 + Real.log N) ^ (2 ^ (2 * Fintype.card ι) : ℕ))) := by
  classical
  let err := C ^ 2 * ((N : ℝ) * (1 + Real.log N) ^ (2 ^ (2 * Fintype.card ι) : ℕ))
  have hcut (p : ℕ) (hp : p ∈ P) (d : ι → ℕ) (hd : d ∈ D) (e : ι → ℕ) (he : e ∈ D) :
      tuplePairModulus Finset.univ (Nat.lcm W p) d e ∈ Finset.Icc 1 N := by
    have hp₀ := (hP p hp).1.pos
    have hd₀ : ∀ j ∈ Finset.univ, 0 < d j := fun j _ ↦ Nat.pos_of_ne_zero (hD d hd j).ne_zero
    have he₀ : ∀ j ∈ Finset.univ, 0 < e j := fun j _ ↦ Nat.pos_of_ne_zero (hD e he j).ne_zero
    have hW' := Nat.lcm_pos hW hp₀
    apply Finset.mem_Icc.mpr
    refine ⟨(tuple_pair_modulus_bounds Finset.univ _ d e hW' hd₀ he₀).1, ?_⟩
    calc
      _ ≤ Nat.lcm W p * R ^ 2 := tuple_pair_modulus_le Finset.univ d e hW' hd₀ he₀
        (hR d hd) (hR e he)
      _ ≤ W * z * R ^ 2 := Nat.mul_le_mul_right _
        ((Nat.lcm_le_mul hW hp₀).trans (Nat.mul_le_mul_left W (hP p hp).2))
      _ ≤ N := hsize
  calc
    _ ≤ ∑ i : ι, ∑ p ∈ P, (dyadicTupleFactorMain D A B coeff W v Y i p + err) := by
      refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun p hp ↦ ?_
      have h := dyadic_tuple_factor_error D A B coeff W v Y i (hP p hp).1 (hAB i) hN
        hC hc hD hA (hcut p hp)
      exact ((sub_le_iff_le_add).mp ((le_abs_self _).trans h)).trans_eq (add_comm _ _)
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, err]
      rw [mul_assoc]

/-- A sufficient margin between dyadic main-term bounds forces at least `X`
parameters with five prime values. The input bounds control total and prime-hit
mass. The refined-class estimate pays for small factors, and roughness bounds
the weight at each successful parameter. -/
public theorem five_count_of_dyadic_tuple_main {ι : Type*} [Fintype ι]
    (D : Finset (ι → ℕ)) (A B : ι → ℕ) (coeff : (ι → ℕ) → ℝ)
    (W v Y : ℕ) (P : Finset ℕ) {R z N b : ℕ} {C X S₀ S₁ : ℝ}
    (hk : 0 < Fintype.card ι) (hz : 1 < z)
    (hW : 0 < W) (hN : 1 ≤ N) (hsize : W * z * R ^ 2 ≤ N)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≤ z) (hAB : ∀ i, (A i).Coprime (B i))
    (hC : 0 < C) (hc : ∀ d ∈ D, |coeff d| ≤ C)
    (hD : ∀ d ∈ D, ∀ i, Squarefree (d i))
    (hA : ∀ d ∈ D, ∀ i, (d i).Coprime (A i))
    (hR : ∀ d ∈ D, (∏ i : ι, d i) ≤ R)
    (hL : ∀ t ∈ Finset.Ico Y (2 * Y), ∀ i, 0 < A i * t + B i ∧
      ((A i * t + B i : ℕ) : ℝ) ≤ (z : ℝ) ^ b)
    (hrough : ∀ t ∈ Finset.Ico Y (2 * Y), ∀ i, ∀ p ∈ (A i * t + B i).primeFactors,
      (p : ℝ) < z → p ∈ P) :
    let T := (Finset.Ico Y (2 * Y)).filter (fun t ↦ t ≡ v [MOD W])
    let L (i : ι) (t : ℕ) := A i * t + B i
    let w := tupleSieveWeight Finset.univ D L coeff
    let k := Fintype.card ι
    let Wmax := ((2 : ℝ) ^ (b * k) * C) ^ 2
    let hits (t : ℕ) := (Finset.univ.filter fun i ↦ (L i t).Prime).card
    let loss := (∑ i : ι, ∑ p ∈ P, dyadicTupleFactorMain D A B coeff W v Y i p) +
      ((k : ℝ) * P.card) * (C ^ 2 * ((N : ℝ) * (1 + Real.log N) ^ (2 ^ (2 * k) : ℕ)))
    (∑ t ∈ T, w t) ≤ S₀ →
    S₁ ≤ ∑ t ∈ T, w t * hits t →
    X * ((k : ℝ) * Wmax) + 4 * S₀ + (k : ℝ) * loss ≤ S₁ →
    X ≤ (((Finset.Ico Y (2 * Y)).filter (fun t ↦ 5 ≤ hits t)).card : ℝ) := by
  intro T L w k Wmax hits loss hmass hhit hgap
  have hT : T ⊆ Finset.Ico Y (2 * Y) := Finset.filter_subset _ _
  have hsmall := dyadic_small_factor_sum_le D A B coeff W v Y P hW hN hsize hP hAB hC.le
    hc hD hA hR
  have hs : X ≤ ((T.filter (fun t ↦ 5 ≤ hits t)).card : ℝ) := by
    refine five_count_of_rough_tuple_moments D L coeff T P hk (Nat.one_lt_cast.mpr hz) hC
      hc hD (fun t ht ↦ hL t (hT ht)) (fun t ht ↦ hrough t (hT ht)) ?_
    have hmass' := mul_le_mul_of_nonneg_left hmass (by norm_num only : (0 : ℝ) ≤ 4)
    have hloss := mul_le_mul_of_nonneg_left hsmall (Nat.cast_nonneg k)
    have hmain := add_le_add (add_le_add (le_refl (X * ((k : ℝ) * Wmax))) hmass') hloss
    simpa only [T, L, w, k, Wmax, hits, loss, Finset.filter_filter] using
      hmain.trans (hgap.trans hhit)
  exact hs.trans (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset_filter _ hT)))

/-- If the number of tested primes times the modulus cutoff grows like a
fixed power `Y^γ` with `γ < 1`, the accumulated counting error still saves
any fixed logarithmic power. The coefficient size may have fixed logarithmic growth. -/
public theorem small_factor_error_le_log_pow (k a m : ℕ) {γ : ℝ} (hγ : γ < 1) :
    ∀ᶠ Y : ℝ in Filter.atTop, ∀ (J N : ℕ) {C : ℝ},
      1 ≤ N → (N : ℝ) ≤ Y → (J : ℝ) * N ≤ Y ^ γ → 0 ≤ C → C ≤ Real.log Y ^ a →
      ((k : ℝ) * J) * (C ^ 2 * ((N : ℝ) * (1 + Real.log N) ^ (2 ^ (2 * k) : ℕ))) ≤
        Y / Real.log Y ^ m := by
  let d : ℕ := 2 ^ (2 * k)
  have hb := Analysis.eventually_mul_one_add_log_pow_lt_rpow (Nat.cast_nonneg k)
    (sub_pos.mpr hγ) (a * 2 + (d + m))
  filter_upwards [hb, Filter.eventually_gt_atTop (1 : ℝ)] with Y hbudget hY J N C
    hN hNY hJN hC hc
  let G := 1 + Real.log Y
  have hYpos := zero_lt_one.trans hY
  have hlog := Real.log_pos hY
  have hG : 0 ≤ G := add_nonneg zero_le_one hlog.le
  have hnlog := Real.log_nonneg (Nat.one_le_cast.mpr hN)
  have hlogN := Real.log_le_log (Nat.cast_pos.mpr (Nat.zero_lt_one.trans_le hN)) hNY
  have hn : (1 + Real.log N) ^ d ≤ G ^ d :=
    pow_le_pow_left₀ (add_nonneg zero_le_one hnlog) (add_le_add (le_refl 1) hlogN) d
  have hg : Real.log Y ≤ G := by dsimp only [G]; linarith only
  have hc₂ : C ^ 2 ≤ G ^ (a * 2) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ hC (hc.trans (pow_le_pow_left₀ hlog.le hg _)) _
  have hm : Real.log Y ^ m ≤ G ^ m := pow_le_pow_left₀ hlog.le hg _
  apply (le_div_iff₀ (pow_pos hlog _)).mpr
  calc
    _ = ((J : ℝ) * N) * (k * (C ^ 2 * ((1 + Real.log N) ^ d * Real.log Y ^ m))) := by ring
    _ ≤ Y ^ γ * (k * (G ^ (a * 2) * (G ^ d * G ^ m))) := by
      have h1 := mul_le_mul hn hm (pow_nonneg hlog.le _) (pow_nonneg hG _)
      have h2 := mul_le_mul hc₂ h1 (mul_nonneg (pow_nonneg (add_nonneg zero_le_one hnlog) _)
        (pow_nonneg hlog.le _)) (pow_nonneg hG _)
      exact mul_le_mul hJN (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))
        (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (sq_nonneg _)
          (mul_nonneg (pow_nonneg (add_nonneg zero_le_one hnlog) _) (pow_nonneg hlog.le _))))
        (Real.rpow_nonneg hYpos.le _)
    _ ≤ Y ^ γ * Y ^ (1 - γ) := by
      rw [← pow_add, ← pow_add]
      exact mul_le_mul_of_nonneg_left hbudget.le (Real.rpow_nonneg hYpos.le _)
    _ = Y := by rw [← Real.rpow_add hYpos, show γ + (1 - γ) = 1 by ring, Real.rpow_one]

/-- Bounds for the initial modulus, the tested prime cutoff, and the divisor
product put every enlarged modulus within `⌊Y^(1/3)⌋`. They also bound the
product of the modulus cutoff and the number of tested primes. -/
public theorem dyadic_factor_modulus_budget {Y ε δ ρ : ℝ} {W z R J : ℕ}
    (hY : 1 ≤ Y) (hW : (W : ℝ) ≤ Y ^ ε) (hz : (z : ℝ) ≤ Y ^ δ)
    (hR : (R : ℝ) ≤ Y ^ ρ) (hJ : J ≤ z) (hbudget : ε + δ + 2 * ρ ≤ 1 / 3) :
    let N := ⌊Y ^ (1 / 3 : ℝ)⌋₊
    1 ≤ N ∧ (N : ℝ) ≤ Y ^ (1 / 3 : ℝ) ∧
      W * z * R ^ 2 ≤ N ∧ (J : ℝ) * N ≤ Y ^ (δ + 1 / 3) := by
  let N := ⌊Y ^ (1 / 3 : ℝ)⌋₊
  have hYpos := zero_lt_one.trans_le hY
  have hN : 1 ≤ N := Nat.le_floor (by
    simpa only [Nat.cast_one] using Real.one_le_rpow hY (by norm_num only : (0 : ℝ) ≤ 1 / 3))
  have hN' : (N : ℝ) ≤ Y ^ (1 / 3 : ℝ) := Nat.floor_le (Real.rpow_nonneg hYpos.le _)
  refine ⟨hN, hN', Nat.le_floor ?_, ?_⟩
  · calc
      ((W * z * R ^ 2 : ℕ) : ℝ) ≤ Y ^ ε * Y ^ δ * (Y ^ ρ) ^ 2 := by
        simp only [Nat.cast_mul, Nat.cast_pow]
        exact mul_le_mul
          (mul_le_mul hW hz (Nat.cast_nonneg _) (Real.rpow_nonneg hYpos.le _))
          (pow_le_pow_left₀ (Nat.cast_nonneg _) hR _) (sq_nonneg _)
          (mul_nonneg (Real.rpow_nonneg hYpos.le _) (Real.rpow_nonneg hYpos.le _))
      _ = Y ^ (ε + δ + 2 * ρ) := by
        rw [pow_two, ← Real.rpow_add hYpos ρ ρ, ← Real.rpow_add hYpos,
          ← Real.rpow_add hYpos, two_mul]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hY hbudget
  · exact (mul_le_mul ((Nat.cast_le.mpr hJ).trans hz) hN' (Nat.cast_nonneg _)
      (Real.rpow_nonneg hYpos.le _)).trans_eq (Real.rpow_add hYpos _ _).symm

/-- Choose the common modulus cutoff `⌊Y^(1/3)⌋` and turn the resulting
small-factor counting error into any fixed logarithmic saving. The two
exponent conditions control the enlarged moduli and the number of tests. -/
public theorem small_factor_budget_of_powers (k a m : ℕ) {ε δ ρ : ℝ}
    (hbudget : ε + δ + 2 * ρ ≤ 1 / 3) (hδ : δ + 1 / 3 < 1) :
    ∀ᶠ Y : ℝ in Filter.atTop, ∀ (W z R J : ℕ) {C : ℝ},
      (W : ℝ) ≤ Y ^ ε → (z : ℝ) ≤ Y ^ δ → (R : ℝ) ≤ Y ^ ρ → J ≤ z →
      0 ≤ C → C ≤ Real.log Y ^ a →
      let N := ⌊Y ^ (1 / 3 : ℝ)⌋₊
      W * z * R ^ 2 ≤ N ∧
        ((k : ℝ) * J) * (C ^ 2 * ((N : ℝ) * (1 + Real.log N) ^ (2 ^ (2 * k) : ℕ))) ≤
          Y / Real.log Y ^ m := by
  filter_upwards [small_factor_error_le_log_pow k a m hδ, Filter.eventually_ge_atTop (1 : ℝ)]
    with Y h hY W z R J C hW hz hR hJ hC hc
  obtain ⟨hN, hN', hsize, hJN⟩ := dyadic_factor_modulus_budget hY hW hz hR hJ hbudget
  have hNY := hN'.trans (Real.rpow_le_self_of_one_le hY (by norm_num only))
  exact ⟨hsize, h J _ hN hNY hJN hC hc⟩

/-- At a specified root, the linear factors over all represented roots
cancel the term with the prime omitted. This is the local cancellation
in the small-factor main term before moving the profile sample. -/
public theorem maynard_factor_root_cancel {ι : Type*} [DecidableEq ι]
    (U : Finset ι) {i : ι} (hi : i ∈ U) {p : ℝ} (hp : (U.card : ℝ) < p) :
    1 + (∑ j ∈ U, (if j = i then 1 - p else 1) / (p - U.card)) = 0 := by
  have h : (∑ j ∈ U, (if j = i then 1 - p else 1 : ℝ)) = U.card - p := by
    have he (j : ι) : (if j = i then 1 - p else 1 : ℝ) = 1 - (if j = i then p else 0) := by
      by_cases h : j = i <;> simp only [h, ite_true, ite_false, sub_zero]
    simp only [he, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
      Finset.sum_ite_eq', hi, ite_true]
  rw [← Finset.sum_div, h, ← neg_sub, neg_div, div_self (sub_pos.mpr hp).ne', add_neg_cancel]

/-- After cancelling the frozen sample, the contribution at a marked
root is at most three times the maximum movement of the profile
when the marked prime exceeds twice the number of represented roots. -/
public theorem maynard_factor_root_error {ι : Type*} [DecidableEq ι]
    (U : Finset ι) {i : ι} (hi : i ∈ U) {p D : ℝ} (hp : 2 * (U.card : ℝ) < p)
    (f₀ : ℝ) (f : ι → ℝ) (hD : 0 ≤ D) (hf : ∀ j ∈ U, |f j - f₀| ≤ D) :
    |f₀ + ∑ j ∈ U, ((if j = i then 1 - p else 1) / (p - U.card)) * f j| ≤ 3 * D := by
  let c (j : ι) := (if j = i then 1 - p else 1) / (p - (U.card : ℝ))
  let k : ℝ := U.card
  have hk₀ : 0 ≤ k := Nat.cast_nonneg _
  have hk : 1 ≤ k := Nat.one_le_cast.mpr (Finset.card_pos.mpr ⟨i, hi⟩)
  have hd : 0 < p - k := by linarith only [hp, hk₀]
  have hc : 1 + ∑ j ∈ U, c j = 0 :=
    maynard_factor_root_cancel U hi (sub_pos.mp hd)
  have he : f₀ + ∑ j ∈ U, c j * f j = ∑ j ∈ U, c j * (f j - f₀) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    have h := congrArg (· * f₀) hc
    rw [add_mul, one_mul, zero_mul] at h
    linarith only [h]
  have hC : (∑ j ∈ U, |c j|) ≤ 3 := by
    have h₁ : 0 ≤ p - 1 := by linarith only [hp, hk]
    have he' (j : ι) : |c j| = (if j = i then p - 1 else 1) / (p - k) := by
      dsimp only [c]
      rw [abs_div, abs_of_pos hd]
      by_cases h : j = i
      · rw [ite_eq_left h, ite_eq_left h, ← neg_sub p, abs_neg, abs_of_nonneg h₁]
      · rw [ite_eq_right h, ite_eq_right h, abs_one]
    have hsum : (∑ j ∈ U, (if j = i then p - 1 else 1 : ℝ)) = k + (p - 2) := by
      simp only [show ∀ j : ι, (if j = i then p - 1 else 1 : ℝ) =
        1 + (if j = i then p - 2 else 0) by
          intro j
          by_cases h : j = i
          · rw [ite_eq_left h, ite_eq_left h]; ring
          · rw [ite_eq_right h, ite_eq_right h, add_zero],
        Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
        Finset.sum_ite_eq', hi, ite_true, k]
    simp only [he', ← Finset.sum_div, hsum]
    apply (div_le_iff₀ hd).mpr
    linarith only [hp]
  change |f₀ + ∑ j ∈ U, c j * f j| ≤ _
  rw [he]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ j ∈ U, |c j| * D := Finset.sum_le_sum fun j hj ↦ by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hf j hj) (abs_nonneg _)
    _ ≤ _ := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right hC hD

end PseudoPrime.AnalyticNumberTheory.AGP
