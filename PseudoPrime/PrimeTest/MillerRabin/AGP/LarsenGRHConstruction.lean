/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTest.MillerRabin.AGP.LarsenSubsetProduct
public import PseudoPrime.AnalyticNumberTheory.GRH.Definition
public import PseudoPrime.AnalyticNumberTheory.AGP.TupleSieveEulerBounds
public import PseudoPrime.AnalyticNumberTheory.AGP.TupleSieveProfileMass
public import PseudoPrime.AnalyticNumberTheory.AGP.TupleSieveHitLimit
import PseudoPrime.AnalyticNumberTheory.AGP.LarsenSmoothPrimes
import PseudoPrime.AnalyticNumberTheory.AGP.LarsenProgressions
import PseudoPrime.PrimeTest.MillerRabin.AGP.LarsenLogSpacing
import PseudoPrime.PrimeTest.MillerRabin.AGP.LarsenSieveForm

/-! # The Larsen short-interval construction from a uniform five-prime sieve -/

namespace PseudoPrime.PrimeTest.MillerRabin.AGP

/-- The positive-power divisor scale tends to infinity with the rounded
Larsen sieve length. -/
private theorem larsen_divisor_floor_tendsto {s ρ : ℝ} (hs : 2 ≤ s) (hρ : 0 < ρ) :
    Filter.Tendsto (fun y : ℝ ↦ ⌊(larsenSieveLength s y : ℝ) ^ ρ⌋₊) Filter.atTop Filter.atTop := by
  have hY : Filter.Tendsto (fun y ↦ (larsenSieveLength s y : ℝ)) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun _ ↦ Nat.le_ceil _)
      (Real.tendsto_exp_atTop.comp (tendsto_rpow_atTop (zero_lt_two.trans_le hs)))
  exact tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop hρ).comp hY)

/-- The affine forms in a Larsen block are primitive and independent.
Their size at the chosen cutoff bounds the logarithm of the exceptional
product for both the diagonal and prime-hit main term estimates. -/
private theorem larsen_sieve_affine_data {ι : Type*} [Fintype ι] [DecidableEq ι] {s ρ : ℝ}
    (hs : 2 ≤ s) (hρ : 0 < ρ) :
    ∀ᶠ y : ℝ in Filter.atTop,
      ∀ (P S : Finset ℕ),
        (∀ p ∈ P, p.Prime ∧ (p : ℝ) ≤ y) →
          (∀ p ∈ S, p.Prime ∧ (p : ℝ) ≤ y) →
            let D := ∏ p ∈ P, p
            let R := ∏ p ∈ S, p
            let Z := ⌊(larsenSieveLength s y : ℝ) ^ ρ⌋₊ + 1
            ∀ (d : ι ↪ ℕ) {c W : ℕ},
              c < 2 * D →
                (∀ i, d i ∣ D) →
                  (∀ i, (2 * R * d i * c + 1).Coprime D) →
                    0 < W →
                      W ≤ Z →
                        let A (i : ι) := 4 * R * D * d i
                        let B (i : ι) := 2 * R * d i * c + 1
                        (∀ i, (A i).Coprime (B i)) ∧
                          0 < AnalyticNumberTheory.AGP.affineRootBadProduct Finset.univ A B ∧
                          Real.log
                              (W * AnalyticNumberTheory.AGP.affineRootBadProduct Finset.univ A B :
                                ℕ) ≤
                            ((1 + Fintype.card ι + 2 * Fintype.card ι ^ 2 : ℕ) : ℝ) * Real.log Z ∧
                          ∀ i, A i ≤ Z := by
  filter_upwards [larsen_max_slope_subpower hs hρ] with y hsize
  intro P S hP hS D R Z d c W hc hd hcop hW hWZ A B
  have hD : 0 < D := Finset.prod_pos fun p hp ↦ (hP p hp).1.pos
  have hR : 0 < R := Finset.prod_pos fun p hp ↦ (hS p hp).1.pos
  have hd0 (i : ι) : 0 < d i := Nat.pos_of_dvd_of_pos (hd i) hD
  have hDsize : 4 * R * D ^ 2 ≤ Z := by
    have h := hsize P S hP hS
    rw [← Nat.cast_prod, ← Nat.cast_prod] at h
    have hz : (larsenSieveLength s y : ℝ) ^ ρ ≤ (Z : ℝ) := by
      rw [Nat.cast_add, Nat.cast_one]
      exact (Nat.lt_floor_add_one _).le
    have hh : ((4 * R * D ^ 2 : ℕ) : ℝ) ≤ (Z : ℝ) := by
      simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow] using h.trans hz
    exact Nat.cast_le.mp hh
  have hcoeff (i : ι) : A i ≤ Z ∧ B i ≤ Z := by
    obtain ⟨hA, hB⟩ :=
      AnalyticNumberTheory.AGP.larsen_form_coeff_le hR (hd0 i) (Nat.le_of_dvd hD (hd i)) hc
    exact ⟨hA.trans hDsize, hB.trans hDsize⟩
  have hbad : 0 < AnalyticNumberTheory.AGP.affineRootBadProduct Finset.univ A B :=
    AnalyticNumberTheory.AGP.affine_root_bad_product_pos Finset.univ A B
      (fun i _ ↦ Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hR) hD) (hd0 i))
      (fun i _ j _ hij ↦
        AnalyticNumberTheory.AGP.larsen_form_determinant_ne hD hR (fun h ↦ hij (d.injective h)))
  have hz : 0 < Z := Nat.succ_pos _
  have hlog :=
    AnalyticNumberTheory.AGP.affine_exception_log_le A B hz hWZ (fun i ↦ (hcoeff i).1)
      (fun i ↦ (hcoeff i).2) (Nat.mul_pos hW hbad).ne' hz
      (show (Z : ℝ) ≤ (Z : ℝ) ^ (1 : ℝ) by rw [Real.rpow_one])
  simp only [mul_one] at hlog
  exact
    ⟨fun i ↦ AnalyticNumberTheory.AGP.larsen_form_coprime (hcop i), hbad, hlog, fun i ↦
      (hcoeff i).1⟩

/-- On a block of distinct Larsen forms, use a fixed positive power of
the rounded sieve length as the divisor cutoff. The diagonal divided
by its finite Euler factor is eventually within any prescribed error
of the profile integral, uniformly over the auxiliary prime products,
the residue, and the positive initial modulus up to the cutoff. -/
public theorem larsen_diagonal_integral_eventually {ι : Type*} [Fintype ι] {s ρ ε : ℝ} (hs : 2 ≤ s)
    (hρ : 0 < ρ) (hε : 0 < ε) :
    ∀ᶠ y : ℝ in Filter.atTop,
      ∀ (P S : Finset ℕ),
        (∀ p ∈ P, p.Prime ∧ (p : ℝ) ≤ y) →
          (∀ p ∈ S, p.Prime ∧ (p : ℝ) ≤ y) →
            let D := ∏ p ∈ P, p
            let R := ∏ p ∈ S, p
            let Z := ⌊(larsenSieveLength s y : ℝ) ^ ρ⌋₊ + 1
            ∀ (d : ι ↪ ℕ) {c W : ℕ},
              c < 2 * D →
                (∀ i, d i ∣ D) →
                  (∀ i, (2 * R * d i * c + 1).Coprime D) →
                    0 < W →
                      W ≤ Z →
                        let A (i : ι) := 4 * R * D * d i
                        let B (i : ι) := 2 * R * d i * c + 1
                        let k := Fintype.card ι
                        let J :=
                          ∏ p ∈ (Finset.range (Z + 1)).filter Nat.Prime,
                            (1 + ∑ i, AnalyticNumberTheory.AGP.maynardEulerAlpha A B W p i) *
                              (1 - (1 : ℝ) / p) ^ k
                        |(∑ r ∈ AnalyticNumberTheory.AGP.maynardAffineInput A B W Z,
                                  AnalyticNumberTheory.AGP.maynardLogSample Z r ^ 2 /
                                    (AnalyticNumberTheory.AGP.sieveLocalDenom
                                        (AnalyticNumberTheory.AGP.affineSieveRootCount Finset.univ A
                                          B)
                                        (∏ i, r i) :
                                      ℝ)) /
                                (Real.log Z) ^ k /
                                J -
                              AnalyticNumberTheory.AGP.maynardProfileIntegral ι| ≤
                          ε := by
  classical
  let k := Fintype.card ι
  let a : ℝ := (1 + k + 2 * k ^ 2 : ℕ)
  have huni :=
    AnalyticNumberTheory.AGP.maynard_diagonal_tendsto_uniform (ι := ι) (a := a) (Nat.cast_nonneg _)
      hε
  filter_upwards [(larsen_divisor_floor_tendsto hs hρ).eventually huni,
    larsen_sieve_affine_data (ι := ι) hs hρ] with y hdiag hdata
  intro P S hP hS D R Z d c W hc hd hcop hW hWZ A B k' J
  obtain ⟨hAB, hbad, hlog, _⟩ := hdata P S hP hS d hc hd hcop hW hWZ
  exact hdiag A B hAB hW.ne' hbad.ne' hlog

/-- On a block of distinct Larsen forms, the prime-hit integral
replacement has arbitrarily small error relative to the prime-count
prefactor times the sieve logarithm to the power `k+1`. The cutoff is
a fixed positive power of the rounded sieve length. -/
public theorem larsen_hit_integral_eventually {ι : Type*} [Fintype ι] [DecidableEq ι] {s ρ ε : ℝ}
    (hs : 2 ≤ s) (hρ : 0 < ρ) (hε : 0 < ε) :
    ∀ᶠ y : ℝ in Filter.atTop,
      ∀ (P S : Finset ℕ),
        (∀ p ∈ P, p.Prime ∧ (p : ℝ) ≤ y) →
          (∀ p ∈ S, p.Prime ∧ (p : ℝ) ≤ y) →
            let D := ∏ p ∈ P, p
            let R := ∏ p ∈ S, p
            let Z := ⌊(larsenSieveLength s y : ℝ) ^ ρ⌋₊ + 1
            ∀ (d : ι ↪ ℕ) {c W : ℕ},
              c < 2 * D →
                (∀ i, d i ∣ D) →
                  (∀ i, (2 * R * d i * c + 1).Coprime D) →
                    0 < W →
                      W ≤ Z →
                        let A (i : ι) := 4 * R * D * d i
                        let B (i : ι) := 2 * R * d i * c + 1
                        ∀ (m : ι) (v : ℕ) (T : Finset ℕ),
                          (A m * v + B m).Coprime W →
                            let N := ((A m).totient : ℝ) / (((A m) * W).totient : ℝ) * T.card
                            |AnalyticNumberTheory.AGP.maynardHitPrimeMain A B W v Z m T -
                                  N * AnalyticNumberTheory.AGP.maynardHitIntegralMain A B W Z m| ≤
                              N * (ε * Real.log Z ^ (Fintype.card ι + 1)) := by
  let a : ℝ := (1 + Fintype.card ι + 2 * Fintype.card ι ^ 2 : ℕ)
  have huni :=
    AnalyticNumberTheory.AGP.maynard_hit_integral_eventually (ι := ι) (a := a) (Nat.cast_nonneg _)
      hε
  have hZ := (Filter.tendsto_add_atTop_nat 1).comp (larsen_divisor_floor_tendsto hs hρ)
  filter_upwards [hZ.eventually huni, larsen_sieve_affine_data (ι := ι) hs hρ] with y hhit hdata
  intro P S hP hS D R Z d c W hc hd hcop hW hWZ A B m v T hv N
  obtain ⟨hAB, hbad, hlog, _⟩ := hdata P S hP hS d hc hd hcop hW hWZ
  exact hhit A B W v m T hAB hv hW.ne' hbad.ne' hlog

/-- For distinct Larsen forms the normalized prime-hit integral
approaches the integral of the squared slice at the Larsen divisor scale,
uniformly over auxiliary prime products, residues, and moduli. -/
public theorem larsen_hit_slice_integral_eventually {ι : Type*} [Fintype ι] [DecidableEq ι]
    {s ρ ε : ℝ} (hs : 2 ≤ s) (hρ : 0 < ρ) (hε : 0 < ε) :
    ∀ᶠ y : ℝ in Filter.atTop,
      ∀ (P S : Finset ℕ),
        (∀ p ∈ P, p.Prime ∧ (p : ℝ) ≤ y) →
          (∀ p ∈ S, p.Prime ∧ (p : ℝ) ≤ y) →
            let D := ∏ p ∈ P, p
            let R := ∏ p ∈ S, p
            let Z := ⌊(larsenSieveLength s y : ℝ) ^ ρ⌋₊ + 1
            ∀ (d : ι ↪ ℕ) {c W : ℕ},
              c < 2 * D →
                (∀ i, d i ∣ D) →
                  (∀ i, (2 * R * d i * c + 1).Coprime D) →
                    0 < W →
                      W ≤ Z →
                        let A (i : ι) := 4 * R * D * d i
                        let B (i : ι) := 2 * R * d i * c + 1
                        let k := Fintype.card ι
                        let Q := (Finset.range (Z + 1)).filter Nat.Prime
                        let J :=
                          ∏ p ∈ Q,
                            (1 + ∑ i, AnalyticNumberTheory.AGP.maynardEulerAlpha A B W p i) *
                              (1 - 1 / (p : ℝ)) ^ k
                        ∀ m : ι,
                          let H :=
                            AnalyticNumberTheory.AGP.maynardHitEulerFactor Q
                              (AnalyticNumberTheory.AGP.maynardHitPrimeSupport k W Z) (A m)
                          |AnalyticNumberTheory.AGP.maynardHitIntegralMain A B W Z m /
                                  (Real.log Z) ^ (k - 1 + 2) /
                                  (H * J) -
                                AnalyticNumberTheory.AGP.maynardHitOtherIntegral m| ≤
                            ε := by
  let a : ℝ := (1 + Fintype.card ι + 2 * Fintype.card ι ^ 2 : ℕ)
  have huni :=
    AnalyticNumberTheory.AGP.maynard_hit_integral_tendsto_uniform (ι := ι) (a := a)
      (Nat.cast_nonneg _) hε
  filter_upwards [(larsen_divisor_floor_tendsto hs hρ).eventually huni,
    larsen_sieve_affine_data (ι := ι) hs hρ] with y hhit hdata
  intro P S hP hS D R Z d c W hc hd hcop hW hWZ A B k Q J m H
  obtain ⟨hAB, hbad, hlog, _⟩ := hdata P S hP hS d hc hd hcop hW hWZ
  exact hhit A B m hAB hW.ne' hbad.ne' hlog

/-- At the Larsen divisor scale the prime-count main term for each
form is uniformly approximated by its slice integral with the full
prime-count, progression and Euler normalization. -/
public theorem larsen_hit_prime_main_eventually {ι : Type*} [Fintype ι] [DecidableEq ι] {s ρ ε : ℝ}
    (hs : 2 ≤ s) (hρ : 0 < ρ) (hε : 0 < ε) :
    ∀ᶠ y : ℝ in Filter.atTop,
      ∀ (P S : Finset ℕ),
        (∀ p ∈ P, p.Prime ∧ (p : ℝ) ≤ y) →
          (∀ p ∈ S, p.Prime ∧ (p : ℝ) ≤ y) →
            let D := ∏ p ∈ P, p
            let R := ∏ p ∈ S, p
            let Z := ⌊(larsenSieveLength s y : ℝ) ^ ρ⌋₊ + 1
            ∀ (d : ι ↪ ℕ) {c W : ℕ},
              c < 2 * D →
                (∀ i, d i ∣ D) →
                  (∀ i, (2 * R * d i * c + 1).Coprime D) →
                    0 < W →
                      W ≤ Z →
                        let A (i : ι) := 4 * R * D * d i
                        let B (i : ι) := 2 * R * d i * c + 1
                        let k := Fintype.card ι
                        let Q := (Finset.range (Z + 1)).filter Nat.Prime
                        let J :=
                          ∏ p ∈ Q,
                            (1 + ∑ i, AnalyticNumberTheory.AGP.maynardEulerAlpha A B W p i) *
                              (1 - 1 / (p : ℝ)) ^ k
                        ∀ (m : ι) (v : ℕ) (T : Finset ℕ),
                          (A m * v + B m).Coprime W →
                            let H :=
                              AnalyticNumberTheory.AGP.maynardHitEulerFactor Q
                                (AnalyticNumberTheory.AGP.maynardHitPrimeSupport k W Z) (A m)
                            let N := ((A m).totient : ℝ) / (((A m) * W).totient : ℝ) * T.card
                            let U := N * (Real.log Z ^ (k + 1) * (H * J))
                            |AnalyticNumberTheory.AGP.maynardHitPrimeMain A B W v Z m T -
                                  U * AnalyticNumberTheory.AGP.maynardHitOtherIntegral m| ≤
                              ε * U := by
  let a : ℝ := (1 + Fintype.card ι + 2 * Fintype.card ι ^ 2 : ℕ)
  have huni :=
    AnalyticNumberTheory.AGP.maynard_hit_prime_main_eventually (ι := ι) (a := a) (Nat.cast_nonneg _)
      hε
  filter_upwards [(larsen_divisor_floor_tendsto hs hρ).eventually huni,
    larsen_sieve_affine_data (ι := ι) hs hρ] with y hhit hdata
  intro P S hP hS D R Z d c W hc hd hcop hW hWZ A B k Q J m v T hv H N U
  obtain ⟨hAB, hbad, hlog, _⟩ := hdata P S hP hS d hc hd hcop hW hWZ
  exact hhit A B W v m T hAB hv hW.ne' hbad.ne' hlog

/-- With cutoff exponent below one ninth, even the product of the
initial modulus and two divisor tuple products fits the GRH range. -/
private theorem larsen_divisor_cube_eventually {s ρ : ℝ} (hs : 2 ≤ s) (hρ : 0 < ρ)
    (hρ' : ρ < 1 / 9) :
    ∀ᶠ y : ℝ in Filter.atTop,
      let Y := (larsenSieveLength s y : ℝ)
      let Z := ⌊Y ^ ρ⌋₊ + 1
      (Z : ℝ) ≤ Y ∧ (Z : ℝ) ^ 3 ≤ Y ^ (1 / 3 : ℝ) := by
  let γ : ℝ := 1 / 9 - ρ
  have hγ : 0 < γ := sub_pos.mpr hρ'
  have hY : Filter.Tendsto (fun y : ℝ ↦ (larsenSieveLength s y : ℝ)) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun _ ↦ Nat.le_ceil _)
      (Real.tendsto_exp_atTop.comp (tendsto_rpow_atTop (zero_lt_two.trans_le hs)))
  have hpow := (tendsto_rpow_atTop hγ).comp hY
  filter_upwards [hY.eventually_ge_atTop 1, hpow.eventually_ge_atTop 2] with y hy h₂
  intro Y Z
  change 2 ≤ Y ^ γ at h₂
  have hz : (Z : ℝ) ≤ Y ^ (1 / 9 : ℝ) := by
    have hρY : 1 ≤ Y ^ ρ := Real.one_le_rpow hy hρ.le
    have hcast : (Z : ℝ) ≤ Y ^ ρ + 1 := by
      dsimp only [Z]
      rw [Nat.cast_add, Nat.cast_one]
      exact add_le_add_left (Nat.floor_le (Real.rpow_nonneg (zero_le_one.trans hy) _)) _
    calc
      _ ≤ Y ^ ρ * 2 := hcast.trans (by linarith only [hρY])
      _ ≤ Y ^ ρ * Y ^ γ := mul_le_mul_of_nonneg_left h₂ (Real.rpow_nonneg (zero_le_one.trans hy) _)
      _ = _ := by
        rw [← Real.rpow_add (zero_lt_one.trans_le hy)]; congr 1; dsimp only [γ]; ring
  refine ⟨hz.trans (Real.rpow_le_self_of_one_le hy (by norm_num only)), ?_⟩
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hz 3).trans_eq ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul (zero_le_one.trans hy)]
  norm_num only
  rfl

/-- For the Maynard divisor tuples, the initial modulus and two
tuples together give a modulus at most the cube of the cutoff. -/
private theorem larsen_tuple_moduli {ι : Type*} [Fintype ι] (A B : ι → ℕ) {W Z Y : ℕ} (hW : 0 < W)
    (hWZ : W ≤ Z) (hZ : (Z : ℝ) ^ 3 ≤ (Y : ℝ) ^ (1 / 3 : ℝ)) :
    let U :=
      AnalyticNumberTheory.AGP.maynardDivisorTuples
        (AnalyticNumberTheory.AGP.maynardAffineInput A B W Z) Z
    let M :=
      (U.product U).image (fun z ↦ AnalyticNumberTheory.AGP.tuplePairModulus Finset.univ W z.1 z.2)
    (∀ q ∈ M, 0 < q ∧ (q : ℝ) ≤ (Y : ℝ) ^ (1 / 3 : ℝ)) ∧
      ∀ u ∈ U, ∀ e ∈ U, AnalyticNumberTheory.AGP.tuplePairModulus Finset.univ W u e ∈ M := by
  classical
  intro U M
  constructor
  · intro q hq
    obtain ⟨⟨u, v'⟩, huv, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨hu, hv'⟩ := Finset.mem_product.mp huv
    have hsu := AnalyticNumberTheory.AGP.maynard_affine_divisor_spec hu
    have hsv := AnalyticNumberTheory.AGP.maynard_affine_divisor_spec hv'
    obtain ⟨hp, hle⟩ :=
      AnalyticNumberTheory.AGP.tuple_pair_modulus_bounds Finset.univ W u v' hW
        (fun i _ ↦ Nat.pos_of_ne_zero (hsu.2.2 i).1.ne_zero)
        (fun i _ ↦ Nat.pos_of_ne_zero (hsv.2.2 i).1.ne_zero)
    have hle' : W * (∏ i, u i) * (∏ i, v' i) ≤ Z ^ 3 := by
      rw [pow_succ, pow_two]
      exact Nat.mul_le_mul (Nat.mul_le_mul hWZ hsu.1) hsv.1
    have hcast :
      (AnalyticNumberTheory.AGP.tuplePairModulus Finset.univ W u v' : ℝ) ≤ ((Z ^ 3 : ℕ) : ℝ) :=
      Nat.cast_le.mpr (hle.trans hle')
    rw [Nat.cast_pow] at hcast
    exact ⟨hp, hcast.trans hZ⟩
  · exact fun u hu e he ↦ Finset.mem_image.mpr ⟨(u, e), Finset.mem_product.mpr ⟨hu, he⟩, rfl⟩

/-- For an actual Larsen form, the concrete weighted prime moment is
approximated by the normalized slice integral. The additive remainder
is the GRH progression error with an arbitrary fixed log saving. -/
public theorem larsen_weighted_prime_hit_eventually {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hG : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (b : ℕ) {s ρ ε : ℝ} (hs : 2 ≤ s)
    (hρ : 0 < ρ) (hρ' : ρ < 1 / 9) (hε : 0 < ε) :
    ∀ᶠ y : ℝ in Filter.atTop,
      ∀ (P S : Finset ℕ),
        (∀ p ∈ P, p.Prime ∧ (p : ℝ) ≤ y) →
          (∀ p ∈ S, p.Prime ∧ (p : ℝ) ≤ y) →
            let Y := larsenSieveLength s y
            let D := ∏ p ∈ P, p
            let R := ∏ p ∈ S, p
            let Z := ⌊(Y : ℝ) ^ ρ⌋₊ + 1
            ∀ (d : ι ↪ ℕ) {c W : ℕ},
              c < 2 * D →
                (∀ i, d i ∣ D) →
                  (∀ i, (2 * R * d i * c + 1).Coprime D) →
                    0 < W →
                      W ≤ Z →
                        let A (i : ι) := 4 * R * D * d i
                        let B (i : ι) := 2 * R * d i * c + 1
                        let k := Fintype.card ι
                        let Q := (Finset.range (Z + 1)).filter Nat.Prime
                        let J :=
                          ∏ p ∈ Q,
                            (1 + ∑ i, AnalyticNumberTheory.AGP.maynardEulerAlpha A B W p i) *
                              (1 - 1 / (p : ℝ)) ^ k
                        let U :=
                          AnalyticNumberTheory.AGP.maynardDivisorTuples
                            (AnalyticNumberTheory.AGP.maynardAffineInput A B W Z) Z
                        let w :=
                          AnalyticNumberTheory.AGP.tupleSieveWeight Finset.univ U
                            (fun i t ↦ A i * t + B i)
                            (AnalyticNumberTheory.AGP.maynardAffineCoeff A B W Z)
                        ∀ (m : ι) (v : ℕ),
                          (A m * v + B m).Coprime W →
                            let T :=
                              (Finset.Ico Y (2 * Y)).filter
                                (fun t ↦ (AnalyticNumberTheory.AGP.larsenForm D R c (d m) t).Prime)
                            let H :=
                              AnalyticNumberTheory.AGP.maynardHitEulerFactor Q
                                (AnalyticNumberTheory.AGP.maynardHitPrimeSupport k W Z) (A m)
                            let N := ((A m).totient : ℝ) / (((A m) * W).totient : ℝ) * T.card
                            let V := N * (Real.log Z ^ (k + 1) * (H * J))
                            |(∑ t ∈ T with t ≡ v [MOD W], w t) -
                                  V * AnalyticNumberTheory.AGP.maynardHitOtherIntegral m| ≤
                              (Y : ℝ) / Real.log Y ^ b + ε * V := by
  let k := Fintype.card ι
  let a := 2 * k + k + 1
  have hlog :=
    (tendsto_rpow_atTop (zero_lt_two.trans_le hs)).eventually_ge_atTop
      (max 1 ((2 : ℝ) ^ (2 * k + k)))
  filter_upwards [larsen_hit_prime_main_eventually (ι := ι) hs hρ hε,
    larsen_maynard_prime_moment (ι := ι) hG a b (one_lt_two.trans_le hs),
    larsen_divisor_cube_eventually hs hρ hρ', hlog, Filter.eventually_ge_atTop (0 : ℝ)] with y hmain
    hmoment hcube hlog hy
  intro P S hP hS Y D R Z d c W hc hd hcop hW hWZ A B k' Q J U w m v hv T H N V
  have hY : max 1 ((2 : ℝ) ^ (2 * k + k)) ≤ Real.log (Y : ℝ) :=
    hlog.trans (larsen_sieve_log_bounds hy).1
  have hZ : (Z : ℝ) ^ 3 ≤ (Y : ℝ) ^ (1 / 3 : ℝ) := hcube.2
  have hAB (i : ι) : (A i).Coprime (B i) := AnalyticNumberTheory.AGP.larsen_form_coprime (hcop i)
  let M :=
    (U.product U).image (fun z ↦ AnalyticNumberTheory.AGP.tuplePairModulus Finset.univ W z.1 z.2)
  obtain ⟨hM, hpair⟩ := larsen_tuple_moduli A B hW hWZ hZ
  have hdist :=
    hmoment P S hP hS hc (hd m) (hcop m) U A B (AnalyticNumberTheory.AGP.maynardAffineCoeff A B W Z)
      W v M (pow_nonneg ((le_max_left _ _).trans hY |>.trans' zero_le_one) _) le_rfl
      (fun z _ ↦
        AnalyticNumberTheory.AGP.maynard_affine_coeff_le A B W Z z hAB (Nat.succ_pos _) hcube.1
          ((le_max_left _ _).trans hY) ((le_max_right _ _).trans hY))
      (fun u hu i ↦ (AnalyticNumberTheory.AGP.maynard_affine_divisor_spec hu).2.2 i |>.1)
      (fun u hu i ↦ (AnalyticNumberTheory.AGP.maynard_affine_divisor_spec hu).2.2 i |>.2.2) hM hpair
  have happrox := hmain P S hP hS d hc hd hcop hW hWZ m v T hv
  exact
    (abs_sub_le _ (AnalyticNumberTheory.AGP.maynardHitPrimeMain A B W v Z m T) _).trans
      (add_le_add hdist happrox)

/-- At the Larsen cutoff the sum of all the concrete weights on one
initial progression has the diagonal profile integral as its main term.
The integer progression count contributes an arbitrary log saving. -/
public theorem larsen_total_weight_eventually {ι : Type*} [Fintype ι] (b : ℕ) {s ρ ε : ℝ}
    (hs : 2 ≤ s) (hρ : 0 < ρ) (hρ' : ρ < 1 / 9) (hε : 0 < ε) :
    ∀ᶠ y : ℝ in Filter.atTop,
      ∀ (P S : Finset ℕ),
        (∀ p ∈ P, p.Prime ∧ (p : ℝ) ≤ y) →
          (∀ p ∈ S, p.Prime ∧ (p : ℝ) ≤ y) →
            let Y := larsenSieveLength s y
            let D := ∏ p ∈ P, p
            let R := ∏ p ∈ S, p
            let Z := ⌊(Y : ℝ) ^ ρ⌋₊ + 1
            ∀ (d : ι ↪ ℕ) {c W : ℕ},
              c < 2 * D →
                (∀ i, d i ∣ D) →
                  (∀ i, (2 * R * d i * c + 1).Coprime D) →
                    0 < W →
                      W ≤ Z →
                        let A (i : ι) := 4 * R * D * d i
                        let B (i : ι) := 2 * R * d i * c + 1
                        let k := Fintype.card ι
                        let Q := (Finset.range (Z + 1)).filter Nat.Prime
                        let J :=
                          ∏ p ∈ Q,
                            (1 + ∑ i, AnalyticNumberTheory.AGP.maynardEulerAlpha A B W p i) *
                              (1 - 1 / (p : ℝ)) ^ k
                        let U :=
                          AnalyticNumberTheory.AGP.maynardDivisorTuples
                            (AnalyticNumberTheory.AGP.maynardAffineInput A B W Z) Z
                        let w :=
                          AnalyticNumberTheory.AGP.tupleSieveWeight Finset.univ U
                            (fun i t ↦ A i * t + B i)
                            (AnalyticNumberTheory.AGP.maynardAffineCoeff A B W Z)
                        ∀ v : ℕ,
                          let V := ((Y : ℝ) / W) * (Real.log Z ^ k * J)
                          |(∑ t ∈ Finset.Ico Y (2 * Y) with t ≡ v [MOD W], w t) -
                                V * AnalyticNumberTheory.AGP.maynardProfileIntegral ι| ≤
                            (Y : ℝ) / Real.log Y ^ b + ε * V := by
  classical
  let k := Fintype.card ι
  let a := 2 * k + k + 1
  let a₀ : ℝ := (1 + k + 2 * k ^ 2 : ℕ)
  have hmain :=
    AnalyticNumberTheory.AGP.maynard_param_main_eventually (ι := ι) (a := a₀) (Nat.cast_nonneg _) hε
  have hlog :=
    (tendsto_rpow_atTop (zero_lt_two.trans_le hs)).eventually_ge_atTop
      (max 1 ((2 : ℝ) ^ (2 * k + k)))
  have hY' : Filter.Tendsto (fun y : ℝ ↦ (larsenSieveLength s y : ℝ)) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun _ ↦ Nat.le_ceil _)
      (Real.tendsto_exp_atTop.comp (tendsto_rpow_atTop (zero_lt_two.trans_le hs)))
  have hY₀ : Filter.Tendsto (larsenSieveLength s) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop.2 fun n ↦
      (hY'.eventually_ge_atTop (n : ℝ)).mono fun _ hn ↦ Nat.cast_le.mp hn
  filter_upwards [(larsen_divisor_floor_tendsto hs hρ).eventually hmain,
    hY₀.eventually (AnalyticNumberTheory.AGP.dyadic_tuple_parameter_moment (ι := ι) a b),
    larsen_sieve_affine_data (ι := ι) hs hρ, larsen_divisor_cube_eventually hs hρ hρ', hlog,
    Filter.eventually_ge_atTop (0 : ℝ)] with y hmain hmoment hdata hcube hlog hy
  intro P S hP hS Y D R Z d c W hc hd hcop hW hWZ A B k' Q J U w v V
  have hY : max 1 ((2 : ℝ) ^ (2 * k + k)) ≤ Real.log (Y : ℝ) :=
    hlog.trans (larsen_sieve_log_bounds hy).1
  have hZ : (Z : ℝ) ^ 3 ≤ (Y : ℝ) ^ (1 / 3 : ℝ) := hcube.2
  obtain ⟨hAB, hbad, hq, _⟩ := hdata P S hP hS d hc hd hcop hW hWZ
  let M :=
    (U.product U).image (fun z ↦ AnalyticNumberTheory.AGP.tuplePairModulus Finset.univ W z.1 z.2)
  obtain ⟨hM, hpair⟩ := larsen_tuple_moduli A B hW hWZ hZ
  have hdist :=
    hmoment U A B (AnalyticNumberTheory.AGP.maynardAffineCoeff A B W Z) W v M
      (pow_nonneg ((le_max_left _ _).trans hY |>.trans' zero_le_one) _) le_rfl
      (fun z _ ↦
        AnalyticNumberTheory.AGP.maynard_affine_coeff_le A B W Z z hAB (Nat.succ_pos _) hcube.1
          ((le_max_left _ _).trans hY) ((le_max_right _ _).trans hY))
      (fun u hu i ↦ (AnalyticNumberTheory.AGP.maynard_affine_divisor_spec hu).2.2 i |>.1)
      (fun u hu i ↦ (AnalyticNumberTheory.AGP.maynard_affine_divisor_spec hu).2.2 i |>.2.2) hM hpair
  have happrox := hmain A B W v Y hAB hW.ne' hbad.ne' hq
  exact
    (abs_sub_le _ (AnalyticNumberTheory.AGP.maynardParamMain A B W v Z Y) _).trans
      (add_le_add hdist happrox)

/-- Nonnegativity of the finite diagonal factor follows from the local
coefficient bounds and the fact that all factors are indexed by primes. -/
private theorem larsen_euler_nonneg {ι : Type*} [Fintype ι] (A B : ι → ℕ) (W : ℕ) (P : Finset ℕ)
    (hp : ∀ p ∈ P, p.Prime) (hAB : ∀ i, (A i).Coprime (B i)) :
    0 ≤
      ∏ p ∈ P,
        (1 + ∑ i, AnalyticNumberTheory.AGP.maynardEulerAlpha A B W p i) *
          (1 - 1 / (p : ℝ)) ^ Fintype.card ι := by
  refine Finset.prod_nonneg fun p h ↦ ?_
  refine
    mul_nonneg
      (add_nonneg zero_le_one
        (Finset.sum_nonneg fun i _ ↦
          (AnalyticNumberTheory.AGP.maynard_euler_alpha_bounds A B W (hp p h) hAB i).1))
      ?_
  exact
    pow_nonneg
      (sub_nonneg.mpr (div_le_one_of_le₀ (Nat.one_le_cast.mpr (hp p h).one_le) (Nat.cast_nonneg _)))
      _

/-- On moduli containing the excluded small primes, the coefficient of
the prime-hit integral is at least the shared all-parameter scale times
the ratio of the sieve logarithm to four times the interval logarithm.
GRH supplies the slope-normalized prime count. -/
public theorem larsen_prime_hit_scale_lower {ι : Type*} [Fintype ι]
    (hG : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) {s ρ : ℝ} (hs : 2 ≤ s)
    (hρ : 0 < ρ) :
    ∀ᶠ y : ℝ in Filter.atTop,
      ∀ (P S : Finset ℕ),
        (∀ p ∈ P, p.Prime ∧ (p : ℝ) ≤ y) →
          (∀ p ∈ S, p.Prime ∧ (p : ℝ) ≤ y) →
            let Y := larsenSieveLength s y
            let D := ∏ p ∈ P, p
            let R := ∏ p ∈ S, p
            let Z := ⌊(Y : ℝ) ^ ρ⌋₊ + 1
            ∀ (d : ι ↪ ℕ) {c W : ℕ},
              c < 2 * D →
                (∀ i, d i ∣ D) →
                  (∀ i, (2 * R * d i * c + 1).Coprime D) →
                    0 < W →
                      W ≤ Z →
                        (∀ p, p.Prime → p ≤ 2 * Fintype.card ι → p ∣ W) →
                          let A (i : ι) := 4 * R * D * d i
                          let B (i : ι) := 2 * R * d i * c + 1
                          let k := Fintype.card ι
                          let Q := (Finset.range (Z + 1)).filter Nat.Prime
                          let J :=
                            ∏ p ∈ Q,
                              (1 + ∑ i, AnalyticNumberTheory.AGP.maynardEulerAlpha A B W p i) *
                                (1 - 1 / (p : ℝ)) ^ k
                          let V := ((Y : ℝ) / W) * (Real.log Z ^ k * J)
                          ∀ m : ι,
                            let T :=
                              (Finset.Ico Y (2 * Y)).filter
                                (fun t ↦ (AnalyticNumberTheory.AGP.larsenForm D R c (d m) t).Prime)
                            let H :=
                              AnalyticNumberTheory.AGP.maynardHitEulerFactor Q
                                (AnalyticNumberTheory.AGP.maynardHitPrimeSupport k W Z) (A m)
                            let N := ((A m).totient : ℝ) / (((A m) * W).totient : ℝ) * T.card
                            V * (Real.log Z / (4 * Real.log Y)) ≤
                              N * (Real.log Z ^ (k + 1) * (H * J)) := by
  classical
  filter_upwards [larsen_form_density_of_GRH hG 0 (one_lt_two.trans_le hs),
    larsen_sieve_affine_data (ι := ι) hs hρ] with y hcount hdata
  intro P S hP hS Y D R Z d c W hc hd hcop hW hWZ hsmall A B k Q J V m T H N
  obtain ⟨hAB, _, _, hAZ⟩ := hdata P S hP hS d hc hd hcop hW hWZ
  have hD : 0 < D := Finset.prod_pos fun p hp ↦ (hP p hp).1.pos
  have hR : 0 < R := Finset.prod_pos fun p hp ↦ (hS p hp).1.pos
  have hA : 0 < A m :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hR) hD) (Nat.pos_of_dvd_of_pos (hd m) hD)
  have hpref : N * H = (((A m).totient : ℝ) / (A m) * T.card) / W :=
    AnalyticNumberTheory.AGP.maynard_hit_prefactor_eq hA hW (hAZ m) hWZ hsmall _
  have hN : (Y : ℝ) / (4 * Real.log Y) ≤ ((A m).totient : ℝ) / (A m) * T.card :=
    (hcount P S hP hS hc (hd m) (hcop m) ∅ (fun _ h ↦ (Finset.notMem_empty _ h).elim) (fun _ ↦ 0)
        (fun _ h ↦ (Finset.notMem_empty _ h).elim)).1
  have hJ : 0 ≤ J := larsen_euler_nonneg A B W Q (fun _ h ↦ (Finset.mem_filter.mp h).2) hAB
  calc
    _ = ((Y : ℝ) / (4 * Real.log Y) / W) * (Real.log Z ^ (k + 1) * J) := by
      dsimp only [V]
      rw [pow_succ]
      ring
    _ ≤ (N * H) * (Real.log Z ^ (k + 1) * J) := by
      rw [hpref]
      exact
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hN (Nat.cast_nonneg _))
          (mul_nonneg (pow_nonneg (Real.log_natCast_nonneg _) _) hJ)
    _ = _ := by ring

/-- Subtract four times the total weight from the sum of the single
prime-hit moments. The common scale compares each lower hit bound with
the upper bound on all the weight. -/
private theorem hit_margin_of_moments {ι : Type*} [Fintype ι] (v r err ε I total : ℝ)
    (J M N : ι → ℝ) (hJ : ∀ i, ε ≤ J i) (hN : ∀ i, v * r ≤ N i)
    (hM : ∀ i, |M i - N i * J i| ≤ err + ε * N i) (hT : |total - v * I| ≤ err + ε * v) :
    v * (r * (∑ i, (J i - ε)) - 4 * (I + ε)) - (Fintype.card ι + 4) * err ≤
      (∑ i, M i) - 4 * total := by
  have ht : total ≤ v * (I + ε) + err := by
    have h := (le_abs_self _).trans hT
    linarith only [h, mul_add v I ε]
  have hm (i : ι) : (v * r) * (J i - ε) - err ≤ M i := by
    have h' := (neg_le_neg (hM i)).trans (neg_abs_le _)
    have hs := mul_le_mul_of_nonneg_right (hN i) (sub_nonneg.mpr (hJ i))
    rw [mul_sub] at hs
    linarith only [h', hs]
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) ↦ hm i)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at hsum
  calc
    _ = (v * r * ∑ i, (J i - ε)) - Fintype.card ι * err - 4 * (v * (I + ε) + err) := by ring
    _ ≤ _ := sub_le_sub hsum (mul_le_mul_of_nonneg_left ht (by norm_num only))

/-- The weighted first moment minus four times the total weight has
a common lower bound on one admissible small-prime progression.
The margin is expressed in terms of the profile integrals and the
two progression counting errors. -/
public theorem larsen_prime_hit_margin_eventually {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hG : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (b : ℕ) {s ρ ε : ℝ} (hs : 2 ≤ s)
    (hρ : 0 < ρ) (hρ' : ρ < 1 / 9) (hε : 0 < ε)
    (hI : ∀ m : ι, ε ≤ AnalyticNumberTheory.AGP.maynardHitOtherIntegral m) :
    ∀ᶠ y : ℝ in Filter.atTop,
      ∀ (P S : Finset ℕ),
        (∀ p ∈ P, p.Prime ∧ (p : ℝ) ≤ y) →
          (∀ p ∈ S, p.Prime ∧ (p : ℝ) ≤ y) →
            let Y := larsenSieveLength s y
            let D := ∏ p ∈ P, p
            let R := ∏ p ∈ S, p
            let Z := ⌊(Y : ℝ) ^ ρ⌋₊ + 1
            ∀ (d : ι ↪ ℕ) {c : ℕ},
              c < 2 * D →
                (∀ i, d i ∣ D) →
                  (∀ i, (2 * R * d i * c + 1).Coprime D) →
                    let A (i : ι) := 4 * R * D * d i
                    let B (i : ι) := 2 * R * d i * c + 1
                    let k := Fintype.card ι
                    let W := ∏ p ∈ (Finset.range (2 * k + 1)).filter Nat.Prime, p
                    let Q := (Finset.range (Z + 1)).filter Nat.Prime
                    let J :=
                      ∏ p ∈ Q,
                        (1 + ∑ i, AnalyticNumberTheory.AGP.maynardEulerAlpha A B W p i) *
                          (1 - 1 / (p : ℝ)) ^ k
                    let V := ((Y : ℝ) / W) * (Real.log Z ^ k * J)
                    let U :=
                      AnalyticNumberTheory.AGP.maynardDivisorTuples
                        (AnalyticNumberTheory.AGP.maynardAffineInput A B W Z) Z
                    let w :=
                      AnalyticNumberTheory.AGP.tupleSieveWeight Finset.univ U
                        (fun i t ↦ A i * t + B i)
                        (AnalyticNumberTheory.AGP.maynardAffineCoeff A B W Z)
                    let hits (t : ℕ) :=
                      (Finset.univ.filter fun i : ι ↦
                          (AnalyticNumberTheory.AGP.larsenForm D R c (d i) t).Prime).card
                    ∃ v < W,
                      (∀ i, (A i * v + B i).Coprime W) ∧
                        let T := (Finset.Ico Y (2 * Y)).filter (fun t ↦ t ≡ v [MOD W])
                        V *
                              (ρ / 4 *
                                  (∑ i : ι,
                                    (AnalyticNumberTheory.AGP.maynardHitOtherIntegral i - ε)) -
                                4 * (AnalyticNumberTheory.AGP.maynardProfileIntegral ι + ε)) -
                            (k + 4 : ℝ) * ((Y : ℝ) / Real.log Y ^ b) ≤
                          (∑ t ∈ T, w t * hits t) - 4 * ∑ t ∈ T, w t := by
  let k := Fintype.card ι
  let W := ∏ p ∈ (Finset.range (2 * k + 1)).filter Nat.Prime, p
  have hlog := (tendsto_rpow_atTop (zero_lt_two.trans_le hs)).eventually_ge_atTop (1 : ℝ)
  filter_upwards [larsen_total_weight_eventually (ι := ι) b hs hρ hρ' hε,
    larsen_weighted_prime_hit_eventually (ι := ι) hG b hs hρ hρ' hε,
    larsen_prime_hit_scale_lower (ι := ι) hG hs hρ,
    (larsen_divisor_floor_tendsto hs hρ).eventually_ge_atTop W, hlog,
    Filter.eventually_ge_atTop (0 : ℝ)] with y hT hM hscale hWZ hlog hy
  intro P S hP hS Y D R Z d c hc hd hcop A B k' W' Q J V U w hits
  obtain ⟨hW, hsmall, v, hv, hv'⟩ := AnalyticNumberTheory.AGP.larsen_initial_class d hcop
  have hWZ' : W' ≤ Z := hWZ.trans (Nat.le_succ _)
  refine ⟨v, hv, hv', ?_⟩
  intro T
  let Sₘ (i : ι) :=
    (Finset.Ico Y (2 * Y)).filter
      (fun t ↦ (AnalyticNumberTheory.AGP.larsenForm D R c (d i) t).Prime)
  let M (i : ι) := ∑ t ∈ Sₘ i with t ≡ v [MOD W'], w t
  let H (i : ι) :=
    AnalyticNumberTheory.AGP.maynardHitEulerFactor Q
      (AnalyticNumberTheory.AGP.maynardHitPrimeSupport k W' Z) (A i)
  let N (i : ι) := ((A i).totient : ℝ) / (((A i) * W').totient : ℝ) * (Sₘ i).card
  let Vₘ (i : ι) := N i * (Real.log Z ^ (k + 1) * (H i * J))
  let err := (Y : ℝ) / Real.log Y ^ b
  have hl : 0 < Real.log (Y : ℝ) := zero_lt_one.trans_le (hlog.trans (larsen_sieve_log_bounds hy).1)
  have hY : 0 < (Y : ℝ) := (Real.exp_pos (y ^ s)).trans_le (Nat.le_ceil _)
  have hz : (Y : ℝ) ^ ρ ≤ (Z : ℝ) := by
    change _ ≤ ((⌊(Y : ℝ) ^ ρ⌋₊ + 1 : ℕ) : ℝ)
    rw [Nat.cast_add, Nat.cast_one]
    exact (Nat.lt_floor_add_one _).le
  have hlz := Real.log_le_log (Real.rpow_pos_of_pos hY _) hz
  rw [Real.log_rpow hY] at hlz
  have hr : ρ / 4 ≤ Real.log Z / (4 * Real.log Y) := by
    apply (le_div_iff₀ (mul_pos (by norm_num only) hl)).mpr
    calc
      _ = ρ * Real.log Y := by ring
      _ ≤ _ := hlz
  have hAB (i : ι) : (A i).Coprime (B i) := AnalyticNumberTheory.AGP.larsen_form_coprime (hcop i)
  have hJ : 0 ≤ J := larsen_euler_nonneg A B W' Q (fun _ h ↦ (Finset.mem_filter.mp h).2) hAB
  have hV : 0 ≤ V :=
    mul_nonneg (div_nonneg hY.le (Nat.cast_nonneg _))
      (mul_nonneg (pow_nonneg (Real.log_natCast_nonneg _) _) hJ)
  have hs' (i : ι) : V * (ρ / 4) ≤ Vₘ i :=
    (mul_le_mul_of_nonneg_left hr hV).trans (hscale P S hP hS d hc hd hcop hW hWZ' hsmall i)
  have hm (i : ι) :
    |M i - Vₘ i * AnalyticNumberTheory.AGP.maynardHitOtherIntegral i| ≤ err + ε * Vₘ i :=
    hM P S hP hS d hc hd hcop hW hWZ' i v (hv' i)
  have ht :
    |(∑ t ∈ T, w t) - V * AnalyticNumberTheory.AGP.maynardProfileIntegral ι| ≤ err + ε * V :=
    hT P S hP hS d hc hd hcop hW hWZ' v
  have he : (∑ t ∈ T, w t * hits t) = ∑ i, M i := by
    simp only [hits, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [T, M, Sₘ]
    rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    by_cases hv : t ≡ v [MOD W'] <;>
      by_cases hp : (AnalyticNumberTheory.AGP.larsenForm D R c (d i) t).Prime <;>
      simp only [hv, hp, ite_true, ite_false, mul_one, mul_zero]
  rw [he]
  exact hit_margin_of_moments V (ρ / 4) err ε _ _ _ M Vₘ hI hs' hm ht

/-- Choose a fixed block size for which the weighted hit moment exceeds
four times the total weight by a positive multiple of the common scale,
up to the progression counting error. -/
public theorem larsen_positive_hit_margin
    (hG : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (b : ℕ) {s ρ : ℝ} (hs : 2 ≤ s)
    (hρ : 0 < ρ) (hρ' : ρ < 1 / 9) :
    ∃ n : ℕ,
      0 < n ∧
        ∃ δ : ℝ,
          0 < δ ∧
            ∀ᶠ y : ℝ in Filter.atTop,
              ∀ (P S : Finset ℕ),
                (∀ p ∈ P, p.Prime ∧ (p : ℝ) ≤ y) →
                  (∀ p ∈ S, p.Prime ∧ (p : ℝ) ≤ y) →
                    let Y := larsenSieveLength s y
                    let D := ∏ p ∈ P, p
                    let R := ∏ p ∈ S, p
                    let Z := ⌊(Y : ℝ) ^ ρ⌋₊ + 1
                    ∀ (d : Fin n ↪ ℕ) {c : ℕ},
                      c < 2 * D →
                        (∀ i, d i ∣ D) →
                          (∀ i, (2 * R * d i * c + 1).Coprime D) →
                            let A (i : Fin n) := 4 * R * D * d i
                            let B (i : Fin n) := 2 * R * d i * c + 1
                            let k := Fintype.card (Fin n)
                            let W := ∏ p ∈ (Finset.range (2 * k + 1)).filter Nat.Prime, p
                            let Q := (Finset.range (Z + 1)).filter Nat.Prime
                            let J :=
                              ∏ p ∈ Q,
                                (1 + ∑ i, AnalyticNumberTheory.AGP.maynardEulerAlpha A B W p i) *
                                  (1 - 1 / (p : ℝ)) ^ k
                            let V := ((Y : ℝ) / W) * (Real.log Z ^ k * J)
                            let U :=
                              AnalyticNumberTheory.AGP.maynardDivisorTuples
                                (AnalyticNumberTheory.AGP.maynardAffineInput A B W Z) Z
                            let w :=
                              AnalyticNumberTheory.AGP.tupleSieveWeight Finset.univ U
                                (fun i t ↦ A i * t + B i)
                                (AnalyticNumberTheory.AGP.maynardAffineCoeff A B W Z)
                            let hits (t : ℕ) :=
                              (Finset.univ.filter fun i : Fin n ↦
                                  (AnalyticNumberTheory.AGP.larsenForm D R c (d i) t).Prime).card
                            ∃ v < W,
                              (∀ i, (A i * v + B i).Coprime W) ∧
                                let T := (Finset.Ico Y (2 * Y)).filter (fun t ↦ t ≡ v [MOD W])
                                V * δ - (k + 4 : ℝ) * ((Y : ℝ) / Real.log Y ^ b) ≤
                                  (∑ t ∈ T, w t * hits t) - 4 * ∑ t ∈ T, w t := by
  obtain ⟨n₀, hn₀⟩ :=
    Filter.eventually_atTop.mp (AnalyticNumberTheory.AGP.maynard_profile_margin_eventually hρ)
  let n := n₀ + 1
  have hn : 0 < n := Nat.succ_pos _
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨ε, δ, hε, hδ, h⟩ := hn₀ n (Nat.le_succ _)
  obtain ⟨hI, hmargin⟩ := h (Fin n) (Fintype.card_fin n)
  refine ⟨n, hn, δ, hδ, ?_⟩
  filter_upwards [larsen_prime_hit_margin_eventually (ι := Fin n) hG b hs hρ hρ' hε hI] with y hy
  intro P S hP hS Y D R Z d c hc hd hcop A B k W Q J V U w hits
  obtain ⟨v, hv, hv', h⟩ := hy P S hP hS d hc hd hcop
  refine ⟨v, hv, hv', ?_⟩
  have hAB (i : Fin n) : (A i).Coprime (B i) :=
    AnalyticNumberTheory.AGP.larsen_form_coprime (hcop i)
  have hJ : 0 ≤ J := larsen_euler_nonneg A B W Q (fun _ h ↦ (Finset.mem_filter.mp h).2) hAB
  have hV : 0 ≤ V :=
    mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (mul_nonneg (pow_nonneg (Real.log_natCast_nonneg _) _) hJ)
  exact (sub_le_sub_right (mul_le_mul_of_nonneg_left hmargin hV) _).trans h

/-- The common scale is at least a fixed multiple of \(Y/(\log Y)^k\)
once the finite Euler product has its logarithmic lower bound. -/
private theorem larsen_scale_log_lower (k : ℕ) {Y W Z c J : ℝ} (hY : 0 ≤ Y) (hW : 0 ≤ W)
    (hZ : 0 < Real.log Z) (hZY : Real.log Z ≤ Real.log Y) (hc : 0 ≤ c)
    (hJ : c / (Real.log Z) ^ (2 * k) ≤ J) :
    (c / W) * (Y / (Real.log Y) ^ k) ≤ (Y / W) * ((Real.log Z) ^ k * J) := by
  have hP : 0 < (Real.log Z) ^ k := pow_pos hZ _
  have ha : (Real.log Z) ^ k * (c / (Real.log Z) ^ (2 * k)) = c / (Real.log Z) ^ k := by
    rw [two_mul, pow_add, ← mul_div_assoc, mul_comm ((Real.log Z) ^ k),
      mul_div_mul_right _ _ hP.ne']
  calc
    _ = (Y / W) * (c / (Real.log Y) ^ k) := by ring
    _ ≤ (Y / W) * (c / (Real.log Z) ^ k) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hc hP (pow_le_pow_left₀ hZ.le hZY _))
        (div_nonneg hY hW)
    _ ≤ _ :=
      (congrArg ((Y / W) * ·) ha).symm.trans_le
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hJ hP.le) (div_nonneg hY hW))

/-- The positive hit margin absorbs the progression errors and is
bounded below by a fixed positive multiple of both the common scale
and `Y / (log Y)^k`.
The lower bound is uniform in all auxiliary prime sets and residues. -/
public theorem larsen_hit_margin_log_lower
    (hG : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) {s ρ : ℝ} (hs : 2 ≤ s) (hρ : 0 < ρ)
    (hρ' : ρ < 1 / 9) :
    ∃ n : ℕ,
      0 < n ∧
        ∃ ξ : ℝ,
          0 < ξ ∧
            ∀ᶠ y : ℝ in Filter.atTop,
              ∀ (P S : Finset ℕ),
                (∀ p ∈ P, p.Prime ∧ (p : ℝ) ≤ y) →
                  (∀ p ∈ S, p.Prime ∧ (p : ℝ) ≤ y) →
                    let Y := larsenSieveLength s y
                    let D := ∏ p ∈ P, p
                    let R := ∏ p ∈ S, p
                    let Z := ⌊(Y : ℝ) ^ ρ⌋₊ + 1
                    ∀ (d : Fin n ↪ ℕ) {c : ℕ},
                      c < 2 * D →
                        (∀ i, d i ∣ D) →
                          (∀ i, (2 * R * d i * c + 1).Coprime D) →
                            let A (i : Fin n) := 4 * R * D * d i
                            let B (i : Fin n) := 2 * R * d i * c + 1
                            let k := Fintype.card (Fin n)
                            let W := ∏ p ∈ (Finset.range (2 * k + 1)).filter Nat.Prime, p
                            let Q := (Finset.range (Z + 1)).filter Nat.Prime
                            let J :=
                              ∏ p ∈ Q,
                                (1 + ∑ i, AnalyticNumberTheory.AGP.maynardEulerAlpha A B W p i) *
                                  (1 - 1 / (p : ℝ)) ^ k
                            let V := ((Y : ℝ) / W) * (Real.log Z ^ k * J)
                            let U :=
                              AnalyticNumberTheory.AGP.maynardDivisorTuples
                                (AnalyticNumberTheory.AGP.maynardAffineInput A B W Z) Z
                            let w :=
                              AnalyticNumberTheory.AGP.tupleSieveWeight Finset.univ U
                                (fun i t ↦ A i * t + B i)
                                (AnalyticNumberTheory.AGP.maynardAffineCoeff A B W Z)
                            let hits (t : ℕ) :=
                              (Finset.univ.filter fun i : Fin n ↦
                                  (AnalyticNumberTheory.AGP.larsenForm D R c (d i) t).Prime).card
                            ∃ v < W,
                              (∀ i, (A i * v + B i).Coprime W) ∧
                                let T := (Finset.Ico Y (2 * Y)).filter (fun t ↦ t ≡ v [MOD W])
                                max (ξ * ((Y : ℝ) / Real.log Y ^ k)) (ξ * V) ≤
                                  (∑ t ∈ T, w t * hits t) - 4 * ∑ t ∈ T, w t := by
  obtain ⟨n₀, hn₀⟩ :=
    Filter.eventually_atTop.mp (AnalyticNumberTheory.AGP.maynard_profile_margin_eventually hρ)
  let n := n₀ + 1
  let k := Fintype.card (Fin n)
  have hn : 0 < n := Nat.succ_pos _
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨ε, δ, hε, hδ, h⟩ := hn₀ n (Nat.le_succ _)
  obtain ⟨hI, hmargin⟩ := h (Fin n) (Fintype.card_fin n)
  obtain ⟨c₀, hc₀, hEuler⟩ :=
    AnalyticNumberTheory.AGP.maynard_euler_log_lower_eventually (ι := Fin n)
  let W := ∏ p ∈ (Finset.range (2 * k + 1)).filter Nat.Prime, p
  have hW : 0 < W := Finset.prod_pos fun _ hp ↦ (Finset.mem_filter.mp hp).2.pos
  let q := δ * c₀ / (2 * W)
  let ξ := min q (δ / 2)
  have hξ : 0 < ξ :=
    lt_min (div_pos (mul_pos hδ hc₀) (mul_pos zero_lt_two (Nat.cast_pos.mpr hW))) (half_pos hδ)
  refine ⟨n, hn, ξ, hξ, ?_⟩
  have hZlim := (Filter.tendsto_add_atTop_nat 1).comp (larsen_divisor_floor_tendsto hs hρ)
  have hlog :=
    (tendsto_rpow_atTop (zero_lt_two.trans_le hs)).eventually_ge_atTop (max 1 ((k + 4 : ℝ) / ξ))
  filter_upwards [larsen_prime_hit_margin_eventually (ι := Fin n) hG (k + 1) hs hρ hρ' hε hI,
    hZlim.eventually hEuler, larsen_divisor_cube_eventually hs hρ hρ',
    (larsen_divisor_floor_tendsto hs hρ).eventually_ge_atTop 1, hlog,
    Filter.eventually_ge_atTop (0 : ℝ)] with y hmoment heuler hcut hZ hlog hy
  intro P S hP hS Y D R Z d c hc hd hcop A B k' W' Q J V U w hits
  obtain ⟨v, hv, hv', hm⟩ := hmoment P S hP hS d hc hd hcop
  refine ⟨v, hv, hv', ?_⟩
  intro T
  let l := Real.log (Y : ℝ)
  let F := (Y : ℝ) / l ^ k
  have hAB (i : Fin n) : (A i).Coprime (B i) :=
    AnalyticNumberTheory.AGP.larsen_form_coprime (hcop i)
  have hlog' : max 1 ((k + 4 : ℝ) / ξ) ≤ l := hlog.trans (larsen_sieve_log_bounds hy).1
  have hl : 0 < l := zero_lt_one.trans_le ((le_max_left _ _).trans hlog')
  have hZ' : 1 < Z := Nat.succ_lt_succ (zero_lt_one.trans_le hZ)
  have hlZ : 0 < Real.log (Z : ℝ) := Real.log_pos (Nat.one_lt_cast.mpr hZ')
  have hlZY := Real.log_le_log (Nat.cast_pos.mpr (zero_lt_one.trans hZ')) hcut.1
  have hJ : c₀ / (Real.log Z) ^ (2 * k) ≤ J := heuler A B W' hAB
  have hV : (c₀ / W) * F ≤ V :=
    larsen_scale_log_lower k (Nat.cast_nonneg _) (Nat.cast_nonneg W) hlZ hlZY hc₀.le hJ
  have hF : 0 ≤ F := div_nonneg (Nat.cast_nonneg _) (pow_nonneg hl.le _)
  have hV' : (2 * ξ) * F ≤ V * δ := by
    have e : 2 * q = δ * (c₀ / W) := by
      dsimp only [q]
      rw [div_eq_mul_inv, mul_inv_rev]
      ring
    calc
      _ ≤ (2 * q) * F :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_left _ _) zero_le_two) hF
      _ ≤ _ := by
        rw [e, mul_assoc, mul_comm V]; exact mul_le_mul_of_nonneg_left hV hδ.le
  have herr : (k + 4 : ℝ) * ((Y : ℝ) / l ^ (k + 1)) ≤ ξ * F := by
    have h : ((k : ℝ) + 4) / l ≤ ξ :=
      (div_le_iff₀ hl).mpr
        (by
          have hp := (div_le_iff₀ hξ).mp ((le_max_right _ _).trans hlog')
          rwa [mul_comm ξ l])
    rw [pow_succ, ← div_div]
    exact (mul_le_mul_of_nonneg_right h hF).trans_eq' (by ring)
  have hh : ξ * F ≤ V * δ - (k + 4 : ℝ) * ((Y : ℝ) / l ^ (k + 1)) := by linarith only [hV', herr]
  have hV₀ : 0 ≤ V :=
    (mul_nonneg (div_nonneg hc₀.le (Nat.cast_nonneg W))
          (div_nonneg (Nat.cast_nonneg _) (pow_nonneg hl.le _))).trans
      hV
  have hrel : ξ * V ≤ V * δ - (k + 4 : ℝ) * ((Y : ℝ) / l ^ (k + 1)) := by
    have he := mul_le_mul_of_nonneg_right (min_le_right q (δ / 2)) hV₀
    linarith only [hV', herr, he]
  exact
    ((max_le hh hrel).trans (sub_le_sub_right (mul_le_mul_of_nonneg_left hmargin hV₀) _)).trans hm

/-- For the actual Larsen weight, the total mass inspected for small
prime divisors is at most its refined progression main terms plus
an arbitrary logarithmic saving. The initial modulus and the tested
prime cutoff leave room for the two divisor products. -/
public theorem larsen_small_factor_moment_eventually {ι : Type*} [Fintype ι] (b : ℕ) {s ρ γ : ℝ}
    (hs : 2 ≤ s) (hρ : 0 < ρ) (hρ' : ρ < 1 / 9) (hγ : γ ≤ 1 / 24) :
    ∀ᶠ y : ℝ in Filter.atTop,
      ∀ (P S : Finset ℕ),
        let Y := larsenSieveLength s y
        let D := ∏ p ∈ P, p
        let R := ∏ p ∈ S, p
        let Z := ⌊(Y : ℝ) ^ ρ⌋₊ + 1
        let z := ⌊(Y : ℝ) ^ γ⌋₊
        let Q := (Finset.Icc 1 z).filter Nat.Prime
        ∀ (d : ι ↪ ℕ) (c W v : ℕ),
          (∀ i, (2 * R * d i * c + 1).Coprime D) →
            0 < W →
              (W : ℝ) ≤ (Y : ℝ) ^ (1 / 24 : ℝ) →
                let A (i : ι) := 4 * R * D * d i
                let B (i : ι) := 2 * R * d i * c + 1
                let U :=
                  AnalyticNumberTheory.AGP.maynardDivisorTuples
                    (AnalyticNumberTheory.AGP.maynardAffineInput A B W Z) Z
                let coeff := AnalyticNumberTheory.AGP.maynardAffineCoeff A B W Z
                let w :=
                  AnalyticNumberTheory.AGP.tupleSieveWeight Finset.univ U (fun i t ↦ A i * t + B i)
                    coeff
                (∑ i : ι,
                    ∑ p ∈ Q,
                      ∑ t ∈ Finset.Ico Y (2 * Y) with t ≡ v [MOD W] ∧ p ∣ A i * t + B i, w t) ≤
                  (∑ i : ι,
                      ∑ p ∈ Q,
                        AnalyticNumberTheory.AGP.dyadicTupleFactorMain U A B coeff W v Y i p) +
                    (Y : ℝ) / Real.log Y ^ b := by
  let k := Fintype.card ι
  let a := 2 * k + k + 1
  have hbudget :=
    AnalyticNumberTheory.AGP.small_factor_budget_of_powers k a b (ε := 1 / 24) (δ := γ) (ρ := 1 / 9)
      (by linarith only [hγ]) (by linarith only [hγ])
  have hY : Filter.Tendsto (fun y : ℝ ↦ (larsenSieveLength s y : ℝ)) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun _ ↦ Nat.le_ceil _)
      (Real.tendsto_exp_atTop.comp (tendsto_rpow_atTop (zero_lt_two.trans_le hs)))
  have hlog :=
    (tendsto_rpow_atTop (zero_lt_two.trans_le hs)).eventually_ge_atTop
      (max 1 ((2 : ℝ) ^ (2 * k + k)))
  filter_upwards [hY.eventually hbudget, hY.eventually_ge_atTop 1,
    larsen_divisor_cube_eventually hs hρ hρ', hlog, Filter.eventually_ge_atTop (0 : ℝ)] with y
    hbudget hY₁ hcube hlog hy
  intro P S Y D R Z z Q d c W v hcop hW hW' A B U coeff w
  have hlog' : max 1 ((2 : ℝ) ^ (2 * k + k)) ≤ Real.log (Y : ℝ) :=
    hlog.trans (larsen_sieve_log_bounds hy).1
  have hAB (i : ι) : (A i).Coprime (B i) := AnalyticNumberTheory.AGP.larsen_form_coprime (hcop i)
  let C := Real.log Y ^ a
  have hYlog : 1 ≤ Real.log (Y : ℝ) := (le_max_left _ _).trans hlog'
  have hC : 0 ≤ C := pow_nonneg (zero_le_one.trans hYlog) _
  have hZ : (Z : ℝ) ≤ (Y : ℝ) ^ (1 / 9 : ℝ) := by
    apply
      (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
          (by decide : 3 ≠ 0)).mp
    have hh : ((Y : ℝ) ^ (1 / 9 : ℝ)) ^ (3 : ℕ) = (Y : ℝ) ^ (1 / 3 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
      norm_num only
    rw [hh]
    exact hcube.2
  have hz : (z : ℝ) ≤ (Y : ℝ) ^ γ := Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hQ : Q.card ≤ z :=
    (Finset.card_filter_le _ _).trans_eq (by rw [Nat.card_Icc, Nat.add_sub_cancel])
  have hP (p : ℕ) (hp : p ∈ Q) : p.Prime ∧ p ≤ z :=
    ⟨(Finset.mem_filter.mp hp).2, (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2⟩
  let N := ⌊(Y : ℝ) ^ (1 / 3 : ℝ)⌋₊
  have hN : 1 ≤ N :=
    Nat.le_floor
      (by
        rw [Nat.cast_one]
        exact Real.one_le_rpow hY₁ (by norm_num only))
  obtain ⟨hsize, herr⟩ := hbudget W z Z Q.card hW' hz hZ hQ hC le_rfl
  have hmain :=
    AnalyticNumberTheory.AGP.dyadic_small_factor_sum_le U A B coeff W v Y Q hW hN hsize hP hAB hC
      (fun u _ ↦
        AnalyticNumberTheory.AGP.maynard_affine_coeff_le A B W Z u hAB (Nat.succ_pos _) hcube.1
          hYlog ((le_max_right _ _).trans hlog'))
      (fun u hu i ↦ (AnalyticNumberTheory.AGP.maynard_affine_divisor_spec hu).2.2 i |>.1)
      (fun u hu i ↦ (AnalyticNumberTheory.AGP.maynard_affine_divisor_spec hu).2.2 i |>.2.2)
      (fun u hu ↦ (AnalyticNumberTheory.AGP.maynard_affine_divisor_spec hu).1)
  exact hmain.trans (add_le_add_right herr _)

/-- Choose the coefficient of the small-factor loss before choosing the relative
cutoff exponent. For each ensuing cutoff the error is at most this constant
times its square and the common Larsen scale, plus the progression error. -/
public theorem larsen_small_factor_loss_uniform {ι : Type*} [Fintype ι] (b : ℕ) {s ρ : ℝ}
    (hs : 2 ≤ s) (hρ : 0 < ρ) (hρ' : ρ < 1 / 9) :
    ∃ C : ℝ,
      0 ≤ C ∧
        ∀ {ε : ℝ},
          0 ≤ ε →
            ε ≤ 1 →
              ρ * ε ≤ 1 / 24 →
                ∀ᶠ y : ℝ in Filter.atTop,
                  ∀ (P S : Finset ℕ),
                    let Y := larsenSieveLength s y
                    let D := ∏ p ∈ P, p
                    let R := ∏ p ∈ S, p
                    let Z := ⌊(Y : ℝ) ^ ρ⌋₊ + 1
                    let z := ⌊(Y : ℝ) ^ (ρ * ε)⌋₊
                    let Q := (Finset.Icc 1 z).filter Nat.Prime
                    ∀ (d : ι ↪ ℕ) (c W v : ℕ),
                      (∀ i, (2 * R * d i * c + 1).Coprime D) →
                        0 < W →
                          (W : ℝ) ≤ (Y : ℝ) ^ (1 / 24 : ℝ) →
                            let A (i : ι) := 4 * R * D * d i
                            let B (i : ι) := 2 * R * d i * c + 1
                            let k := Fintype.card ι
                            let PZ := (Finset.range (Z + 1)).filter Nat.Prime
                            let J :=
                              ∏ p ∈ PZ,
                                (1 + ∑ i, AnalyticNumberTheory.AGP.maynardEulerAlpha A B W p i) *
                                  (1 - 1 / (p : ℝ)) ^ k
                            let V := ((Y : ℝ) / W) * (Real.log Z ^ k * J)
                            let U :=
                              AnalyticNumberTheory.AGP.maynardDivisorTuples
                                (AnalyticNumberTheory.AGP.maynardAffineInput A B W Z) Z
                            let coeff := AnalyticNumberTheory.AGP.maynardAffineCoeff A B W Z
                            let L (i : ι) (t : ℕ) := A i * t + B i
                            let w := AnalyticNumberTheory.AGP.tupleSieveWeight Finset.univ U L coeff
                            let T := (Finset.Ico Y (2 * Y)).filter (fun t ↦ t ≡ v [MOD W])
                            (∀ i, (A i * v + B i).Coprime W) →
                              (∀ p, p.Prime → p ≤ 2 * k → p ∣ W) →
                              (∑ t ∈ T with ∃ i ∈ (Finset.univ : Finset ι), ∃ p ∈ Q, p ∣ L i t,
                                  w t) ≤
                                C * ε ^ 2 * V + (Y : ℝ) / Real.log Y ^ b := by
  obtain ⟨C, hC, hmain⟩ := AnalyticNumberTheory.AGP.maynard_factor_main_sum_le (ι := ι)
  refine ⟨C, hC, fun {ε} hε hε' hγ ↦ ?_⟩
  have hZ := (Filter.tendsto_add_atTop_nat 1).comp (larsen_divisor_floor_tendsto hs hρ)
  have hY : Filter.Tendsto (fun y : ℝ ↦ (larsenSieveLength s y : ℝ)) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun _ ↦ Nat.le_ceil _)
      (Real.tendsto_exp_atTop.comp (tendsto_rpow_atTop (zero_lt_two.trans_le hs)))
  filter_upwards [hZ.eventually hmain, hY.eventually_ge_atTop 1,
    larsen_small_factor_moment_eventually (ι := ι) b hs hρ hρ' hγ] with y hmain hY₁ hcount
  intro P S Y D R Z z Q d c W v hcop hW hW' A B k PZ J V U coeff L w T hv hWsmall
  have hAB (i : ι) : (A i).Coprime (B i) := AnalyticNumberTheory.AGP.larsen_form_coprime (hcop i)
  have hY₀ : 0 ≤ (Y : ℝ) := Nat.cast_nonneg _
  have hZ' : (Y : ℝ) ^ ρ ≤ (Z : ℝ) := by
    change _ ≤ ((⌊(Y : ℝ) ^ ρ⌋₊ + 1 : ℕ) : ℝ)
    rw [Nat.cast_add, Nat.cast_one]
    exact (Nat.lt_floor_add_one _).le
  have hz : 0 < z :=
    Nat.le_floor
      (by
        rw [Nat.cast_one]
        exact Real.one_le_rpow hY₁ (mul_nonneg hρ.le hε))
  have hz' : (z : ℝ) ≤ (Y : ℝ) ^ (ρ * ε) := Nat.floor_le (Real.rpow_nonneg hY₀ _)
  have hzZ : z ≤ Z :=
    Nat.cast_le.mp
      (hz'.trans
        ((Real.rpow_le_rpow_of_exponent_le hY₁ (mul_le_of_le_one_right hρ.le hε')).trans hZ'))
  have hzpow : (z : ℝ) ≤ (Z : ℝ) ^ ε := by
    rw [Real.rpow_mul hY₀] at hz'
    exact hz'.trans (Real.rpow_le_rpow (Real.rpow_nonneg hY₀ _) hZ' hε)
  have hQ (p : ℕ) (hp : p ∈ Q) : p.Prime ∧ p ≤ z :=
    ⟨(Finset.mem_filter.mp hp).2, (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2⟩
  have hm := hmain A B W v Y hAB hv hWsmall hz hzZ hzpow Q hQ
  have hc :=
    (hcount P S d c W v hcop hW hW').trans (add_le_add hm (le_refl ((Y : ℝ) / Real.log Y ^ b)))
  refine (AnalyticNumberTheory.AGP.tuple_small_factor_mass_le Finset.univ U L coeff T Q).trans ?_
  simp only [T, Finset.filter_filter]
  exact hc

/-- The total weight at parameters with a tested small prime factor is
bounded by a constant times the squared relative cutoff exponent and
the common Larsen scale, plus the progression counting error. The
constant is uniform in the auxiliary products and the chosen residue. -/
public theorem larsen_small_factor_loss_eventually {ι : Type*} [Fintype ι] (b : ℕ) {s ρ ε : ℝ}
    (hs : 2 ≤ s) (hρ : 0 < ρ) (hρ' : ρ < 1 / 9) (hε : 0 ≤ ε) (hε' : ε ≤ 1) (hγ : ρ * ε ≤ 1 / 24) :
    ∃ C : ℝ,
      0 ≤ C ∧
        ∀ᶠ y : ℝ in Filter.atTop,
          ∀ (P S : Finset ℕ),
            let Y := larsenSieveLength s y
            let D := ∏ p ∈ P, p
            let R := ∏ p ∈ S, p
            let Z := ⌊(Y : ℝ) ^ ρ⌋₊ + 1
            let z := ⌊(Y : ℝ) ^ (ρ * ε)⌋₊
            let Q := (Finset.Icc 1 z).filter Nat.Prime
            ∀ (d : ι ↪ ℕ) (c W v : ℕ),
              (∀ i, (2 * R * d i * c + 1).Coprime D) →
                0 < W →
                  (W : ℝ) ≤ (Y : ℝ) ^ (1 / 24 : ℝ) →
                    let A (i : ι) := 4 * R * D * d i
                    let B (i : ι) := 2 * R * d i * c + 1
                    let k := Fintype.card ι
                    let PZ := (Finset.range (Z + 1)).filter Nat.Prime
                    let J :=
                      ∏ p ∈ PZ,
                        (1 + ∑ i, AnalyticNumberTheory.AGP.maynardEulerAlpha A B W p i) *
                          (1 - 1 / (p : ℝ)) ^ k
                    let V := ((Y : ℝ) / W) * (Real.log Z ^ k * J)
                    let U :=
                      AnalyticNumberTheory.AGP.maynardDivisorTuples
                        (AnalyticNumberTheory.AGP.maynardAffineInput A B W Z) Z
                    let coeff := AnalyticNumberTheory.AGP.maynardAffineCoeff A B W Z
                    let L (i : ι) (t : ℕ) := A i * t + B i
                    let w := AnalyticNumberTheory.AGP.tupleSieveWeight Finset.univ U L coeff
                    let T := (Finset.Ico Y (2 * Y)).filter (fun t ↦ t ≡ v [MOD W])
                    (∀ i, (A i * v + B i).Coprime W) →
                      (∀ p, p.Prime → p ≤ 2 * k → p ∣ W) →
                      (∑ t ∈ T with ∃ i ∈ (Finset.univ : Finset ι), ∃ p ∈ Q, p ∣ L i t, w t) ≤
                        C * ε ^ 2 * V + (Y : ℝ) / Real.log Y ^ b := by
  obtain ⟨C, hC, h⟩ := larsen_small_factor_loss_uniform (ι := ι) b hs hρ hρ'
  exact ⟨C, hC, h hε hε' hγ⟩

/-- Choose a positive cutoff exponent after the loss coefficient and margin
are fixed, so the quadratic loss consumes at most a quarter of the margin. -/
private theorem larsen_choose_cutoff {k C ξ ρ : ℝ} (hk : 0 ≤ k) (hC : 0 ≤ C) (hξ : 0 < ξ)
    (hρ : ρ ≤ 1) : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ρ * ε ≤ 1 / 24 ∧ k * (C * ε ^ 2) ≤ ξ / 4 := by
  let scale := 4 * (k + 1) * (C + 1)
  have hk₁ := add_pos_of_nonneg_of_pos hk zero_lt_one
  have hscale : 0 < scale :=
    mul_pos (mul_pos (by norm_num only) hk₁) (add_pos_of_nonneg_of_pos hC zero_lt_one)
  have hsmall : 0 < min (1 / 24 : ℝ) (ξ / scale) := lt_min (by norm_num only) (div_pos hξ hscale)
  obtain ⟨ε, hε, hu⟩ := exists_between hsmall
  have ha := hu.le.trans (min_le_left (1 / 24 : ℝ) (ξ / scale))
  have hb := hu.le.trans (min_le_right (1 / 24 : ℝ) (ξ / scale))
  have hε₁ : ε ≤ 1 := ha.trans (by norm_num only)
  have he := (le_div_iff₀ hscale).mp hb
  refine ⟨ε, hε, hε₁, (mul_le_of_le_one_left hε.le hρ).trans ha, ?_⟩
  have hε₂ : ε ^ 2 ≤ ε := by
    rw [pow_two]
    exact mul_le_of_le_one_right hε.le hε₁
  have hkC : k * C ≤ (k + 1) * (C + 1) :=
    mul_le_mul (le_add_of_nonneg_right zero_le_one) (le_add_of_nonneg_right zero_le_one) hC hk₁.le
  calc
    _ ≤ k * C * ε := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left hε₂ (mul_nonneg hk hC)
    _ ≤ (k + 1) * (C + 1) * ε := mul_le_mul_of_nonneg_right hkC hε.le
    _ ≤ _ := by
      dsimp only [scale] at he
      linarith only [show ε * (4 * (k + 1) * (C + 1)) = 4 * ((k + 1) * (C + 1) * ε) by ring, he]

/-- A fixed positive sieve exponent makes the rounded parameter length
unbounded. This supplies the common threshold for all auxiliary blocks. -/
private theorem larsen_length_tendsto {s : ℝ} (hs : 2 ≤ s) :
    Filter.Tendsto (fun y : ℝ ↦ (larsenSieveLength s y : ℝ)) Filter.atTop Filter.atTop :=
  Filter.tendsto_atTop_mono (fun _ ↦ Nat.le_ceil _)
    (Real.tendsto_exp_atTop.comp (tendsto_rpow_atTop (zero_lt_two.trans_le hs)))

/-- On a sufficiently large sieve window all the affine values are positive
and bounded by the cube of the common sieve length, uniformly in the block. -/
private theorem larsen_form_values_eventually {s : ℝ} (hs : 2 ≤ s) :
    ∀ᶠ y : ℝ in Filter.atTop,
      ∀ (P S : Finset ℕ),
        (∀ p ∈ P, p.Prime ∧ (p : ℝ) ≤ y) →
          (∀ p ∈ S, p.Prime ∧ (p : ℝ) ≤ y) →
            let Y := larsenSieveLength s y
            let D := ∏ p ∈ P, p
            let R := ∏ p ∈ S, p
            ∀ {c d t : ℕ},
              c < 2 * D →
                d ∣ D →
                t < 2 * Y →
                0 < AnalyticNumberTheory.AGP.larsenForm D R c d t ∧
                  AnalyticNumberTheory.AGP.larsenForm D R c d t ≤ Y ^ 3 := by
  filter_upwards [larsen_max_slope_subpower hs (show (0 : ℝ) < 1 by exact zero_lt_one),
    (larsen_length_tendsto hs).eventually_ge_atTop 3] with y hsize hY
  intro P S hP hS Y D R c d t hc hd ht
  have hD : 0 < D := Finset.prod_pos fun p hp ↦ (hP p hp).1.pos
  have hR : 0 < R := Finset.prod_pos fun p hp ↦ (hS p hp).1.pos
  have hY₃ : 3 ≤ Y := Nat.cast_le.mp (by simpa only [Nat.cast_ofNat] using hY)
  have hcoef : 4 * R * D ^ 2 ≤ Y := by
    have h := hsize P S hP hS
    rw [← Nat.cast_prod, ← Nat.cast_prod, Real.rpow_one] at h
    change 4 * (∏ p ∈ S, p) * (∏ p ∈ P, p) ^ 2 ≤ larsenSieveLength s y
    exact_mod_cast h
  obtain ⟨hA, hB⟩ :=
    AnalyticNumberTheory.AGP.larsen_form_coeff_le hR (Nat.pos_of_dvd_of_pos hd hD)
      (Nat.le_of_dvd hD hd) hc
  have hy : Y ≤ Y * Y := Nat.le_mul_of_pos_right Y (Nat.lt_of_lt_of_le (by decide) hY₃)
  refine ⟨Nat.succ_pos _, ?_⟩
  rw [AnalyticNumberTheory.AGP.larsen_form_affine]
  calc
    _ ≤ Y * (2 * Y) + Y := Nat.add_le_add (Nat.mul_le_mul (hA.trans hcoef) ht.le) (hB.trans hcoef)
    _ ≤ Y * (2 * Y) + Y * Y := Nat.add_le_add_left hy _
    _ = 3 * (Y * Y) := by ring
    _ ≤ Y * (Y * Y) := Nat.mul_le_mul_right _ hY₃
    _ = _ := by ring

/-- The remaining sieve input for the GRH short-interval construction.
At every fixed sieve exponent `s ≥ 2`, a common block size and positive
density constant work eventually for every pair of auxiliary prime products.
The individual block criterion is `LarsenFiveSieveAt`. -/
@[expose]
public def LarsenUniformFiveSieve : Prop :=
  ∀ s : ℝ,
    2 ≤ s →
      ∃ (M : ℕ) (ξ : ℝ),
        0 < ξ ∧
          ∀ᶠ y : ℝ in Filter.atTop,
            ∀ P S : Finset ℕ,
              (∀ p ∈ P, p.Prime ∧ (p : ℝ) ≤ y) →
                (∀ p ∈ S, p.Prime ∧ (p : ℝ) ≤ y) →
                LarsenFiveSieveAt M ξ (larsenSieveLength s y) (P.prod id) (S.prod id)

/-- The logarithmic counting error consumes at most a quarter of the margin
when the common sieve length is sufficiently large. -/
private theorem larsen_loss_error_le {Y ξ : ℝ} {k : ℕ} (hY : 1 < Y) (hξ : 0 < ξ)
    (hlog : 4 * (k : ℝ) / ξ ≤ Real.log Y) :
    (k : ℝ) * (Y / Real.log Y ^ (k + 1)) ≤ ξ / 4 * (Y / Real.log Y ^ k) := by
  have hl := Real.log_pos hY
  have h := (div_le_iff₀ hξ).mp hlog
  have hdiv : (k : ℝ) / Real.log Y ≤ ξ / 4 :=
    (div_le_iff₀ hl).mpr
      (by linarith only [h, show ξ / 4 * Real.log Y = Real.log Y * ξ / 4 by ring])
  rw [pow_succ, ← div_div]
  exact
    (mul_le_mul_of_nonneg_right hdiv
          (div_nonneg (zero_le_one.trans hY.le) (pow_nonneg hl.le _))).trans_eq'
      (by ring)

/-- Under Dirichlet GRH, a common block size and a positive density work
uniformly for all sufficiently large Larsen sieve windows and usable residues.
Subtract the small-factor loss from the signed hit moment before applying the
weight cap to the surviving parameters. -/
public theorem larsen_uniform_five_of_GRH
    (hG : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) : LarsenUniformFiveSieve := by
  intro s hs
  let ρ : ℝ := 1 / 12
  have hρ : 0 < ρ := by norm_num only [ρ]
  have hρ' : ρ < 1 / 9 := by norm_num only [ρ]
  obtain ⟨n, hn, ξ, hξ, hmargin⟩ := larsen_hit_margin_log_lower hG hs hρ hρ'
  let k := Fintype.card (Fin n)
  let W := ∏ p ∈ (Finset.range (2 * k + 1)).filter Nat.Prime, p
  have hW : 0 < W := Finset.prod_pos fun _ hp ↦ (Finset.mem_filter.mp hp).2.pos
  have hk : 0 < k := by simpa only [k, Fintype.card_fin] using hn
  obtain ⟨C, hC, hloss⟩ := larsen_small_factor_loss_uniform (ι := Fin n) (k + 1) hs hρ hρ'
  obtain ⟨ε, hε, hε₁, hγ, hcut⟩ :=
    larsen_choose_cutoff (k := (k : ℝ)) (Nat.cast_nonneg k) hC hξ (show ρ ≤ 1 by norm_num only [ρ])
  obtain ⟨b, hb⟩ := exists_nat_ge (3 / (ρ * ε))
  have hpowb : (3 : ℝ) ≤ (ρ * ε) * b := by
    rw [mul_comm]
    exact (div_le_iff₀ (mul_pos hρ hε)).mp hb
  obtain ⟨δ, hδ, hcount⟩ :=
    AnalyticNumberTheory.AGP.maynard_five_count_of_margin (ι := Fin n) b (b * k) W hk hW
      (half_pos hξ)
  refine ⟨n, δ, hδ, ?_⟩
  have hYlim := larsen_length_tendsto hs
  have hWlim := (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 24 by norm_num only)).comp hYlim
  have hlog := (tendsto_rpow_atTop (zero_lt_two.trans_le hs)).eventually_ge_atTop (4 * (k : ℝ) / ξ)
  have hZlim := (Filter.tendsto_add_atTop_nat 1).comp (larsen_divisor_floor_tendsto hs hρ)
  filter_upwards [hmargin, hloss hε.le hε₁ hγ, hZlim.eventually hcount,
    larsen_divisor_cube_eventually hs hρ hρ', larsen_form_values_eventually hs,
    hWlim.eventually_ge_atTop (W : ℝ), hYlim.eventually_gt_atTop 1, hlog,
    Filter.eventually_ge_atTop (0 : ℝ)] with y hm hl hc hZ hvalue hWY hY hlog hy
  intro P S hP hS block c hcard hdiv hres _ _ hcop
  let e : Fin n ≃ ↥block := (Fintype.equivFinOfCardEq ((Fintype.card_coe block).trans hcard)).symm
  let d : Fin n ↪ ℕ := e.toEmbedding.trans (Function.Embedding.subtype _)
  let Y := larsenSieveLength s y
  let D := ∏ p ∈ P, p
  let R := ∏ p ∈ S, p
  let Z := ⌊(Y : ℝ) ^ ρ⌋₊ + 1
  let z := (Y : ℝ) ^ (ρ * ε)
  let Q := (Finset.Icc 1 ⌊z⌋₊).filter Nat.Prime
  let A (i : Fin n) := 4 * R * D * d i
  let B (i : Fin n) := 2 * R * d i * c + 1
  let L (i : Fin n) (t : ℕ) := A i * t + B i
  let bad (t : ℕ) := ∃ i ∈ (Finset.univ : Finset (Fin n)), ∃ p ∈ Q, p ∣ L i t
  let hits (t : ℕ) := (Finset.univ.filter fun i : Fin n ↦ (L i t).Prime).card
  let J :=
    ∏ p ∈ (Finset.range (Z + 1)).filter Nat.Prime,
      (1 + ∑ i, AnalyticNumberTheory.AGP.maynardEulerAlpha A B W p i) * (1 - 1 / (p : ℝ)) ^ k
  let V := ((Y : ℝ) / W) * (Real.log Z ^ k * J)
  let w :=
    AnalyticNumberTheory.AGP.tupleSieveWeight Finset.univ
      (AnalyticNumberTheory.AGP.maynardDivisorTuples
        (AnalyticNumberTheory.AGP.maynardAffineInput A B W Z) Z)
      L (AnalyticNumberTheory.AGP.maynardAffineCoeff A B W Z)
  have hmem (i : Fin n) : d i ∈ block := (e i).property
  have hcop' (i : Fin n) : (B i).Coprime D := hcop (d i) (hmem i)
  have hAB (i : Fin n) : (A i).Coprime (B i) :=
    AnalyticNumberTheory.AGP.larsen_form_coprime (hcop' i)
  have hform (i : Fin n) (t : ℕ) : AnalyticNumberTheory.AGP.larsenForm D R c (d i) t = L i t :=
    AnalyticNumberTheory.AGP.larsen_form_affine D R c (d i) t
  obtain ⟨v, _, hv, hM⟩ := hm P S hP hS d hres (fun i ↦ hdiv _ (hmem i)) hcop'
  let T := (Finset.Ico Y (2 * Y)).filter (fun t ↦ t ≡ v [MOD W])
  have hM' :
    max (ξ * ((Y : ℝ) / Real.log Y ^ k)) (ξ * V) ≤ (∑ t ∈ T, w t * hits t) - 4 * ∑ t ∈ T, w t := by
    simpa only [hits, L, A, B, AnalyticNumberTheory.AGP.larsen_form_affine] using hM
  have hsmall (p : ℕ) (hp : p.Prime) (hpk : p ≤ 2 * k) : p ∣ W :=
    Finset.dvd_prod_of_mem (fun p : ℕ ↦ p)
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hpk), hp⟩)
  have hl' : (∑ t ∈ T with bad t, w t) ≤ C * ε ^ 2 * V + (Y : ℝ) / Real.log Y ^ (k + 1) := by
    simpa only [bad, T, w, V, J, L, A, B, Z, Y, Q, z, k] using
      (hl P S d c W v hcop' hW hWY hv hsmall)
  have hV : 0 ≤ V :=
    mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (mul_nonneg (pow_nonneg (Real.log_natCast_nonneg _) _)
        (larsen_euler_nonneg A B W _ (fun _ hp ↦ (Finset.mem_filter.mp hp).2) hAB))
  have he := larsen_loss_error_le hY hξ (hlog.trans (larsen_sieve_log_bounds hy).1)
  have hpen :
    (k : ℝ) * (∑ t ∈ T with bad t, w t) ≤ ξ / 4 * V + ξ / 4 * ((Y : ℝ) / Real.log Y ^ k) := by
    refine (mul_le_mul_of_nonneg_left hl' (Nat.cast_nonneg k)).trans ?_
    rw [mul_add, ← mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_right hcut hV) he
  have hmoment :
    ξ / 2 * V + 4 * (∑ t ∈ T, w t) + (k : ℝ) * (∑ t ∈ T with bad t, w t) ≤
      ∑ t ∈ T, w t * hits t := by
    have h₁ := (le_max_right _ _).trans hM'
    have h₂ := (le_max_left _ _).trans hM'
    linarith only [h₁, h₂, hpen]
  have hY₀ : 0 ≤ (Y : ℝ) := Nat.cast_nonneg _
  have hz : 1 < z := Real.one_lt_rpow hY (mul_pos hρ hε)
  have hb' : (Y : ℝ) ^ (3 : ℕ) ≤ z ^ b := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hY₀]
    exact Real.rpow_le_rpow_of_exponent_le hY.le hpowb
  have hL (t : ℕ) (ht : t ∈ T) (i : Fin n) : 0 < L i t ∧ (L i t : ℝ) ≤ z ^ b := by
    obtain ⟨hpos, hle⟩ :=
      hvalue P S hP hS hres (hdiv _ (hmem i)) (Finset.mem_Ico.mp (Finset.mem_filter.mp ht).1).2
    rw [AnalyticNumberTheory.AGP.larsen_form_affine] at hpos hle
    exact ⟨hpos, (by exact_mod_cast hle : (L i t : ℝ) ≤ (Y : ℝ) ^ (3 : ℕ)).trans hb'⟩
  have hrough {t : ℕ} (hn : ¬bad t) (i : Fin n) (p : ℕ) (hp : p ∈ (L i t).primeFactors) :
    z ≤ (p : ℝ) := by
    obtain ⟨hprime, hdvd, _⟩ := Nat.mem_primeFactors.mp hp
    by_contra! hlt
    exact
      hn
        ⟨i, Finset.mem_univ _, p,
          Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨hprime.one_lt.le, Nat.le_floor hlt.le⟩, hprime⟩,
          hdvd⟩
  have hcard' (t : ℕ) (ht : t ∈ T) (hn : ¬bad t) : (∏ i, L i t : ℕ).primeFactors.card ≤ b * k := by
    have hpos : 0 < ∏ i, L i t := Finset.prod_pos fun i _ ↦ (hL t ht i).1
    have hle : ((∏ i, L i t : ℕ) : ℝ) ≤ z ^ (b * k) := by
      rw [Nat.cast_prod, pow_mul]
      exact
        (Finset.prod_le_prod₀ (fun i _ ↦ Nat.cast_nonneg (L i t))
              (fun i _ ↦ (hL t ht i).2)).trans_eq
          (Finset.prod_const _)
    refine AnalyticNumberTheory.AGP.rough_prime_factors_card hpos hz hle (fun p hp ↦ ?_)
    obtain ⟨hprime, hdvd, _⟩ := Nat.mem_primeFactors.mp hp
    obtain ⟨i, _, hi⟩ := (hprime.prime.dvd_finsetProd_iff (L · t)).mp hdvd
    exact hrough hn i p (Nat.mem_primeFactors.mpr ⟨hprime, hi, (hL t ht i).1.ne'⟩)
  have hsuccess :=
    hc A B hAB T bad (Y := Y) (Nat.cast_le.mp hZ.1) hz hL (fun _ _ ↦ hrough) hcard'
      (by simpa only [V, J, w, hits, L, k, Z, Y, Function.comp_apply, mul_assoc] using hmoment)
  rw [Fintype.card_fin] at hsuccess
  rw [← mul_div_assoc] at hsuccess
  refine hsuccess.trans (Nat.cast_le.mpr (Finset.card_le_card ?_))
  intro t ht
  obtain ⟨ht, hfive⟩ := Finset.mem_filter.mp ht
  refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ht).1, hfive.trans_eq ?_⟩
  refine
    Finset.card_bij (fun i _ ↦ d i) (fun i hi ↦ ?_) (fun i _ j _ hij ↦ d.injective hij)
      (fun j hj ↦ ?_)
  · exact Finset.mem_filter.mpr ⟨hmem i, (hform i t).symm ▸ (Finset.mem_filter.mp hi).2⟩
  · let j' : ↥block := ⟨j, (Finset.mem_filter.mp hj).1⟩
    let i := e.symm j'
    have he : d i = j := congrArg Subtype.val (e.apply_symm_apply j')
    exact
      ⟨i,
        Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by
            change (L i t).Prime
            rw [← hform, he]
            exact (Finset.mem_filter.mp hj).2⟩,
        he⟩

/-- Under GRH and the uniform five-prime sieve input, every sufficiently large
real target has the Larsen count of Carmichael numbers in its right-hand open
interval, passing all positive integer bases through the specified growing cutoff.
Choose the window rates for each fixed `p > 2` and `K > 0`, and supply the
smooth auxiliary primes from GRH before applying the existing construction. -/
public theorem larsen_mr_bounds_of_GRH_five
    (hG : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hfive : LarsenUniformFiveSieve)
    {p K : ℝ} (hp : 2 < p) (hK : 0 < K) :
    ∀ᶠ X : ℝ in Filter.atTop,
      ∃ R : Finset ℕ,
        Real.exp (Real.log X / Real.log (Real.log X) ^ p) ≤ (R.card : ℝ) ∧
          ∀ n ∈ R,
            X < (n : ℝ) ∧
              (n : ℝ) < X + X / (Real.log X) ^ p⁻¹ ∧
              Nat.IsCarmichael n ∧
              ∀ a : ℕ,
                0 < a →
                  (a : ℝ) ≤ K * Real.log (Real.log n) * Real.log (Real.log (Real.log n)) →
                  StrongMillerRabinPass n (a : ZMod n) := by
  let s := (2 + p) / 2
  let η := Real.log (4 / 3 : ℝ) / 16
  let κ := min 1 (η / 64)
  let α := min 1 (min (κ / (2 * K)) (η * Real.log 2 / 8))
  let β := 2 * α
  let m := ⌈s + 1⌉₊
  have hs : 2 ≤ s := by
    dsimp only [s]; linarith only [hp]
  have hsp : s < p := by
    dsimp only [s]; linarith only [hp]
  have hη : 0 < η := div_pos (Real.log_pos (by norm_num only)) (by norm_num only)
  have hκ : 0 < κ := lt_min zero_lt_one (div_pos hη (by norm_num only))
  have hκ₁ : κ ≤ 1 := min_le_left _ _
  have hκsmall : κ ≤ η / 64 := min_le_right _ _
  have hα : 0 < α :=
    lt_min zero_lt_one
      (lt_min (div_pos hκ (mul_pos zero_lt_two hK))
        (div_pos (mul_pos hη (Real.log_pos one_lt_two)) (by norm_num only)))
  have hα₁ : α ≤ 1 := min_le_left _ _
  have hβ : α < β := by
    dsimp only [β]; linarith only [hα]
  have hβη : β ≤ (η / 2) * Real.log 2 / 2 := by
    have h : α ≤ η * Real.log 2 / 8 := (min_le_right _ _).trans (min_le_right _ _)
    dsimp only [β]
    linarith only [h]
  have hKα : K * α < κ := by
    have h : α ≤ κ / (2 * K) := (min_le_right _ _).trans (min_le_left _ _)
    have h' := (le_div_iff₀ (mul_pos zero_lt_two hK)).mp h
    nlinarith only [h', hκ]
  obtain ⟨γ, δ, ν, e, u, _, hγ₁, hγ, hδ, hν, he, hdecay, hmesh⟩ := larsen_window_rates hα hα₁ hp
  obtain ⟨M, ξ, hξ, hSieve⟩ := hfive s hs
  refine
    larsen_mr_bounds_of_five M m hs hsp hα hα₁ hβ hη hβη (by simpa only [div_eq_mul_inv] using hγ)
      hγ₁ hδ (a := 3 / 4) (by norm_num only) (by norm_num only) hν he hdecay hmesh hξ
      (Nat.le_ceil _) hK hKα hκ₁ hκsmall ?_
  filter_upwards [AnalyticNumberTheory.AGP.larsen_smooth_primes_of_GRH hG, hSieve,
    Filter.eventually_ge_atTop (1 : ℝ)] with y hsup hSieve hy
  obtain ⟨P, hP, hsm, hcard⟩ := hsup
  let S := ((Nat.primesLE ⌊κ * y⌋₊).erase 2).erase 0
  refine ⟨P, 0, hP, hcard, hsm, ?_⟩
  intro Q hQ _
  refine hSieve Q S (fun q hq ↦ hP q (hQ hq)) ?_
  intro q hq
  have h := Nat.mem_primesLE.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hq).2).2
  have hqκ := (Nat.le_floor_iff (mul_nonneg hκ.le (zero_le_one.trans hy))).mp h.1
  exact ⟨h.2, hqκ.trans (mul_le_of_le_one_left (zero_le_one.trans hy) hκ₁)⟩

/-- Supply the Larsen block criterion from sieve moments for each usable
residue. The first moment must have enough mass above four prime hits.
Subtract a penalty for indices in the bad set. An upper bound for the
weight on successful indices outside that set converts the remaining
margin to the required number of parameters. -/
public theorem larsen_five_sieve_of_moments {M U D R : ℕ} {ξ : ℝ} (hM : 0 < M)
    (h :
      ∀ (block : Finset ℕ) (c : ℕ),
        block.card = M →
          (∀ b ∈ block, b ∣ D) →
            c < 2 * D →
              Odd c →
                c.Coprime D →
                  (∀ b ∈ block, (2 * R * b * c + 1).Coprime D) →
                    let I := Finset.Ico U (2 * U)
                    let hits (t : ℕ) :=
                      (block.filter
                          (fun b ↦ (AnalyticNumberTheory.AGP.larsenForm D R c b t).Prime)).card
                    ∃ (bad : Finset ℕ) (W : ℝ) (w : ℕ → ℝ),
                      0 < W ∧
                        (∀ t ∈ I, 0 ≤ w t) ∧
                        (∀ t ∈ I, t ∉ bad → 4 < hits t → w t ≤ W) ∧
                        (ξ * U / Real.log U ^ M) * ((M : ℝ) * W) + 4 * (∑ t ∈ I, w t) +
                            (M : ℝ) * (∑ t ∈ I with t ∈ bad, w t) ≤
                          ∑ t ∈ I, w t * hits t) :
    LarsenFiveSieveAt M ξ U D R := by
  intro block c hcard hdiv hc ho hcop hconst
  obtain ⟨bad, W, w, hW, hw, hcap, hm⟩ := h block c hcard hdiv hc ho hcop hconst
  exact
    AnalyticNumberTheory.AGP.five_count_of_penalized_moments _ _ w (· ∈ bad) hM hW hw
      (fun _ _ ↦ (Finset.card_filter_le _ _).trans_eq hcard) hcap hm

/-- Apply the rough tuple-weight criterion to the actual divisor block of
Larsen forms. The analytic input supplies the coefficients and a signed
moment margin for each usable residue, uniformly at the required scale. -/
public theorem larsen_five_sieve_of_tuple_moments {M U D R : ℕ} {ξ : ℝ} (hM : 0 < M)
    (h :
      ∀ (block : Finset ℕ) (c : ℕ),
        block.card = M →
          (∀ d ∈ block, d ∣ D) →
            c < 2 * D →
              Odd c →
                c.Coprime D →
                  (∀ d ∈ block, (2 * R * d * c + 1).Coprime D) →
                    let T := Finset.Ico U (2 * U)
                    let L (i : ↥block) := AnalyticNumberTheory.AGP.larsenForm D R c i.val
                    let hits (t : ℕ) := (Finset.univ.filter fun i : ↥block ↦ (L i t).Prime).card
                    ∃ (F : Finset (↥block → ℕ)) (P : Finset ℕ) (coeff : (↥block → ℕ) → ℝ) (b : ℕ) (z
                      C : ℝ),
                      let w := AnalyticNumberTheory.AGP.tupleSieveWeight Finset.univ F L coeff
                      let W := ((2 : ℝ) ^ (b * M) * C) ^ 2
                      1 < z ∧
                        0 < C ∧
                        (∀ d ∈ F, |coeff d| ≤ C) ∧
                        (∀ d ∈ F, ∀ i, Squarefree (d i)) ∧
                        (∀ t ∈ T, ∀ i, 0 < L i t ∧ (L i t : ℝ) ≤ z ^ b) ∧
                        (∀ t ∈ T, ∀ i, ∀ p ∈ (L i t).primeFactors, (p : ℝ) < z → p ∈ P) ∧
                        (ξ * U / Real.log U ^ M) * ((M : ℝ) * W) + 4 * (∑ t ∈ T, w t) +
                            (M : ℝ) * (∑ i : ↥block, ∑ p ∈ P, ∑ t ∈ T with p ∣ L i t, w t) ≤
                          ∑ t ∈ T, w t * hits t) :
    LarsenFiveSieveAt M ξ U D R := by
  intro block c hb hdiv hc ho hcop hconst
  obtain ⟨F, P, coeff, b, z, C, hz, hC, hcoeff, hF, hL, hP, hm⟩ :=
    h block c hb hdiv hc ho hcop hconst
  let T := Finset.Ico U (2 * U)
  let L (i : ↥block) := AnalyticNumberTheory.AGP.larsenForm D R c i.val
  have hk : Fintype.card ↥block = M := (Fintype.card_coe block).trans hb
  have hcount :=
    AnalyticNumberTheory.AGP.five_count_of_rough_tuple_moments F L coeff T P (X :=
      ξ * U / Real.log U ^ M) (by rwa [hk]) hz hC hcoeff hF hL hP (by simpa only [hk] using hm)
  have he (t : ℕ) :
    (Finset.univ.filter fun i : ↥block ↦ (L i t).Prime).card =
      (block.filter fun i ↦ (AnalyticNumberTheory.AGP.larsenForm D R c i t).Prime).card := by
    rw [← Finset.attach_eq_univ, Finset.card_filter, Finset.card_filter]
    exact
      Finset.sum_attach block
        (fun i ↦ if (AnalyticNumberTheory.AGP.larsenForm D R c i t).Prime then 1 else 0)
  simpa only [he] using hcount

/-- Under Dirichlet GRH, every sufficiently large real target has the stated
number of Carmichael numbers in its right-hand open interval. Every positive
integer base through the growing cutoff passes the strong Miller–Rabin test.
The window exponent `p > 2` and cutoff multiplier `K > 0` are arbitrary. -/
public theorem larsen_mr_bounds_of_GRH (hG : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis)
    {p K : ℝ} (hp : 2 < p) (hK : 0 < K) :
    ∀ᶠ X : ℝ in Filter.atTop,
      ∃ R : Finset ℕ,
        Real.exp (Real.log X / Real.log (Real.log X) ^ p) ≤ (R.card : ℝ) ∧
          ∀ n ∈ R,
            X < (n : ℝ) ∧
              (n : ℝ) < X + X / (Real.log X) ^ p⁻¹ ∧
              Nat.IsCarmichael n ∧
              ∀ a : ℕ,
                0 < a →
                  (a : ℝ) ≤ K * Real.log (Real.log n) * Real.log (Real.log (Real.log n)) →
                  StrongMillerRabinPass n (a : ZMod n) :=
  larsen_mr_bounds_of_GRH_five hG (larsen_uniform_five_of_GRH hG) hp hK

end PseudoPrime.PrimeTest.MillerRabin.AGP
