/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.AGP.TupleSieveHitWeight
import PseudoPrime.AnalyticNumberTheory.AGP.LarsenSmoothPrimes
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Uniform approximation of the Maynard prime-hit main term -/

namespace PseudoPrime.AnalyticNumberTheory.AGP

/-- The affine prime-count main term with the actual Maynard coefficients. -/
@[expose]
public noncomputable def maynardHitPrimeMain {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : ι → ℕ)
    (W v R : ℕ) (m : ι) (T : Finset ℕ) : ℝ :=
  let D := maynardDivisorTuples (maynardAffineInput A B W R) R
  let c := maynardAffineCoeff A B W R
  ∑ d ∈ D,
    ∑ e ∈ D,
      c d * c e *
        ((tuplePairRoot Finset.univ A B d e W v).elim 0
          (affinePrimeMain (A m) (B m) T (tuplePairModulus Finset.univ W d e)))

/-- The corresponding prime-hit quadratic form with integrated
coefficients. The progression count and totient ratio are factored out. -/
@[expose]
public noncomputable def maynardHitIntegralMain {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : ι → ℕ) (W R : ℕ) (m : ι) : ℝ :=
  let P₀ := (Finset.range (R + 1)).filter Nat.Prime
  let P := maynardHitPrimeSupport (Fintype.card ι) W R
  let ω := affineSieveRootCount Finset.univ A B
  let Z (V : Finset ℕ) (a : ↥V → Option ι) :=
    (∏ p ∈ V, ((p : ℝ) / affinePrimeFactor (A m) p) / ((p : ℝ) - ω p)) *
      (∏ p ∈ P₀, if p ∈ P \ V ∧ ¬p ∣ A m then (1 : ℝ) else 1 - 1 / (p : ℝ)) *
      ∫ t in 0..Real.log (R / (∏ p ∈ V, p) : ℕ),
        maynardHitLogSlice R m (primeAssignmentTuple (fun p : ↥V ↦ (a p).getD m)) t
  ∑ V ∈ P.powerset with (∏ p ∈ V, p) ≤ R,
    ∑ a ∈ maynardHitAssignments A B m V,
      Z V a *
        ∑ b ∈ maynardHitAssignments A B m V,
          Z V b * ∏ p : ↥V, maynardHitCommonPair (A m) p.val (a p) (b p)

/-- Convert the finite prime-hit error budget to a logarithmic majorant
when the initial modulus and the affine exceptional product have
logarithms bounded on the sieve scale. -/
private theorem hit_budget_log_le {C K M m a r B₁ B₂ : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hm : 0 ≤ m) (ha : 0 ≤ a) (hr : 1 ≤ r) (hB₁ : 0 ≤ B₁) (h₁ : B₁ ≤ r * (Real.log r + m) + a)
    (h₂ : B₂ ≤ Real.log r + (m + a)) :
    let d := 1 + m + a
    C * (1 + B₁) + K * Real.exp B₂ * (M + B₁) ≤
      (C * (1 + d) + K * Real.exp (m + a) * (M + d)) * r ^ 3 := by
  intro d
  have hr₀ : 0 < r := zero_lt_one.trans_le hr
  have hr₂ : 1 ≤ r ^ 2 := one_le_pow₀ hr
  have hr₃ : 1 ≤ r ^ 3 := one_le_pow₀ hr
  have hr23 : r ^ 2 ≤ r ^ 3 := pow_le_pow_right₀ hr (by decide)
  have hr12 : r ≤ r ^ 2 := by simpa only [pow_one] using pow_le_pow_right₀ hr (by decide : 1 ≤ 2)
  have hd : 0 ≤ d := add_nonneg (add_nonneg zero_le_one hm) ha
  have hn : B₁ ≤ d * r ^ 2 := by
    have hlog := (Real.log_le_sub_one_of_pos hr₀).trans (sub_le_self _ zero_le_one)
    calc
      _ ≤ r * (Real.log r + m) + a := h₁
      _ = r * Real.log r + m * r + a := by ring
      _ ≤ r ^ 2 + m * r ^ 2 + a * r ^ 2 := by
        have hlog' : r * Real.log r ≤ r ^ 2 := by
          rw [pow_two]
          exact mul_le_mul_of_nonneg_left hlog hr₀.le
        exact
          add_le_add (add_le_add hlog' (mul_le_mul_of_nonneg_left hr12 hm))
            (le_mul_of_one_le_right ha hr₂)
      _ = _ := by
        dsimp only [d]; ring
  have he : Real.exp B₂ ≤ Real.exp (m + a) * r := by
    rw [mul_comm, ← Real.exp_log hr₀, ← Real.exp_add]
    exact Real.exp_le_exp.mpr h₂
  have hsum : M + B₁ ≤ (M + d) * r ^ 2 := by
    rw [add_mul]
    exact add_le_add (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hr₂ hM) hn
  have hfirst : 1 + B₁ ≤ (1 + d) * r ^ 3 := by
    rw [add_mul, one_mul]
    exact add_le_add hr₃ (hn.trans (mul_le_mul_of_nonneg_left hr23 hd))
  calc
    _ ≤ C * ((1 + d) * r ^ 3) + K * (Real.exp (m + a) * r) * ((M + d) * r ^ 2) :=
      add_le_add (mul_le_mul_of_nonneg_left hfirst hC)
        (mul_le_mul (mul_le_mul_of_nonneg_left he hK) hsum (add_nonneg hM hB₁)
          (mul_nonneg hK (mul_nonneg (Real.exp_nonneg _) hr₀.le)))
    _ = _ := by ring

/-- A cubic auxiliary-logarithm bound on the coefficient error gives
a sixth-power logarithmic error after quadratic summation. The
remaining factor has one inverse power of the sieve logarithm. -/
private theorem hit_error_majorant {D F l r δ : ℝ} (hD : 0 ≤ D) (hF : 0 ≤ F) (hl : 1 ≤ l)
    (hr : 1 ≤ r) (hδ : 0 ≤ δ) (hd : δ ≤ D * r ^ 3) (j : ℕ) :
    (δ * (2 * l + δ)) * (F * (1 + l) ^ j) ≤
      ((2 * D + D ^ 2) * F * 2 ^ j) * (r ^ 6 / l) * l ^ (j + 2) := by
  have hl₀ : 0 < l := zero_lt_one.trans_le hl
  have hr₀ : 0 ≤ r := zero_le_one.trans hr
  have hq : δ * (2 * l + δ) ≤ (2 * D + D ^ 2) * l * r ^ 6 := by
    have hδ' : 0 ≤ D * r ^ 3 := mul_nonneg hD (pow_nonneg hr₀ _)
    have h36 : r ^ 3 ≤ r ^ 6 := pow_le_pow_right₀ hr (by decide)
    calc
      _ = (2 * l) * δ + δ ^ 2 := by ring
      _ ≤ (2 * l) * (D * r ^ 3) + (D * r ^ 3) ^ 2 :=
        add_le_add (mul_le_mul_of_nonneg_left hd (mul_nonneg zero_le_two hl₀.le))
          (pow_le_pow_left₀ hδ hd 2)
      _ = (2 * D * l) * r ^ 3 + D ^ 2 * r ^ 6 := by ring
      _ ≤ (2 * D * l) * r ^ 6 + (D ^ 2 * l) * r ^ 6 := by
        exact
          add_le_add (mul_le_mul_of_nonneg_left h36 (mul_nonneg (mul_nonneg zero_le_two hD) hl₀.le))
            (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (sq_nonneg _) hl)
              (pow_nonneg hr₀ _))
      _ = _ := by ring
  have hp : (1 + l) ^ j ≤ (2 * l) ^ j :=
    pow_le_pow_left₀ (add_nonneg zero_le_one hl₀.le) (by linarith only [hl]) _
  calc
    _ ≤ ((2 * D + D ^ 2) * l * r ^ 6) * (F * (2 * l) ^ j) :=
      mul_le_mul hq (mul_le_mul_of_nonneg_left hp hF)
        (mul_nonneg hF (pow_nonneg (add_nonneg zero_le_one hl₀.le) _))
        (mul_nonneg (mul_nonneg (add_nonneg (mul_nonneg zero_le_two hD) (sq_nonneg _)) hl₀.le)
          (pow_nonneg hr₀ _))
    _ = _ := by
      rw [mul_pow, pow_add, pow_two l]
      have he : (r ^ 6 / l) * (l * l) = r ^ 6 * l := by rw [← mul_assoc, div_mul_cancel₀ _ hl₀.ne']
      calc
        _ = ((2 * D + D ^ 2) * F * 2 ^ j) * l ^ j * (r ^ 6 * l) := by ring
        _ = _ := by
          rw [← he]; ring

/-- Under a logarithmic bound on the affine exceptional product,
the prime-count main term differs from the integrated quadratic form
by a uniform multiple of the sixth power of the auxiliary logarithm
divided by the sieve logarithm, on the normalized scale. -/
public theorem maynard_hit_integral_rate {ι : Type*} [Fintype ι] [DecidableEq ι] {a : ℝ}
    (ha : 0 ≤ a) :
    ∃ q : ℝ,
      0 ≤ q ∧
        ∀ᶠ R : ℕ in Filter.atTop,
          ∀ (A B : ι → ℕ) (W v : ℕ) (m : ι) (T : Finset ℕ),
            (∀ i, (A i).Coprime (B i)) →
              (A m * v + B m).Coprime W →
                W ≠ 0 →
                  affineRootBadProduct Finset.univ A B ≠ 0 →
                    Real.log (W * affineRootBadProduct Finset.univ A B : ℕ) ≤ a * Real.log R →
                      let r := Real.log (⌈Real.log (R : ℝ)⌉₊ : ℕ)
                      let N := ((A m).totient : ℝ) / (((A m) * W).totient : ℝ) * T.card
                      |maynardHitPrimeMain A B W v R m T - N * maynardHitIntegralMain A B W R m| ≤
                        N * ((q * r ^ 6 / Real.log R) * Real.log R ^ (Fintype.card ι + 1)) := by
  obtain ⟨C, K, M, F, hC, hK, hM, hF, herr⟩ := maynard_hit_main_modulus_error (ι := ι)
  obtain ⟨m₀, hm₀, hprefix⟩ := prime_recip_prefix_eventually_le
  let j := Fintype.card ι - 1
  let a' := a + 1
  let d := 1 + m₀ + a'
  let c := C * (1 + d) + K * Real.exp (m₀ + a') * (M + d)
  let q := (2 * c + c ^ 2) * F * 2 ^ j
  have ha' : 0 ≤ a' := add_nonneg ha zero_le_one
  have hd : 0 ≤ d := add_nonneg (add_nonneg zero_le_one hm₀) ha'
  have hc : 0 ≤ c :=
    add_nonneg (mul_nonneg hC (add_nonneg zero_le_one hd))
      (mul_nonneg (mul_nonneg hK (Real.exp_nonneg _)) (add_nonneg hM hd))
  have hq : 0 ≤ q :=
    mul_nonneg (mul_nonneg (add_nonneg (mul_nonneg zero_le_two hc) (sq_nonneg _)) hF)
      (pow_nonneg zero_le_two _)
  refine ⟨q, hq, ?_⟩
  let ell (R : ℕ) := Real.log (R : ℝ)
  let H (R : ℕ) := ⌈ell R⌉₊
  let r (R : ℕ) := Real.log (H R)
  have hell : Filter.Tendsto ell Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hH : Filter.Tendsto H Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop.2 fun n ↦
      (hell.eventually_ge_atTop (n : ℝ)).mono fun R hR ↦
        Nat.cast_le.mp (hR.trans (Nat.le_ceil (ell R)))
  have hr : Filter.Tendsto r Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hH)
  filter_upwards [Filter.eventually_gt_atTop (1 : ℕ), hell.eventually_ge_atTop 1,
    hH.eventually hprefix, hH.eventually_gt_atTop 1, hH.eventually_ge_atTop (2 * Fintype.card ι),
    hr.eventually_ge_atTop 1] with R hR hℓ hpre hH₁ hHk hr₁
  intro A B W v m T hAB hv hW hD hQ r' N
  let small := (Finset.range (H R + 1)).filter Nat.Prime
  let S := Real.log (W * affineRootBadProduct Finset.univ A B : ℕ) + ell R
  let B₁ := (∑ p ∈ small, Real.log p / (p : ℝ)) + S / (H R : ℝ)
  let B₂ := (∑ p ∈ small, 1 / (p : ℝ)) + (S / (H R : ℝ)) / r R
  let Δ := C * (1 + B₁) + K * Real.exp B₂ * (M + B₁)
  have hℓ₀ : 0 < ell R := zero_lt_one.trans_le hℓ
  have hH₀ : 0 < (H R : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hH₁)
  have hr₀ : 0 < r R := zero_lt_one.trans_le hr₁
  have hS : 0 ≤ S := add_nonneg (Real.log_natCast_nonneg _) hℓ₀.le
  have hS' : S / (H R : ℝ) ≤ a' := by
    apply (div_le_iff₀ hH₀).mpr
    calc
      _ ≤ a' * ell R := by
        change Real.log (W * affineRootBadProduct Finset.univ A B : ℕ) + ell R ≤ _
        dsimp only [a']
        rw [add_mul, one_mul]
        exact add_le_add hQ le_rfl
      _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.le_ceil (ell R)) ha'
  have hB₁ : 0 ≤ B₁ :=
    add_nonneg
      (Finset.sum_nonneg fun p _ ↦ div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _))
      (div_nonneg hS hH₀.le)
  have h₁ : B₁ ≤ r R * (Real.log (r R) + m₀) + a' := by
    refine add_le_add ?_ hS'
    calc
      _ ≤ ∑ p ∈ small, r R * (1 / (p : ℝ)) := by
        refine Finset.sum_le_sum fun p hp ↦ ?_
        obtain ⟨hp, hprime⟩ := Finset.mem_filter.mp hp
        rw [mul_one_div]
        exact
          div_le_div_of_nonneg_right
            (Real.log_le_log (Nat.cast_pos.mpr hprime.pos)
              (Nat.cast_le.mpr (Nat.le_of_lt_succ (Finset.mem_range.mp hp))))
            (Nat.cast_nonneg _)
      _ ≤ _ := by
        rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hpre hr₀.le
  have h₂ : B₂ ≤ Real.log (r R) + (m₀ + a') := by
    rw [← add_assoc]
    exact
      add_le_add hpre
        ((div_le_iff₀ hr₀).mpr
          (hS'.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hr₁ ha')))
  have hΔ : 0 ≤ Δ :=
    add_nonneg (mul_nonneg hC (add_nonneg zero_le_one hB₁))
      (mul_nonneg (mul_nonneg hK (Real.exp_nonneg _)) (add_nonneg hM hB₁))
  have hΔ' : Δ ≤ c * r R ^ 3 := hit_budget_log_le hC hK hM hm₀ ha' hr₁ hB₁ h₁ h₂
  have herr' :
    (Δ * (2 * ell R + Δ)) * (F * (1 + ell R) ^ j) ≤
      (q * r R ^ 6 / ell R) * ell R ^ (Fintype.card ι + 1) := by
    have hj : j + 2 = Fintype.card ι + 1 := by
      have hk : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.mpr ⟨m⟩
      dsimp only [j]
      rw [show (2 : ℕ) = 1 + 1 by rfl, ← Nat.add_assoc, Nat.sub_add_cancel hk]
    simpa only [hj, mul_div_assoc] using hit_error_majorant hc hF hℓ hr₁ hΔ hΔ' j
  have hA := herr A B W v R m T hAB hv hR hW hD hH₁ hHk
  exact
    hA.trans
      (mul_le_mul_of_nonneg_left herr'
        (mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)))

/-- On a logarithmic bound for the affine exceptional product, the
integral replacement error is uniformly little-oh of the prime-count
prefactor times the sieve logarithm to the power `k+1`. The affine data
and the progression count may vary with the sieve cutoff. -/
public theorem maynard_hit_integral_eventually {ι : Type*} [Fintype ι] [DecidableEq ι] {a ε : ℝ}
    (ha : 0 ≤ a) (hε : 0 < ε) :
    ∀ᶠ R : ℕ in Filter.atTop,
      ∀ (A B : ι → ℕ) (W v : ℕ) (m : ι) (T : Finset ℕ),
        (∀ i, (A i).Coprime (B i)) →
          (A m * v + B m).Coprime W →
            W ≠ 0 →
              affineRootBadProduct Finset.univ A B ≠ 0 →
                Real.log (W * affineRootBadProduct Finset.univ A B : ℕ) ≤ a * Real.log R →
                  let N := ((A m).totient : ℝ) / (((A m) * W).totient : ℝ) * T.card
                  |maynardHitPrimeMain A B W v R m T - N * maynardHitIntegralMain A B W R m| ≤
                    N * (ε * Real.log R ^ (Fintype.card ι + 1)) := by
  obtain ⟨q, hq, hrate⟩ := maynard_hit_integral_rate (ι := ι) ha
  let l (R : ℕ) := Real.log (R : ℝ)
  let H (R : ℕ) := ⌈l R⌉₊
  have hl : Filter.Tendsto l Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hH : Filter.Tendsto H Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop.2 fun n ↦
      (hl.eventually_ge_atTop (n : ℝ)).mono fun R hR ↦ Nat.cast_le.mp (hR.trans (Nat.le_ceil (l R)))
  have hlim : Filter.Tendsto (fun x : ℝ ↦ Real.log x ^ (6 : ℕ) / x) Filter.atTop (nhds 0) := by
    have h :=
      (isLittleO_log_rpow_rpow_atTop (6 : ℝ)
          (show (0 : ℝ) < 1 from zero_lt_one)).tendsto_div_nhds_zero
    simpa only [Real.rpow_one, Real.rpow_ofNat] using h
  have hlim' := (hlim.const_mul (2 * q)).comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hH)
  have heps : (2 * q) * 0 < ε := by rwa [mul_zero]
  have hsmall := hlim'.eventually (eventually_lt_nhds heps)
  filter_upwards [hrate, hsmall, hl.eventually_ge_atTop 1] with R hrate hsmall hlR
  intro A B W v m T hAB hv hW hD hQ N
  let r := Real.log (H R)
  have hℓ₀ : 0 < l R := zero_lt_one.trans_le hlR
  have hH₀ : 0 < (H R : ℝ) := (lt_of_lt_of_le hℓ₀ (Nat.le_ceil (l R)))
  have hH' : (H R : ℝ) ≤ 2 * l R := by
    have h := Nat.ceil_lt_add_one hℓ₀.le
    linarith only [h, hlR]
  have ht : 1 / l R ≤ 2 / (H R : ℝ) :=
    (div_le_div_iff₀ hℓ₀ hH₀).mpr (by simpa only [one_mul] using hH')
  have hs : q * r ^ 6 / l R ≤ ε := by
    calc
      _ = (q * r ^ 6) * (1 / l R) := (mul_one_div _ _).symm
      _ ≤ (q * r ^ 6) * (2 / (H R : ℝ)) :=
        mul_le_mul_of_nonneg_left ht (mul_nonneg hq (pow_nonneg (Real.log_natCast_nonneg _) _))
      _ = (2 * q) * (r ^ 6 / (H R : ℝ)) := by ring
      _ ≤ _ := hsmall.le
  exact
    (hrate A B W v m T hAB hv hW hD hQ).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs (pow_nonneg hℓ₀.le _))
        (mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)))

end PseudoPrime.AnalyticNumberTheory.AGP
