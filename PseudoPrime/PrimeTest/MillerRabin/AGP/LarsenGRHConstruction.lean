/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTest.MillerRabin.AGP.LarsenSubsetProduct
public import PseudoPrime.AnalyticNumberTheory.GRH.Definition
public import PseudoPrime.AnalyticNumberTheory.AGP.TupleSieveCoefficients
public import PseudoPrime.AnalyticNumberTheory.AGP.TupleSieveSmallFactors
import PseudoPrime.AnalyticNumberTheory.AGP.LarsenSmoothPrimes

/-! # The Larsen short-interval construction from a uniform five-prime sieve -/

namespace PseudoPrime.PrimeTest.MillerRabin.AGP

/-- The remaining sieve input for the GRH short-interval construction.
At every fixed sieve exponent `s ≥ 2`, a common block size and positive
density constant work eventually for every pair of auxiliary prime products.
The individual block criterion is `LarsenFiveSieveAt`. -/
@[expose] public def LarsenUniformFiveSieve : Prop :=
  ∀ s : ℝ, 2 ≤ s → ∃ (M : ℕ) (ξ : ℝ), 0 < ξ ∧
    ∀ᶠ y : ℝ in Filter.atTop, ∀ P S : Finset ℕ,
      (∀ p ∈ P, p.Prime ∧ (p : ℝ) ≤ y) →
      (∀ p ∈ S, p.Prime ∧ (p : ℝ) ≤ y) →
      LarsenFiveSieveAt M ξ (larsenSieveLength s y) (P.prod id) (S.prod id)

/-- Under GRH and the uniform five-prime sieve input, every sufficiently large
real target has the Larsen count of Carmichael numbers in its right-hand open
interval, passing all positive integer bases through the specified growing cutoff.
Choose the window rates for each fixed `p > 2` and `K > 0`, and supply the
smooth auxiliary primes from GRH before applying the existing construction. -/
public theorem larsen_mr_bounds_of_GRH_five
    (hG : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis)
    (hfive : LarsenUniformFiveSieve) {p K : ℝ} (hp : 2 < p) (hK : 0 < K) :
    ∀ᶠ X : ℝ in Filter.atTop, ∃ R : Finset ℕ,
      Real.exp (Real.log X / Real.log (Real.log X) ^ p) ≤ (R.card : ℝ) ∧
        ∀ n ∈ R, X < (n : ℝ) ∧ (n : ℝ) < X + X / (Real.log X) ^ p⁻¹ ∧
          Nat.IsCarmichael n ∧
          ∀ a : ℕ, 0 < a →
            (a : ℝ) ≤ K * Real.log (Real.log n) * Real.log (Real.log (Real.log n)) →
            StrongMillerRabinPass n (a : ZMod n) := by
  let s := (2 + p) / 2
  let η := Real.log (4 / 3 : ℝ) / 16
  let κ := min 1 (η / 64)
  let α := min 1 (min (κ / (2 * K)) (η * Real.log 2 / 8))
  let β := 2 * α
  let m := ⌈s + 1⌉₊
  have hs : 2 ≤ s := by dsimp only [s]; linarith only [hp]
  have hsp : s < p := by dsimp only [s]; linarith only [hp]
  have hη : 0 < η := div_pos (Real.log_pos (by norm_num only)) (by norm_num only)
  have hκ : 0 < κ := lt_min zero_lt_one (div_pos hη (by norm_num only))
  have hκ₁ : κ ≤ 1 := min_le_left _ _
  have hκsmall : κ ≤ η / 64 := min_le_right _ _
  have hα : 0 < α := lt_min zero_lt_one (lt_min (div_pos hκ (mul_pos zero_lt_two hK))
    (div_pos (mul_pos hη (Real.log_pos one_lt_two)) (by norm_num only)))
  have hα₁ : α ≤ 1 := min_le_left _ _
  have hβ : α < β := by dsimp only [β]; linarith only [hα]
  have hβη : β ≤ (η / 2) * Real.log 2 / 2 := by
    have h : α ≤ η * Real.log 2 / 8 := (min_le_right _ _).trans (min_le_right _ _)
    dsimp only [β]
    linarith only [h]
  have hKα : K * α < κ := by
    have h : α ≤ κ / (2 * K) := (min_le_right _ _).trans (min_le_left _ _)
    have h' := (le_div_iff₀ (mul_pos zero_lt_two hK)).mp h
    nlinarith only [h', hκ]
  obtain ⟨γ, δ, ν, e, u, _, hγ₁, hγ, hδ, hν, he, hdecay, hmesh⟩ :=
    larsen_window_rates hα hα₁ hp
  obtain ⟨M, ξ, hξ, hSieve⟩ := hfive s hs
  refine larsen_mr_bounds_of_five M m hs hsp hα hα₁ hβ hη hβη
    (by simpa only [div_eq_mul_inv] using hγ) hγ₁ hδ
    (a := 3 / 4) (by norm_num only) (by norm_num only) hν he hdecay hmesh hξ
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
    (h : ∀ (block : Finset ℕ) (c : ℕ), block.card = M → (∀ b ∈ block, b ∣ D) →
      c < 2 * D → Odd c → c.Coprime D →
      (∀ b ∈ block, (2 * R * b * c + 1).Coprime D) →
      let I := Finset.Ico U (2 * U)
      let hits (t : ℕ) :=
        (block.filter (fun b ↦ (AnalyticNumberTheory.AGP.larsenForm D R c b t).Prime)).card
      ∃ (bad : Finset ℕ) (W : ℝ) (w : ℕ → ℝ), 0 < W ∧ (∀ t ∈ I, 0 ≤ w t) ∧
        (∀ t ∈ I, t ∉ bad → 4 < hits t → w t ≤ W) ∧
        (ξ * U / Real.log U ^ M) * ((M : ℝ) * W) + 4 * (∑ t ∈ I, w t) +
          (M : ℝ) * (∑ t ∈ I with t ∈ bad, w t) ≤ ∑ t ∈ I, w t * hits t) :
    LarsenFiveSieveAt M ξ U D R := by
  intro block c hcard hdiv hc ho hcop hconst
  obtain ⟨bad, W, w, hW, hw, hcap, hm⟩ := h block c hcard hdiv hc ho hcop hconst
  exact AnalyticNumberTheory.AGP.five_count_of_penalized_moments _ _ w (· ∈ bad) hM hW hw
    (fun _ _ ↦ (Finset.card_filter_le _ _).trans_eq hcard) hcap hm

/-- Apply the rough tuple-weight criterion to the actual divisor block of
Larsen forms. The analytic input supplies the coefficients and a signed
moment margin for each usable residue, uniformly at the required scale. -/
public theorem larsen_five_sieve_of_tuple_moments {M U D R : ℕ} {ξ : ℝ} (hM : 0 < M)
    (h : ∀ (block : Finset ℕ) (c : ℕ), block.card = M → (∀ d ∈ block, d ∣ D) →
      c < 2 * D → Odd c → c.Coprime D →
      (∀ d ∈ block, (2 * R * d * c + 1).Coprime D) →
      let T := Finset.Ico U (2 * U)
      let L (i : ↥block) := AnalyticNumberTheory.AGP.larsenForm D R c i.val
      let hits (t : ℕ) := (Finset.univ.filter fun i : ↥block ↦ (L i t).Prime).card
      ∃ (F : Finset (↥block → ℕ)) (P : Finset ℕ) (coeff : (↥block → ℕ) → ℝ)
        (b : ℕ) (z C : ℝ),
        let w := AnalyticNumberTheory.AGP.tupleSieveWeight Finset.univ F L coeff
        let W := ((2 : ℝ) ^ (b * M) * C) ^ 2
        1 < z ∧ 0 < C ∧ (∀ d ∈ F, |coeff d| ≤ C) ∧ (∀ d ∈ F, ∀ i, Squarefree (d i)) ∧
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
  have hcount := AnalyticNumberTheory.AGP.five_count_of_rough_tuple_moments F L coeff T P
    (X := ξ * U / Real.log U ^ M) (by rwa [hk]) hz hC hcoeff hF hL hP
    (by simpa only [hk] using hm)
  have he (t : ℕ) : (Finset.univ.filter fun i : ↥block ↦ (L i t).Prime).card =
      (block.filter fun i ↦ (AnalyticNumberTheory.AGP.larsenForm D R c i t).Prime).card := by
    rw [← Finset.attach_eq_univ, Finset.card_filter, Finset.card_filter]
    exact Finset.sum_attach block (fun i ↦ if (AnalyticNumberTheory.AGP.larsenForm D R c i t).Prime
      then 1 else 0)
  simpa only [he] using hcount

end PseudoPrime.PrimeTest.MillerRabin.AGP
