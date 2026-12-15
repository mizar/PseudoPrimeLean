/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTest.MillerRabin.AGP.BoundedWitnessConstruction
import PseudoPrime.AnalyticNumberTheory.AGP.ExplicitNarrowTheta
public import PseudoPrime.AnalyticNumberTheory.AGP.LargeDivisorTheta

/-! # Uniform strong Miller–Rabin witness bounds in terms of square classes -/

public section

namespace PseudoPrime.PrimeTest.MillerRabin.AGP

/-- A raw progression family above the structural threshold supplies a witness for W.
Only base factors three modulo four, seed factors, and the singleton candidate are charged
before the square-class pigeonhole bound. -/
theorem witness_of_structural_supply {Y L k : ℕ} {W P : Finset ℕ} (hL : 2 < L)
    (hlam : 3 ≤ ArithmeticFunction.carmichael L) (hkL : k.Coprime L) (hW : ∀ b ∈ W, 0 < b)
    (hp : ∀ p ∈ P, Nat.Prime p ∧ p ≤ Y ∧ p % 4 = 3 ∧ ∃ d, d ∣ L ∧ p = d * k + 1)
    (hsize :
      AnalyticNumberTheory.AGP.threeModFourBaseFactorCount W + L.primeFactors.card + 1 +
          2 ^ squareClassRank W * (totientProductCap L - 1) <
        P.card) :
    ∃ n : ℕ,
      n ≤ Y ^ totientProductCap L ∧
        Nat.IsCarmichael n ∧ ∀ b ∈ W, PrimeTest.StrongMillerRabinPass n (b : ZMod n) := by
  let F := AnalyticNumberTheory.AGP.forbiddenWitnessPrimes L W 0
  let x := k * L + 1
  have hsub : P ∩ insert x F ⊆ insert x (F ∩ P) := by
    intro p h
    obtain ⟨hP, hf⟩ := Finset.mem_inter.mp h
    exact
      (Finset.mem_insert.mp hf).elim (fun e => Finset.mem_insert.mpr (Or.inl e))
        (fun hF => Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨hF, hP⟩))
  have he :=
    AnalyticNumberTheory.AGP.forbidden_three_mod_four_card L W P (fun p h => (hp p h).2.2.1)
  have hc := (Finset.card_le_card hsub).trans (Finset.card_insert_le x (F ∩ P))
  have hh := Finset.card_sdiff_add_card_inter P (insert x F)
  change (F ∩ P).card ≤ _ at he
  obtain ⟨n, V, _, _, _, hn, hV, hcar, hpass⟩ :=
    bounded_witness_of_square_rank_count (C := 0) hL hlam hkL hW hp
      (show 2 ^ squareClassRank W * (totientProductCap L - 1) < (P \ insert x F).card by
        linarith only [hh, hc, he, hsize])
  exact ⟨n, hn.trans hV, hcar, hpass⟩

/-- A Proposition 1.5 count for one coprime multiplier gives a structural witness.
All divisors of L may contribute primes to the counted set; the cutoff on divisor size
is needed only when establishing the lower bound for its cardinality. -/
theorem structural_witness_of_divisor_count {W : Finset ℕ} {L Y k : ℕ} (hL : 2 < L)
    (hm : 3 ≤ ArithmeticFunction.carmichael L) (hk : 0 < k) (hcop : k.Coprime L)
    (hW : ∀ b ∈ W, 0 < b)
    (hcount :
      AnalyticNumberTheory.AGP.threeModFourBaseFactorCount W + L.primeFactors.card + 1 +
          2 ^ squareClassRank W * (totientProductCap L - 1) <
        (L.divisors.filter fun d => (d * k + 1).Prime ∧ d * k + 1 ≤ Y ∧ (d * k + 1) % 4 = 3).card) :
    ∃ n : ℕ,
      n ≤ Y ^ totientProductCap L ∧
        Nat.IsCarmichael n ∧ ∀ b ∈ W, PrimeTest.StrongMillerRabinPass n (b : ZMod n) := by
  let S := L.divisors.filter fun d => (d * k + 1).Prime ∧ d * k + 1 ≤ Y ∧ (d * k + 1) % 4 = 3
  let f (d : ℕ) := d * k + 1
  have hi : Function.Injective f := fun _ _ he =>
    Nat.eq_of_mul_eq_mul_right hk (Nat.add_right_cancel he)
  apply witness_of_structural_supply (P := S.image f) hL hm hcop hW
  · intro p hp
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hdL, hp, hY, h₄⟩ := Finset.mem_filter.mp hd
    exact ⟨hp, hY, h₄, d, (Nat.mem_divisors.mp hdL).1, rfl⟩
  · simpa only [Finset.card_image_of_injective _ hi] using hcount

/-- A strict lower bound from Proposition 1.5 need only reach the structural budget.
The restricted divisors occur on the lower-bound side; the prime count on the other
side ranges over all divisors, as in the statement of the proposition. -/
theorem structural_witness_of_prop15 {W : Finset ℕ} {L Y : ℕ} {c₀ : ℝ} (hL : 2 < L)
    (hm : 3 ≤ ArithmeticFunction.carmichael L) (hW : ∀ b ∈ W, 0 < b)
    (hbudget :
      ((AnalyticNumberTheory.AGP.threeModFourBaseFactorCount W + L.primeFactors.card + 1 +
              2 ^ squareClassRank W * (totientProductCap L - 1) :
            ℕ) :
          ℝ) ≤
        AnalyticNumberTheory.AGP.reliableProp15Coefficient c₀ 4 Y *
          (AnalyticNumberTheory.AGP.restrictedDivisors L
              (AnalyticNumberTheory.AGP.reliableProp15DivisorCutoff Y)).card)
    (hsupply :
      ∃ k : ℕ,
        0 < k ∧
          k.Coprime L ∧
          AnalyticNumberTheory.AGP.reliableProp15Coefficient c₀ 4 Y *
              (AnalyticNumberTheory.AGP.restrictedDivisors L
                  (AnalyticNumberTheory.AGP.reliableProp15DivisorCutoff Y)).card <
            ((L.divisors.filter fun d =>
                  (d * k + 1).Prime ∧ d * k + 1 ≤ Y ∧ (d * k + 1) % 4 = 3).card :
              ℝ)) :
    ∃ n : ℕ,
      n ≤ Y ^ totientProductCap L ∧
        Nat.IsCarmichael n ∧ ∀ b ∈ W, PrimeTest.StrongMillerRabinPass n (b : ZMod n) := by
  obtain ⟨k, hk, hcop, hc⟩ := hsupply
  exact structural_witness_of_divisor_count hL hm hk hcop hW (Nat.cast_lt.mp (hbudget.trans_lt hc))

/-- The height parameter for a finite base set charges the square-class rank linearly
and the number of forbidden base factors logarithmically. -/
noncomputable def structuralHeight (C : ℝ) (W : Finset ℕ) : ℝ :=
  C + squareClassRank W + Real.log (AnalyticNumberTheory.AGP.threeModFourBaseFactorCount W + 2)

/-- An eventual raw progression supply independent of W gives a single additive height
constant for all positive base sets, with the same coefficient in the final size bound. -/
theorem uniform_witness_of_structural_supply (A : ℝ)
    (hs :
      ∀ᶠ H : ℝ in Filter.atTop,
        ∃ (Y L k : ℕ) (P : Finset ℕ),
          2 < L ∧
            3 ≤ ArithmeticFunction.carmichael L ∧
            k.Coprime L ∧
            (∀ p ∈ P, Nat.Prime p ∧ p ≤ Y ∧ p % 4 = 3 ∧ ∃ d, d ∣ L ∧ p = d * k + 1) ∧
            ⌊Real.exp H⌋₊ + L.primeFactors.card + 1 + 2 ^ ⌊H⌋₊ * (totientProductCap L - 1) <
              P.card ∧
            ((Y ^ totientProductCap L : ℕ) : ℝ) ≤ Real.exp (H ^ (A * Real.log (Real.log H)))) :
    ∃ C > Real.exp (Real.exp 1),
      ∀ W : Finset ℕ,
        (∀ b ∈ W, 0 < b) →
          ∃ n : ℕ,
            (n : ℝ) ≤
                Real.exp
                  ((structuralHeight C W) ^ (A * Real.log (Real.log (structuralHeight C W)))) ∧
              Nat.IsCarmichael n ∧ ∀ b ∈ W, PrimeTest.StrongMillerRabinPass n (b : ZMod n) := by
  obtain ⟨H₀, h₀⟩ := Filter.eventually_atTop.1 hs
  let C := max H₀ (Real.exp (Real.exp 1)) + 1
  have hC : Real.exp (Real.exp 1) < C := lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)
  refine ⟨C, hC, fun W hW => ?_⟩
  let ν := AnalyticNumberTheory.AGP.threeModFourBaseFactorCount W
  let H := structuralHeight C W
  have hν : 0 ≤ Real.log ((ν : ℝ) + 2) :=
    Real.log_nonneg (by linarith only [Nat.cast_nonneg (α := ℝ) ν])
  have hC₀ := (Real.exp_pos _).trans hC
  have hr₀ := Nat.cast_nonneg (α := ℝ) (squareClassRank W)
  have hr : (squareClassRank W : ℝ) ≤ H := by
    change _ ≤ C + _ + Real.log ((ν : ℝ) + 2)
    linarith only [hC₀, hν]
  have hl : Real.log ((ν : ℝ) + 2) ≤ H := by
    change _ ≤ C + _ + _
    linarith only [hC₀, hr₀]
  have hstart : H₀ ≤ H := by
    change H₀ ≤ max H₀ _ + 1 + _ + Real.log ((ν : ℝ) + 2)
    linarith only [le_max_left H₀ (Real.exp (Real.exp 1)), hr₀, hν]
  obtain ⟨Y, L, k, P, hL, hlam, hk, hp, hm, hY⟩ := h₀ H hstart
  have he := Real.exp_le_exp.mpr hl
  rw [Real.exp_log (by linarith only [Nat.cast_nonneg (α := ℝ) ν])] at he
  have hv : ν ≤ ⌊Real.exp H⌋₊ := Nat.le_floor (by linarith only [he])
  have ht :=
    Nat.mul_le_mul_right (totientProductCap L - 1)
      (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_floor hr))
  obtain ⟨n, hn, hc, hb⟩ :=
    witness_of_structural_supply hL hlam hk hW hp
      (show ν + _ + 1 + _ < P.card by linarith only [hm, hv, ht])
  exact ⟨n, (Nat.cast_le.mpr hn).trans hY, hc, hb⟩

/-- For a seed of exponent at least three, its totient segment cap is at most the floor
of the concentration quantity used by the two-stage prime supply. -/
theorem totientProductCap_le_concentration {L : ℕ} (hL : 0 < L)
    (hm : 3 ≤ ArithmeticFunction.carmichael L) :
    totientProductCap L ≤ ⌊(ArithmeticFunction.carmichael L : ℝ) * Real.log L⌋₊ := by
  let m := ArithmeticFunction.carmichael L
  have hmL : m ≤ L :=
    (Nat.le_of_dvd (Nat.totient_pos.mpr hL) (ArithmeticFunction.carmichael_dvd_totient L)).trans
      (Nat.totient_le L)
  have hcap := totientProductCap_le_of_bounds hL (Nat.le_refl m) (Nat.totient_le L) hmL
  have hm₀ : (0 : ℝ) < m := Nat.cast_pos.mpr ((by decide : 0 < 3).trans_le hm)
  have hlog : 1 ≤ Real.log (m : ℝ) :=
    (Real.le_log_iff_exp_le hm₀).mpr (Real.exp_one_lt_three.le.trans (by exact_mod_cast hm))
  apply hcap.trans (Nat.floor_mono (mul_le_mul_of_nonneg_left _ hm₀.le))
  rw [Real.log_div (Nat.cast_ne_zero.mpr hL.ne') hm₀.ne']
  linarith only [hlog]

/-- The raw candidate budget at rate three covers forbidden base factors, seed factors,
and the rank partition simultaneously when the seed concentration rate is at most 3/2. -/
theorem structural_budget_le_exp {H b : ℝ} {z s x : ℕ} (hs : 4 ≤ s) (hz : z ≤ s) (hH : H ≤ s)
    (hb : b ≤ 3 / 2) (hx : (x : ℝ) ≤ Real.exp s) :
    ((⌊Real.exp H⌋₊ + x + 1 + 2 ^ ⌊H⌋₊ * ⌊Real.exp (b * z)⌋₊ : ℕ) : ℝ) ≤
      Real.exp (3 * (s : ℝ)) := by
  have hs₀ := Nat.cast_nonneg (α := ℝ) s
  have hs₄ : (4 : ℝ) ≤ s := by exact_mod_cast hs
  have hf : ⌊H⌋₊ ≤ s := Nat.floor_le_of_le hH
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by
    simpa only [one_add_one_eq_two] using Real.add_one_le_exp (1 : ℝ)
  have hp := (pow_le_pow_left₀ (by norm_num only : (0 : ℝ) ≤ 2) htwo ⌊H⌋₊)
  rw [← Real.exp_natCast_mul, mul_one] at hp
  have hp' := hp.trans (Real.exp_le_exp.mpr (Nat.cast_le.mpr hf))
  have hbz :=
    (mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg z)).trans
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hz) (by norm_num only))
  have ht :=
    mul_le_mul hp' ((Nat.floor_le (Real.exp_pos _).le).trans (Real.exp_le_exp.mpr hbz))
      (Nat.cast_nonneg ⌊Real.exp (b * z)⌋₊) (Real.exp_pos _).le
  rw [← Real.exp_add] at ht
  let E := Real.exp ((s : ℝ) + 3 / 2 * s)
  have he : Real.exp s ≤ E := Real.exp_le_exp.mpr (by linarith only [hs₀])
  have h₁ : 1 ≤ E := (Real.one_le_exp hs₀).trans he
  have hν := ((Nat.floor_le (Real.exp_pos H).le).trans (Real.exp_le_exp.mpr hH)).trans he
  have hfinal : 4 * E ≤ Real.exp (3 * (s : ℝ)) := by
    have he₂ : (4 : ℝ) ≤ Real.exp 2 := by
      have hh := mul_le_mul htwo htwo (by norm_num only) (Real.exp_pos _).le
      rw [← Real.exp_add, one_add_one_eq_two] at hh
      linarith only [hh]
    have hh := mul_le_mul_of_nonneg_right he₂ (Real.exp_pos ((s : ℝ) + 3 / 2 * s)).le
    rw [← Real.exp_add] at hh
    exact hh.trans (Real.exp_le_exp.mpr (by linarith only [hs₄]))
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat]
  change _ ≤ Real.exp (3 * (s : ℝ))
  change _ ≤ E at ht
  linarith only [ht, hν, hx.trans he, h₁, hfinal]

/-- At the three-eighths GRH scale the raw prime family pays the structural threshold for
every height up to the seed size. Its actual segment cap satisfies the same concentration bound. -/
theorem structural_supply_at_GRH (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis)
    {z : ℕ} (hz : 5 ≤ z) (hl : 10000000000000000000 ≤ Real.log z) (H : ℝ) :
    let β : ℝ := 1 + (1 - 4999 / 10000) * ((3 / 8) / (4999 / 10000) + 1 / 100000)
    let s := ⌊Real.exp ((β / (52 / 25) + 1 / 40000) * (z / Real.log z))⌋₊
    let x := ⌊Real.exp ((3750 / 4999 + 1 / 100000) * (z : ℝ))⌋₊
    let Y := (⌈Real.sqrt (x : ℝ)⌉₊ ^ s) ^ 5
    H ≤ s →
      ∃ (L k : ℕ) (P : Finset ℕ),
        2 < L ∧
          3 ≤ ArithmeticFunction.carmichael L ∧
          k.Coprime L ∧
          (∀ p ∈ P, Nat.Prime p ∧ p ≤ Y ∧ p % 4 = 3 ∧ ∃ d, d ∣ L ∧ p = d * k + 1) ∧
          ⌊Real.exp H⌋₊ + L.primeFactors.card + 1 + 2 ^ ⌊H⌋₊ * (totientProductCap L - 1) < P.card ∧
          totientProductCap L ≤ ⌊Real.exp ((β + 1 / 300000) * (z : ℝ))⌋₊ := by
  intro β s x Y hH
  let b := β + 1 / 300000
  have hz₂ := (by decide : 2 ≤ 5).trans hz
  have hsq :=
    AnalyticNumberTheory.AGP.eighths_log_sq_at (Nat.zero_lt_two.trans_le hz₂)
      ((by norm_num only : (100000000 : ℝ) ≤ 10000000000000000000).trans hl)
  have hzs : z ≤ s :=
    AnalyticNumberTheory.AGP.floor_exp_scale_ge_at hz₂
      (hsq.trans (mul_le_mul_of_nonneg_right (by norm_num only [β]) (Nat.cast_nonneg z)))
  have hx : (x : ℝ) ≤ Real.exp s :=
    (Nat.floor_le (Real.exp_pos _).le).trans
      (Real.exp_le_exp.mpr
        ((mul_le_of_le_one_left (Nat.cast_nonneg z)
              (by norm_num only : (3750 / 4999 + 1 / 100000 : ℝ) ≤ 1)).trans
          (Nat.cast_le.mpr hzs)))
  have ht :=
    structural_budget_le_exp ((by decide : 4 ≤ 5).trans (hz.trans hzs)) hzs hH
      (show b ≤ 3 / 2 by norm_num only [b, β]) hx
  obtain ⟨L, hL, hm, hfac, hc, k, hk, P, hP, hp⟩ :=
    AnalyticNumberTheory.AGP.eighths_two_stage_at_GRH hg (by norm_num only : (0 : ℝ) ≤ 3) le_rfl hz
      hl _ 0 ht (by simpa only [Nat.cast_zero] using (Real.exp_pos _).le)
  have hsub : L.primeFactors ⊆ Finset.Icc 1 x := fun p h =>
    Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors h).pos, hfac p h⟩
  have hcard := Finset.card_le_card hsub
  rw [Nat.card_Icc, Nat.add_sub_cancel] at hcard
  have hcap :=
    (totientProductCap_le_concentration (Nat.zero_lt_of_lt hL) hm).trans (Nat.floor_mono hc)
  refine
    ⟨L, k, P, hL, hm, (AnalyticNumberTheory.AGP.mem_positiveCoprimeParameters.mp hk).2.2, ?_, ?_,
      hcap⟩
  · intro p h
    obtain ⟨h₁, h₂, h₃, d, hd, _, _, he⟩ := hp p h
    exact ⟨h₁, h₂, h₃, d, hd, he⟩
  · exact
      lt_of_le_of_lt
        (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_left hcard _) _)
          (Nat.mul_le_mul_left _ ((Nat.sub_le _ _).trans hcap)))
        hP

/-- A two-stage prime supply covering each fixed exponential budget pays the forbidden
prime and square-class losses at every height through the selection count. -/
private theorem structural_supply_of_two_stage {r a θ η ε : ℝ} (ha : 0 < a)
    (hprimes :
      ∀ B : ℝ,
        0 ≤ B →
          ∀ᶠ z : ℕ in Filter.atTop,
            let ρ := r / θ + η
            let x := ⌊Real.exp (ρ * (z : ℝ))⌋₊
            let s := ⌊Real.exp (a * (z / Real.log z))⌋₊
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
                    ∃ k ∈ AnalyticNumberTheory.AGP.positiveCoprimeParameters L (u ^ 3),
                      ∃ P : Finset ℕ,
                        T < P.card ∧
                          ∀ p ∈ P,
                            Nat.Prime p ∧
                              p ≤ u ^ 5 ∧
                              p % 4 = 3 ∧ ∃ d, d ∣ L ∧ q < d ∧ d ≤ u ^ 2 ∧ p = d * k + 1) :
    ∀ᶠ z : ℕ in Filter.atTop,
      let ρ := r / θ + η
      let b := 1 + (1 - θ) * ρ + ε
      let s := ⌊Real.exp (a * (z / Real.log z))⌋₊
      let x := ⌊Real.exp (ρ * (z : ℝ))⌋₊
      let Y := (⌈Real.sqrt (x : ℝ)⌉₊ ^ s) ^ 5
      ∀ H : ℝ,
        H ≤ s →
          ∃ (L k : ℕ) (P : Finset ℕ),
            2 < L ∧
              3 ≤ ArithmeticFunction.carmichael L ∧
              k.Coprime L ∧
              (∀ p ∈ P, Nat.Prime p ∧ p ≤ Y ∧ p % 4 = 3 ∧ ∃ d, d ∣ L ∧ p = d * k + 1) ∧
              ⌊Real.exp H⌋₊ + L.primeFactors.card + 1 + 2 ^ ⌊H⌋₊ * (totientProductCap L - 1) <
                P.card ∧
              totientProductCap L ≤ ⌊Real.exp (b * (z : ℝ))⌋₊ := by
  let ρ := r / θ + η
  let b := 1 + (1 - θ) * ρ + ε
  let m := ⌈max 1 (max ρ b)⌉₊
  have h₁ : (1 : ℝ) ≤ m := (le_max_left _ _).trans (Nat.le_ceil _)
  have hρ : ρ ≤ (m : ℝ) := ((le_max_left ρ b).trans (le_max_right 1 _)).trans (Nat.le_ceil _)
  have hb : b ≤ (m : ℝ) := ((le_max_right ρ b).trans (le_max_right 1 _)).trans (Nat.le_ceil _)
  filter_upwards [hprimes _
      (show 0 ≤ 3 * (m : ℝ) from mul_nonneg (by norm_num only) (Nat.cast_nonneg m)),
    AnalyticNumberTheory.AGP.eventually_floor_exp_scale_ge ha,
    Filter.eventually_ge_atTop (4 : ℕ)] with z hpr hzs hz
  intro ρ' b' s x Y H hH
  have hs : s ≤ m * s := Nat.le_mul_of_pos_left s (Nat.one_le_cast.mp h₁)
  have hz' := hzs.trans hs
  have hscale {c : ℝ} (hc : c ≤ m) : c * (z : ℝ) ≤ (m * s : ℕ) := by
    rw [Nat.cast_mul]
    exact mul_le_mul hc (Nat.cast_le.mpr hzs) (Nat.cast_nonneg z) (Nat.cast_nonneg m)
  have hx : (x : ℝ) ≤ Real.exp (m * s : ℕ) :=
    (Nat.floor_le (Real.exp_pos _).le).trans (Real.exp_le_exp.mpr (hscale hρ))
  have hbudget :=
    structural_budget_le_exp (hz.trans hz') (le_refl (m * s)) (hH.trans (Nat.cast_le.mpr hs))
      (by norm_num only : (1 : ℝ) ≤ 3 / 2) hx
  have hcap₀ : ⌊Real.exp (b * z)⌋₊ ≤ ⌊Real.exp (1 * (m * s : ℕ))⌋₊ :=
    Nat.floor_mono (Real.exp_le_exp.mpr (by simpa only [one_mul] using hscale hb))
  let T := ⌊Real.exp H⌋₊ + x + 1 + 2 ^ ⌊H⌋₊ * ⌊Real.exp (b * z)⌋₊
  have hT : (T : ℝ) ≤ Real.exp (3 * (m : ℝ) * s) := by
    rw [mul_assoc, ← Nat.cast_mul]
    exact (Nat.cast_le.mpr (Nat.add_le_add_left (Nat.mul_le_mul_left _ hcap₀) _)).trans hbudget
  obtain ⟨L, hL, hm, hfac, hc, k, hk, P, hP, hp⟩ :=
    hpr T 0 hT (by simpa only [Nat.cast_zero] using (Real.exp_pos _).le)
  have hsub : L.primeFactors ⊆ Finset.Icc 1 x := fun p h =>
    Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors h).pos, hfac p h⟩
  have hcard := Finset.card_le_card hsub
  rw [Nat.card_Icc, Nat.add_sub_cancel] at hcard
  have hcap :=
    (totientProductCap_le_concentration (Nat.zero_lt_of_lt hL) hm).trans (Nat.floor_mono hc)
  refine
    ⟨L, k, P, hL, hm, (AnalyticNumberTheory.AGP.mem_positiveCoprimeParameters.mp hk).2.2, ?_, ?_,
      hcap⟩
  · intro p h
    obtain ⟨h₁, h₂, h₃, d, hd, _, _, he⟩ := hp p h
    exact ⟨h₁, h₂, h₃, d, hd, he⟩
  · exact
      lt_of_le_of_lt
        (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_left hcard _) _)
          (Nat.mul_le_mul_left _ ((Nat.sub_le _ _).trans hcap)))
        hP

/-- At every positive rate below entropy the GRH two-stage family pays the structural
threshold for all heights up to the selection count. Its actual segment cap is bounded
by the concentration exponent with arbitrary positive slack. -/
theorem eventually_structural_supply_GRH
    (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) {r a θ η ε : ℝ} (hr : 0 < r)
    (hr₁ : r < 1) (ha : 0 < a) (he : a < AnalyticNumberTheory.AGP.seedEntropy r) (ht : 0 < θ)
    (ht' : θ < 1 / 2) (hη : 0 < η) (hε : 0 < ε) :
    ∀ᶠ z : ℕ in Filter.atTop,
      let ρ := r / θ + η
      let b := 1 + (1 - θ) * ρ + ε
      let s := ⌊Real.exp (a * (z / Real.log z))⌋₊
      let x := ⌊Real.exp (ρ * (z : ℝ))⌋₊
      let Y := (⌈Real.sqrt (x : ℝ)⌉₊ ^ s) ^ 5
      ∀ H : ℝ,
        H ≤ s →
          ∃ (L k : ℕ) (P : Finset ℕ),
            2 < L ∧
              3 ≤ ArithmeticFunction.carmichael L ∧
              k.Coprime L ∧
              (∀ p ∈ P, Nat.Prime p ∧ p ≤ Y ∧ p % 4 = 3 ∧ ∃ d, d ∣ L ∧ p = d * k + 1) ∧
              ⌊Real.exp H⌋₊ + L.primeFactors.card + 1 + 2 ^ ⌊H⌋₊ * (totientProductCap L - 1) <
                P.card ∧
              totientProductCap L ≤ ⌊Real.exp (b * (z : ℝ))⌋₊ := by
  exact
    structural_supply_of_two_stage ha fun _ hB =>
      AnalyticNumberTheory.AGP.eventually_two_stage_primes_GRH hg hr hr₁ ha he ht ht' hη hε hB

/-- Strict seed-count and size margins give a uniform structural witness bound by
rounding the seed scale and absorbing the rounded prime cutoff. -/
private theorem uniform_witness_of_seed_rates {r θ α η K A : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (ht : 0 < θ) (ht' : θ < 1) (hα : 0 < α) (hα' : α < 1) (hη : 0 < η)
    (hlow : 1 < α * AnalyticNumberTheory.AGP.seedEntropy r * K)
    (hhigh : (1 + (1 - θ) * (r / θ + η)) * K < A)
    (hsupply :
      ∀ a ε : ℝ,
        0 < a →
          a < AnalyticNumberTheory.AGP.seedEntropy r →
            0 < ε →
              ∀ᶠ z : ℕ in Filter.atTop,
                let ρ := r / θ + η
                let b := 1 + (1 - θ) * ρ + ε
                let s := ⌊Real.exp (a * (z / Real.log z))⌋₊
                let x := ⌊Real.exp (ρ * (z : ℝ))⌋₊
                let Y := (⌈Real.sqrt (x : ℝ)⌉₊ ^ s) ^ 5
                ∀ H : ℝ,
                  H ≤ s →
                    ∃ (L k : ℕ) (P : Finset ℕ),
                      2 < L ∧
                        3 ≤ ArithmeticFunction.carmichael L ∧
                        k.Coprime L ∧
                        (∀ p ∈ P, Nat.Prime p ∧ p ≤ Y ∧ p % 4 = 3 ∧ ∃ d, d ∣ L ∧ p = d * k + 1) ∧
                        ⌊Real.exp H⌋₊ + L.primeFactors.card + 1 +
                            2 ^ ⌊H⌋₊ * (totientProductCap L - 1) <
                          P.card ∧
                        totientProductCap L ≤ ⌊Real.exp (b * (z : ℝ))⌋₊) :
    ∃ C > Real.exp (Real.exp 1),
      ∀ W : Finset ℕ,
        (∀ b ∈ W, 0 < b) →
          ∃ n : ℕ,
            (n : ℝ) ≤
                Real.exp
                  ((structuralHeight C W) ^ (A * Real.log (Real.log (structuralHeight C W)))) ∧
              Nat.IsCarmichael n ∧ ∀ b ∈ W, PrimeTest.StrongMillerRabinPass n (b : ZMod n) := by
  apply uniform_witness_of_structural_supply
  let ρ := r / θ + η
  let β := 1 + (1 - θ) * ρ
  let b := α * AnalyticNumberTheory.AGP.seedEntropy r
  have hr₁ : r < 1 := hr.2.trans (by norm_num only)
  have he : 0 < AnalyticNumberTheory.AGP.seedEntropy r := by
    unfold AnalyticNumberTheory.AGP.seedEntropy
    exact
      neg_pos.mpr
        (add_neg (mul_neg_of_pos_of_neg hr.1 (Real.log_neg hr.1 hr₁))
          (mul_neg_of_pos_of_neg (sub_pos.mpr hr₁)
            (Real.log_neg (sub_pos.mpr hr₁) (sub_lt_self _ hr.1))))
  have hb : 0 < b := mul_pos hα he
  have hK := pos_of_mul_pos_right (zero_lt_one.trans hlow) hb.le
  obtain ⟨a, hba, ha⟩ := exists_between (mul_lt_of_lt_one_left he hα' : b < _)
  have hρ := add_pos (div_pos hr.1 ht) hη
  have hβ : 0 < β :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (by linarith only [ht']) hρ.le)
  obtain ⟨c, hβc, hc⟩ := exists_between ((lt_div_iff₀ hK).mpr hhigh : β < A / K)
  let ε := (c - β) / 2
  have hε : 0 < ε := half_pos (sub_pos.mpr hβc)
  have hw := hsupply a ε (hb.trans hba) ha hε
  have hscale := AnalyticNumberTheory.AGP.eventually_seed_sieve_subexp (b := a) hρ.le hε
  have hgap := AnalyticNumberTheory.AGP.eventually_floor_exp_scale_ge (sub_pos.mpr hba)
  obtain ⟨N, hN⟩ :=
    Filter.eventually_atTop.mp (hw.and (hscale.and (hgap.and (Filter.eventually_ge_atTop (2 : ℕ)))))
  have hround := rounded_seed_of_strict_margins hb (hβ.trans hβc) hlow ((lt_div_iff₀ hK).mp hc) N
  filter_upwards [Real.tendsto_log_atTop.eventually hround, Filter.eventually_ge_atTop (1 : ℝ)] with
    H hround hH
  let y := Real.log H
  let z := ⌈K * y * Real.log y⌉₊
  let w := (z : ℝ) / Real.log z
  let s := ⌊Real.exp (a * w)⌋₊
  let x := ⌊Real.exp (ρ * (z : ℝ))⌋₊
  let Y := (⌈Real.sqrt (x : ℝ)⌉₊ ^ s) ^ 5
  obtain ⟨hz, hl, hu⟩ := hround
  obtain ⟨hw, hY, hgap, hz₂⟩ := hN z hz
  have hp := zero_lt_one.trans_le hH
  have hbase : H ≤ Real.exp (b * w) := (Real.log_le_iff_le_exp hp).mp hl
  have htwo : (2 : ℝ) ≤ Real.exp ((a - b) * w) :=
    (Nat.cast_le.mpr (hz₂.trans hgap)).trans (Nat.floor_le (Real.exp_pos _).le)
  have hdouble := mul_le_mul hbase htwo (by norm_num only) (Real.exp_pos _).le
  rw [← Real.exp_add, show b * w + (a - b) * w = a * w by ring] at hdouble
  have hHs : H ≤ (s : ℝ) := by
    dsimp only [s]
    linarith only [hdouble, hH, Nat.lt_floor_add_one (Real.exp (a * w))]
  obtain ⟨L, k, P, hL, hm, hk, hpP, hcard, hcap⟩ := hw H hHs
  refine ⟨Y, L, k, P, hL, hm, hk, hpP, hcard, ?_⟩
  have hcap' := (Nat.cast_le.mpr hcap).trans (Nat.floor_le (Real.exp_pos _).le)
  have hprod := mul_le_mul hcap' hY (Real.log_natCast_nonneg _) (Real.exp_pos _).le
  rw [← Real.exp_add] at hprod
  rw [Nat.cast_pow, Real.rpow_def_of_pos hp]
  by_cases hzero : Y = 0
  · rw [hzero, Nat.cast_zero]
    exact
      (pow_le_one₀ (by norm_num only) (by norm_num only)).trans
        (Real.one_le_exp (Real.exp_pos _).le)
  · apply (Real.log_le_iff_le_exp (pow_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hzero)) _)).mp
    rw [Real.log_pow]
    apply hprod.trans (Real.exp_le_exp.mpr ?_)
    change (β + ε) * z + ε * z ≤ y * (A * Real.log y)
    change c * (z : ℝ) < A * (y * Real.log y) at hu
    dsimp only [ε]
    linarith only [hu]

/-- Every coefficient above the golden-ratio threshold bounds witnesses for arbitrary
finite positive base sets under GRH, with one height constant per coefficient. -/
theorem uniform_witness_above_golden_GRH
    (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) {A : ℝ}
    (hA : 1 / Real.log Real.goldenRatio < A) :
    ∃ C > Real.exp (Real.exp 1),
      ∀ W : Finset ℕ,
        (∀ b ∈ W, 0 < b) →
          ∃ n : ℕ,
            (n : ℝ) ≤
                Real.exp
                  ((structuralHeight C W) ^ (A * Real.log (Real.log (structuralHeight C W)))) ∧
              Nat.IsCarmichael n ∧ ∀ b ∈ W, PrimeTest.StrongMillerRabinPass n (b : ZMod n) := by
  obtain ⟨r, hr, θ, α, η, K, ht, ht', hα, hα', hη, hlow, hhigh⟩ :=
    AnalyticNumberTheory.AGP.exists_grh_seed_parameters hA
  exact
    uniform_witness_of_seed_rates hr ht (ht'.trans (by norm_num only)) hα hα' hη hlow hhigh
      fun _ _ ha he hε =>
      eventually_structural_supply_GRH hg hr.1 (hr.2.trans (by norm_num only)) ha he ht ht' hη hε

/-- Above the unconditional variational threshold one can choose a seed scale and a
distribution exponent below 5/12 at which the two divisor theta estimates suffice
for the target coefficient, uniformly over all finite positive base sets. -/
theorem uniform_witness_of_entropy_theta {A : ℝ}
    (hA :
      sInf
          ((fun r : ℝ => (1 + 7 / 5 * r) / AnalyticNumberTheory.AGP.seedEntropy r) ''
            Set.Ioo 0 (1 / 2)) <
        A) :
    ∃ ρ θ : ℝ,
      0 < ρ ∧
        0 < θ ∧
        θ < 5 / 12 ∧
        ∀ D₁ D₂ : ℕ,
          (∀ᶠ z : ℕ in Filter.atTop, AnalyticNumberTheory.AGP.SmoothPrimorialTheta ρ θ D₁ z) →
            (∀ᶠ u : ℕ in Filter.atTop, AnalyticNumberTheory.AGP.SeedDivisorTheta u D₂) →
            ∃ C > Real.exp (Real.exp 1),
              ∀ W : Finset ℕ,
                (∀ b ∈ W, 0 < b) →
                  ∃ n : ℕ,
                    (n : ℝ) ≤
                        Real.exp
                          ((structuralHeight C W) ^
                            (A * Real.log (Real.log (structuralHeight C W)))) ∧
                      Nat.IsCarmichael n ∧
                      ∀ b ∈ W, PrimeTest.StrongMillerRabinPass n (b : ZMod n) := by
  obtain ⟨r, hr, θ, α, η, K, ht, ht', hα, hα', hη, hl, hu⟩ :=
    AnalyticNumberTheory.AGP.exists_unconditional_seed_parameters hA
  refine ⟨r / θ + η, θ, add_pos (div_pos hr.1 ht) hη, ht, ht', fun D₁ D₂ hf hs => ?_⟩
  have ht₁ : θ < 1 := ht'.trans (by norm_num only)
  apply uniform_witness_of_seed_rates hr ht ht₁ hα hα' hη hl hu
  intro a ε ha he hε
  exact
    structural_supply_of_two_stage ha fun _ _ =>
      AnalyticNumberTheory.AGP.eventually_exceptional_two_stage hr.1 (hr.2.trans (by norm_num only))
        ha he ht ht₁ hη hε hf hs

/-- Under Dirichlet GRH a single structural height constant gives coefficient 2.08 for
every finite set of positive bases. The rounded seed supplies the rank partition and
the forbidden factors at the same height as the final size estimate. -/
theorem uniform_structural_witness_GRH
    (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) :
    ∃ C > Real.exp (Real.exp 1),
      ∀ W : Finset ℕ,
        (∀ b ∈ W, 0 < b) →
          ∃ n : ℕ,
            (n : ℝ) ≤
                Real.exp
                  ((structuralHeight C W) ^
                    ((52 / 25) * Real.log (Real.log (structuralHeight C W)))) ∧
              Nat.IsCarmichael n ∧ ∀ b ∈ W, PrimeTest.StrongMillerRabinPass n (b : ZMod n) := by
  apply uniform_witness_of_structural_supply
  have hlog := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  filter_upwards [hlog.eventually_ge_atTop (10000000000000000000 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (1000000 : ℝ),
    Filter.eventually_gt_atTop (0 : ℝ)] with H hl hlarge hH
  let t := Real.log H
  let y := t + 1
  let β : ℝ := 1 + (1 - 4999 / 10000) * ((3 / 8) / (4999 / 10000) + 1 / 100000)
  let K := (β / (52 / 25) + 1 / 80000)⁻¹
  let K' := (β / (52 / 25) + 1 / 160000)⁻¹
  let z := ⌈K * y * Real.log y⌉₊
  change 1000000 ≤ t at hlarge
  change 10000000000000000000 ≤ Real.log t at hl
  have ht : 0 < t := by linarith only [hlarge]
  have hty : t ≤ y := le_add_of_nonneg_right zero_le_one
  have hly := hl.trans (Real.log_le_log ht hty)
  obtain ⟨hz, hs, hu⟩ :=
    rounded_witness_208_at (y := y) 5
      (max_le ((by norm_num only : ((5 : ℕ) : ℝ) ≤ 1000000).trans (hlarge.trans hty))
        (hlarge.trans hty))
      ((by norm_num only : (10 : ℝ) ^ 12 ≤ 10000000000000000000).trans hly)
  have hzy : y ≤ (z : ℝ) :=
    (Nat.le_ceil _ : K * y * Real.log y ≤ (z : ℝ)).trans'
      (le_trans (le_mul_of_one_le_left (ht.le.trans hty) (by norm_num only [K, β]))
        (le_mul_of_one_le_right (mul_nonneg (by norm_num only [K, β]) (ht.le.trans hty))
          (by linarith only [hly])))
  have hzlog := hly.trans (Real.log_le_log (ht.trans_le hty) hzy)
  let s := ⌊Real.exp ((β / (52 / 25) + 1 / 40000) * (z / Real.log z))⌋₊
  let x := ⌊Real.exp ((3750 / 4999 + 1 / 100000) * (z : ℝ))⌋₊
  let Y := (⌈Real.sqrt (x : ℝ)⌉₊ ^ s) ^ 5
  have hs' := Real.exp_le_exp.mpr hs
  rw [show y = Real.log H + 1 from rfl, Real.exp_add, Real.exp_log hH] at hs'
  change H * Real.exp 1 ≤ Real.exp ((β / (52 / 25) + 1 / 40000) * (z / Real.log z)) at hs'
  have hh₁ : 1 ≤ H := Real.one_le_exp ht.le |>.trans_eq (Real.exp_log hH)
  have hdouble : 2 ≤ Real.exp 1 := by simpa only [one_add_one_eq_two] using Real.add_one_le_exp 1
  have hf := Nat.lt_floor_add_one (Real.exp ((β / (52 / 25) + 1 / 40000) * (z / Real.log z)))
  have hHs : H ≤ s := by
    change _ ≤ (⌊_⌋₊ : ℝ)
    linarith only [hs', hf, mul_le_mul_of_nonneg_left hdouble hH.le, hh₁]
  obtain ⟨L, k, P, hL, hm, hk, hp, hcard, hcap⟩ := structural_supply_at_GRH hg hz hzlog H hHs
  refine ⟨Y, L, k, P, hL, hm, hk, hp, hcard, ?_⟩
  have hY :=
    AnalyticNumberTheory.AGP.eighths_sieve_subexp_208 hz
      ((by norm_num only : (1000000 : ℝ) ≤ 10000000000000000000).trans hzlog)
  change Real.log (Y : ℝ) ≤ _ at hY
  have hcap' := (Nat.cast_le.mpr hcap).trans (Nat.floor_le (Real.exp_pos _).le)
  have hprod := mul_le_mul hcap' hY (Real.log_natCast_nonneg _) (Real.exp_pos _).le
  rw [← Real.exp_add] at hprod
  let d : ℝ := 1000001 / 1000000
  have hd : y ≤ d * t := by
    dsimp only [y, d]; linarith only [hlarge]
  have hlogd : Real.log d ≤ 1 :=
    (Real.log_le_sub_one_of_pos (by norm_num only [d])).trans (by norm_num only [d])
  have hdy : Real.log y ≤ d * Real.log t := by
    have h := Real.log_le_log (ht.trans_le hty) hd
    rw [Real.log_mul (by norm_num only [d]) ht.ne'] at h
    dsimp only [d]
    linarith only [hl, h, hlogd]
  change (z : ℝ) ≤ K' * y * Real.log y at hu
  have hbudget :=
    mul_le_mul hd hdy (by linarith only [hly]) (mul_nonneg (by norm_num only [d]) ht.le)
  have hc : (β + 2 / 300000) * K' * d ^ 2 ≤ 52 / 25 := by norm_num only [β, K', d]
  have hz' : (β + 2 / 300000) * z ≤ (52 / 25) * (t * Real.log t) := by
    calc
      _ ≤ (β + 2 / 300000) * (K' * y * Real.log y) :=
        mul_le_mul_of_nonneg_left hu (by norm_num only [β])
      _ = ((β + 2 / 300000) * K') * (y * Real.log y) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hbudget (by norm_num only [β, K'])
      _ = ((β + 2 / 300000) * K' * d ^ 2) * (t * Real.log t) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hc (mul_nonneg ht.le (by linarith only [hl]))
  rw [Nat.cast_pow, Real.rpow_def_of_pos hH]
  by_cases hzero : Y = 0
  · rw [hzero, Nat.cast_zero]
    exact
      (pow_le_one₀ (by norm_num only) (by norm_num only)).trans
        (Real.one_le_exp (Real.exp_pos _).le)
  · apply (Real.log_le_iff_le_exp (pow_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hzero)) _)).mp
    rw [Real.log_pow]
    exact
      hprod.trans
        (Real.exp_le_exp.mpr
          (by
            change (β + 1 / 300000) * z + 1 / 300000 * z ≤ t * (52 / 25 * Real.log t)
            linarith only [hz']))

/-- The two divisor-theta estimates at the one-third scale supply the structural
candidate count and the cap bound for all heights up to the selected seed size. -/
theorem eventually_structural_supply_third (D : ℕ)
    (hfirst : ∀ᶠ z : ℕ in Filter.atTop, AnalyticNumberTheory.AGP.PrimorialDivisorTheta z)
    (hsecond : ∀ᶠ u : ℕ in Filter.atTop, AnalyticNumberTheory.AGP.SeedDivisorTheta u D) :
    ∀ᶠ z : ℕ in Filter.atTop,
      let β : ℝ := 1 + (1 - 83 / 200) * ((1 / 3) / (83 / 200) + 1 / 100000)
      let s := ⌊Real.exp ((β / (231 / 100) + 1 / 80000) * (z / Real.log z))⌋₊
      let x := ⌊Real.exp ((200 / 249 + 1 / 100000) * (z : ℝ))⌋₊
      let Y := (⌈Real.sqrt (x : ℝ)⌉₊ ^ s) ^ 5
      ∀ H : ℝ,
        H ≤ s →
          ∃ (L k : ℕ) (P : Finset ℕ),
            2 < L ∧
              3 ≤ ArithmeticFunction.carmichael L ∧
              k.Coprime L ∧
              (∀ p ∈ P, Nat.Prime p ∧ p ≤ Y ∧ p % 4 = 3 ∧ ∃ d, d ∣ L ∧ p = d * k + 1) ∧
              ⌊Real.exp H⌋₊ + L.primeFactors.card + 1 + 2 ^ ⌊H⌋₊ * (totientProductCap L - 1) <
                P.card ∧
              totientProductCap L ≤ ⌊Real.exp ((β + 1 / 3000000) * (z : ℝ))⌋₊ := by
  let β₀ : ℝ := 1 + (1 - 83 / 200) * ((1 / 3) / (83 / 200) + 1 / 100000)
  have hraw :=
    AnalyticNumberTheory.AGP.eventually_third_two_stage_primes
      (by norm_num only : (0 : ℝ) < 1 / 3000000) (by norm_num only : (0 : ℝ) ≤ 3) D hfirst hsecond
  filter_upwards [hraw, Filter.eventually_ge_atTop (4 : ℕ),
    AnalyticNumberTheory.AGP.eventually_floor_exp_scale_ge (b := β₀ / (231 / 100) + 1 / 80000)
      (by norm_num only [β₀])] with
    z hraw hz hzs
  intro β s x Y H hH
  let b := β + 1 / 3000000
  have hx : (x : ℝ) ≤ Real.exp s :=
    (Nat.floor_le (Real.exp_pos _).le).trans
      (Real.exp_le_exp.mpr
        ((mul_le_of_le_one_left (Nat.cast_nonneg z)
              (by norm_num only : (200 / 249 + 1 / 100000 : ℝ) ≤ 1)).trans
          (Nat.cast_le.mpr hzs)))
  have ht :=
    structural_budget_le_exp (hz.trans hzs) hzs hH (show b ≤ 3 / 2 by norm_num only [b, β]) hx
  obtain ⟨L, hL, hm, hfac, hc, k, hk, P, hP, hp⟩ :=
    hraw _ 0 ht (by simpa only [Nat.cast_zero] using (Real.exp_pos _).le)
  have hsub : L.primeFactors ⊆ Finset.Icc 1 x := fun p h =>
    Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors h).pos, hfac p h⟩
  have hcard := Finset.card_le_card hsub
  rw [Nat.card_Icc, Nat.add_sub_cancel] at hcard
  have hcap :=
    (totientProductCap_le_concentration (Nat.zero_lt_of_lt hL) hm).trans (Nat.floor_mono hc)
  refine
    ⟨L, k, P, hL, hm, (AnalyticNumberTheory.AGP.mem_positiveCoprimeParameters.mp hk).2.2, ?_, ?_,
      hcap⟩
  · intro p h
    obtain ⟨h₁, h₂, h₃, d, hd, _, _, he⟩ := hp p h
    exact ⟨h₁, h₂, h₃, d, hd, he⟩
  · exact
      lt_of_le_of_lt
        (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_left hcard _) _)
          (Nat.mul_le_mul_left _ ((Nat.sub_le _ _).trans hcap)))
        hP

/-- The two divisor-theta estimates imply the coefficient 2.31 bound uniformly over positive
base sets, using only their rank and the number of forbidden primes three modulo four. -/
theorem uniform_structural_witness_231 (D : ℕ)
    (hfirst : ∀ᶠ z : ℕ in Filter.atTop, AnalyticNumberTheory.AGP.PrimorialDivisorTheta z)
    (hsecond : ∀ᶠ u : ℕ in Filter.atTop, AnalyticNumberTheory.AGP.SeedDivisorTheta u D) :
    ∃ C > Real.exp (Real.exp 1),
      ∀ W : Finset ℕ,
        (∀ b ∈ W, 0 < b) →
          ∃ n : ℕ,
            (n : ℝ) ≤
                Real.exp
                  ((structuralHeight C W) ^
                    ((231 / 100) * Real.log (Real.log (structuralHeight C W)))) ∧
              Nat.IsCarmichael n ∧ ∀ b ∈ W, PrimeTest.StrongMillerRabinPass n (b : ZMod n) := by
  apply uniform_witness_of_structural_supply
  let β : ℝ := 1 + (1 - 83 / 200) * ((1 / 3) / (83 / 200) + 1 / 100000)
  let K := (β / (231 / 100) + 1 / 160000)⁻¹
  let K' := (β / (231 / 100) + 1 / 320000)⁻¹
  obtain ⟨N, hN⟩ :=
    Filter.eventually_atTop.mp
      ((eventually_structural_supply_third D hfirst hsecond).and
        (AnalyticNumberTheory.AGP.eventually_third_sieve_subexp
          (by norm_num only : (0 : ℝ) < 1 / 3000000)))
  have hround :=
    eventually_rounded_witness_scale (b := β / (231 / 100) + 1 / 80000) (K := K) (K' := K')
      (by norm_num only [K, β]) (by norm_num only [K, β]) (by norm_num only [K, K', β]) N
  have hyinf : Filter.Tendsto (fun H : ℝ => Real.log H + 1) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.atTop_add tendsto_const_nhds
  have hlog := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  filter_upwards [hlog.eventually_ge_atTop (10000000000000000000 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (1000000 : ℝ), Filter.eventually_gt_atTop (0 : ℝ),
    hyinf.eventually hround] with H hl hlarge hH hroundH
  let t := Real.log H
  let y := t + 1
  let z := ⌈K * y * Real.log y⌉₊
  change 1000000 ≤ t at hlarge
  change 10000000000000000000 ≤ Real.log t at hl
  have ht : 0 < t := by linarith only [hlarge]
  have hty : t ≤ y := le_add_of_nonneg_right zero_le_one
  have hly := hl.trans (Real.log_le_log ht hty)
  obtain ⟨hz, hs, hu⟩ := hroundH
  let s := ⌊Real.exp ((β / (231 / 100) + 1 / 80000) * (z / Real.log z))⌋₊
  let x := ⌊Real.exp ((200 / 249 + 1 / 100000) * (z : ℝ))⌋₊
  let Y := (⌈Real.sqrt (x : ℝ)⌉₊ ^ s) ^ 5
  have hs' := Real.exp_le_exp.mpr hs
  rw [Real.exp_add, Real.exp_log hH] at hs'
  change H * Real.exp 1 ≤ Real.exp ((β / (231 / 100) + 1 / 80000) * (z / Real.log z)) at hs'
  have hh₁ : 1 ≤ H := Real.one_le_exp ht.le |>.trans_eq (Real.exp_log hH)
  have hdouble : 2 ≤ Real.exp 1 := by simpa only [one_add_one_eq_two] using Real.add_one_le_exp 1
  have hf := Nat.lt_floor_add_one (Real.exp ((β / (231 / 100) + 1 / 80000) * (z / Real.log z)))
  have hHs : H ≤ s := by
    change _ ≤ (⌊_⌋₊ : ℝ)
    linarith only [hs', hf, mul_le_mul_of_nonneg_left hdouble hH.le, hh₁]
  obtain ⟨L, k, P, hL, hm, hk, hp, hcard, hcap⟩ := (hN z hz).1 H hHs
  refine ⟨Y, L, k, P, hL, hm, hk, hp, hcard, ?_⟩
  have hY := (hN z hz).2
  change Real.log (Y : ℝ) ≤ _ at hY
  have hcap' := (Nat.cast_le.mpr hcap).trans (Nat.floor_le (Real.exp_pos _).le)
  have hprod := mul_le_mul hcap' hY (Real.log_natCast_nonneg _) (Real.exp_pos _).le
  rw [← Real.exp_add] at hprod
  let d : ℝ := 1000001 / 1000000
  have hd : y ≤ d * t := by
    dsimp only [y, d]; linarith only [hlarge]
  have hlogd : Real.log d ≤ 1 :=
    (Real.log_le_sub_one_of_pos (by norm_num only [d])).trans (by norm_num only [d])
  have hdy : Real.log y ≤ d * Real.log t := by
    have h := Real.log_le_log (ht.trans_le hty) hd
    rw [Real.log_mul (by norm_num only [d]) ht.ne'] at h
    dsimp only [d]
    linarith only [hl, h, hlogd]
  change (z : ℝ) ≤ K' * y * Real.log y at hu
  have hbudget :=
    mul_le_mul hd hdy (by linarith only [hly]) (mul_nonneg (by norm_num only [d]) ht.le)
  have hc : (β + 2 / 3000000) * K' * d ^ 2 ≤ 231 / 100 := by norm_num only [β, K', d]
  have hz' : (β + 2 / 3000000) * z ≤ (231 / 100) * (t * Real.log t) := by
    calc
      _ ≤ (β + 2 / 3000000) * (K' * y * Real.log y) :=
        mul_le_mul_of_nonneg_left hu (by norm_num only [β])
      _ = ((β + 2 / 3000000) * K') * (y * Real.log y) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hbudget (by norm_num only [β, K'])
      _ = ((β + 2 / 3000000) * K' * d ^ 2) * (t * Real.log t) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hc (mul_nonneg ht.le (by linarith only [hl]))
  rw [Nat.cast_pow, Real.rpow_def_of_pos hH]
  by_cases hzero : Y = 0
  · rw [hzero, Nat.cast_zero]
    exact
      (pow_le_one₀ (by norm_num only) (by norm_num only)).trans
        (Real.one_le_exp (Real.exp_pos _).le)
  · apply (Real.log_le_iff_le_exp (pow_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hzero)) _)).mp
    rw [Real.log_pow]
    exact
      hprod.trans
        (Real.exp_le_exp.mpr
          (by
            change (β + 1 / 3000000) * z + 1 / 3000000 * z ≤ t * (231 / 100 * Real.log t)
            linarith only [hz']))

/-- Level-wise log-free density at the stated exponent supplies both divisor estimates
and hence the coefficient 2.31 uniformly for arbitrary positive base sets. -/
theorem uniform_structural_witness_of_density {c : ℝ} (hc : 0 ≤ c)
    (hdensity : AnalyticNumberTheory.AGP.LevelDensity231 c) :
    ∃ C > Real.exp (Real.exp 1),
      ∀ W : Finset ℕ,
        (∀ b ∈ W, 0 < b) →
          ∃ n : ℕ,
            (n : ℝ) ≤
                Real.exp
                  ((structuralHeight C W) ^
                    ((231 / 100) * Real.log (Real.log (structuralHeight C W)))) ∧
              Nat.IsCarmichael n ∧ ∀ b ∈ W, PrimeTest.StrongMillerRabinPass n (b : ZMod n) := by
  obtain ⟨D, hwindow⟩ := AnalyticNumberTheory.AGP.eventually_theta_window_231 hc hdensity
  obtain ⟨hfirst, hsecond⟩ := divisor_estimates_of_theta_window D hwindow
  exact uniform_structural_witness_231 D hfirst hsecond

/-- An eventual residual zero-weight estimate at exceptional height one implies coefficient
2.31 for every positive base set. The denominator D leaves room for the discarded rectangles. -/
theorem uniform_structural_witness_of_log_height {τ β b D γ δ : ℝ} (hlo : 73 / 125 ≤ τ)
    (hτ : τ < 117 / 200) (hβ : β < 11829397 / 20000000) (hb : 0 < b)
    (hr :
      ∀ᶠ X : ℝ in Filter.atTop, AnalyticNumberTheory.AGP.LogHeightRemainderWindow τ β b 1 X D γ δ)
    (hD : 5760 < D := by norm_num only) (hγ : γ < 11833547 / 20000000 := by norm_num only)
    (hδ : 0 < δ := by norm_num only) :
    ∃ C > Real.exp (Real.exp 1),
      ∀ W : Finset ℕ,
        (∀ b ∈ W, 0 < b) →
          ∃ n : ℕ,
            (n : ℝ) ≤
                Real.exp
                  ((structuralHeight C W) ^
                    ((231 / 100) * Real.log (Real.log (structuralHeight C W)))) ∧
              Nat.IsCarmichael n ∧ ∀ b ∈ W, PrimeTest.StrongMillerRabinPass n (b : ZMod n) := by
  have h₁ : ∀ᶠ X : ℝ in Filter.atTop, AnalyticNumberTheory.AGP.DivisorRemainderWindow τ β b 1 X :=
    hr.mp
      (AnalyticNumberTheory.AGP.divisor_window_of_log_height hlo (by linarith only [hτ]) 1 D hD γ hγ
        δ hδ)
  obtain ⟨H, B, hH, hw⟩ := AnalyticNumberTheory.AGP.theta_window_of_divisor_remainder hlo hτ hβ hb
  have hall := (AnalyticNumberTheory.AGP.divisor_remainder_all_heights_iff hb.le).mpr h₁
  obtain ⟨hfirst, hsecond⟩ := divisor_estimates_of_theta_window B ((hall H hH).mp hw)
  exact uniform_structural_witness_231 B hfirst hsecond

/-- Distribution on moduli above a fixed cutoff suffices for the uniform structural
witness bound. The unconditional polynomial estimate covers all smaller levels. -/
theorem uniform_witness_of_large_moduli (N B : ℕ)
    (hw :
      ∀ᶠ X : ℝ in Filter.atTop,
        ∃ E : Finset ℕ,
          E.card ≤ B ∧
            (∀ e ∈ E, 1 < e ∧ ¬e ∣ 4) ∧
            ∀ x : ℝ,
              X ^ (1 - 83 / 200 : ℝ) ≤ x →
                x ≤ X →
                ∀ q a : ℕ,
                  N < q →
                    (q : ℝ) * X ^ (1 - 83 / 200 : ℝ) ≤ x →
                    (∀ e ∈ E, ¬e ∣ q) →
                    a.Coprime q →
                    x / (2 * (q.totient : ℝ)) ≤
                      AnalyticNumberTheory.AGP.thetaInProgressionReal x q a) :
    ∃ C > Real.exp (Real.exp 1),
      ∀ W : Finset ℕ,
        (∀ b ∈ W, 0 < b) →
          ∃ n : ℕ,
            (n : ℝ) ≤
                Real.exp
                  ((structuralHeight C W) ^
                    ((231 / 100) * Real.log (Real.log (structuralHeight C W)))) ∧
              Nat.IsCarmichael n ∧ ∀ b ∈ W, PrimeTest.StrongMillerRabinPass n (b : ZMod n) := by
  obtain ⟨D, hd⟩ := AnalyticNumberTheory.AGP.theta_window_of_large_moduli N B hw
  obtain ⟨hf, hs⟩ := divisor_estimates_of_theta_window D hd
  exact uniform_structural_witness_231 D hf hs

/-- For a fixed positive exponent c, distribution on the remaining moduli above X^c
suffices for the coefficient 2.31 bound over all positive base sets. -/
theorem uniform_witness_above_power :
    ∃ c : ℝ,
      0 < c ∧
        ∀ B : ℕ,
          (∀ᶠ X : ℝ in Filter.atTop,
              ∃ E : Finset ℕ,
                E.card ≤ B ∧
                  (∀ e ∈ E, 1 < e ∧ ¬e ∣ 4) ∧
                  ∀ x : ℝ,
                    X ^ (1 - 83 / 200 : ℝ) ≤ x →
                      x ≤ X →
                      ∀ q a : ℕ,
                        X ^ c < (q : ℝ) →
                          (q : ℝ) * X ^ (1 - 83 / 200 : ℝ) ≤ x →
                          (∀ e ∈ E, ¬e ∣ q) →
                          a.Coprime q →
                          x / (2 * (q.totient : ℝ)) ≤
                            AnalyticNumberTheory.AGP.thetaInProgressionReal x q a) →
            ∃ C > Real.exp (Real.exp 1),
              ∀ W : Finset ℕ,
                (∀ b ∈ W, 0 < b) →
                  ∃ n : ℕ,
                    (n : ℝ) ≤
                        Real.exp
                          ((structuralHeight C W) ^
                            ((231 / 100) * Real.log (Real.log (structuralHeight C W)))) ∧
                      Nat.IsCarmichael n ∧
                      ∀ b ∈ W, PrimeTest.StrongMillerRabinPass n (b : ZMod n) := by
  obtain ⟨c, hc, h⟩ := AnalyticNumberTheory.AGP.theta_window_above_power
  refine ⟨c, hc, fun B hw => ?_⟩
  obtain ⟨D, hd⟩ := h B hw
  obtain ⟨hf, hs⟩ := divisor_estimates_of_theta_window D hd
  exact uniform_structural_witness_231 D hf hs

/-- The two specific large-modulus progression estimates suffice for the structural
coefficient 2.31; small moduli are supplied unconditionally at both stages. -/
theorem uniform_witness_of_large_divisor_theta :
    ∃ c : ℝ,
      0 < c ∧
        ∀ B : ℕ,
          AnalyticNumberTheory.AGP.LargePrimorialTheta c B →
            AnalyticNumberTheory.AGP.LargeSeedTheta c B →
            ∃ C > Real.exp (Real.exp 1),
              ∀ W : Finset ℕ,
                (∀ b ∈ W, 0 < b) →
                  ∃ n : ℕ,
                    (n : ℝ) ≤
                        Real.exp
                          ((structuralHeight C W) ^
                            ((231 / 100) * Real.log (Real.log (structuralHeight C W)))) ∧
                      Nat.IsCarmichael n ∧
                      ∀ b ∈ W, PrimeTest.StrongMillerRabinPass n (b : ZMod n) := by
  obtain ⟨c, hc, hd⟩ := AnalyticNumberTheory.AGP.divisor_estimates_above_power
  refine ⟨c, hc, fun B hf hs => ?_⟩
  obtain ⟨D, hfirst, hsecond⟩ := hd B hf hs
  exact uniform_structural_witness_231 D hfirst hsecond

/-- Good first-stage divisors of the primorial supply a squarefree seed whose actual
totient product cap has rate at most 1 + (1 - α)ρ plus arbitrary positive slack.
The seed factors lie in the interval needed by the mixed witness construction. -/
theorem eventually_capped_seed_of_good_theta {a c ρ α ε : ℝ} (ha : 0 < a) (hac : a < c) (hρ : 0 < ρ)
    (hα : α < 1) (hε : 0 < ε) :
    ∀ᶠ z : ℕ in Filter.atTop,
      let X := Real.exp (ρ * (z : ℝ))
      let u := X ^ (1 - α)
      let v := (z : ℝ) / Real.log z
      let s := ⌊Real.exp (a * v)⌋₊
      let N := (NumberTheory.PrimeProducts.primeSetLE z).prod id
      ∀ G : Finset ℕ,
        Real.exp (c * v) ≤ G.card →
          (∀ d ∈ G, d ∣ N ∧ (d : ℝ) ≤ X ^ α) →
          (∀ d ∈ G, u / 2 ≤ AnalyticNumberTheory.AGP.thetaInProgressionReal ((d : ℝ) * u) d 1) →
          ∃ L : ℕ,
            Squarefree L ∧
              L.primeFactors.card = s ∧
              (∀ p ∈ L.primeFactors, 60 * s < p ∧ p ≤ ⌊X⌋₊) ∧
              (totientProductCap L : ℝ) ≤ Real.exp ((1 + (1 - α) * ρ + ε) * z) := by
  filter_upwards [AnalyticNumberTheory.AGP.eventually_exact_seed_of_good_theta ha hac hρ hα,
    AnalyticNumberTheory.AGP.eventually_seed_concentration (b := a) hρ.le (sub_nonneg.mpr hα.le) hε,
    AnalyticNumberTheory.AGP.eventually_floor_exp_scale_ge ha,
    Filter.eventually_ge_atTop (1 : ℕ)] with z hseed hbound hsz hz
  intro X u v s N G hcard hd ht
  obtain ⟨k, L, hk, hkK, hsq, hc, hlam, hp⟩ :=
    hseed (NumberTheory.PrimeProducts.primeProductLE_pos z) G hcard hd ht
  have hb :=
    hbound k L hk hkK hlam hsq (hc ▸ Nat.floor_le (Real.exp_pos _).le)
      (fun p h => (Nat.cast_le.mpr (hp p h).2).trans (Nat.floor_le (Real.exp_pos _).le))
  have hpos := Nat.pos_of_ne_zero hsq.ne_zero
  obtain ⟨p, hmem⟩ := Finset.card_pos.mp (hc.symm ▸ hz.trans hsz)
  have hld := ArithmeticFunction.carmichael_dvd (Nat.dvd_of_mem_primeFactors hmem)
  rw [ArithmeticFunction.carmichael_of_prime (Nat.prime_of_mem_primeFactors hmem)] at hld
  have hm : 3 ≤ ArithmeticFunction.carmichael L := by
    have hp3 : 3 + 1 ≤ p := by linarith only [(hp p hmem).1, hz.trans hsz]
    exact
      (Nat.le_sub_of_add_le hp3).trans
        (Nat.le_of_dvd
          (Nat.pos_of_dvd_of_pos (ArithmeticFunction.carmichael_dvd_totient _)
            (Nat.totient_pos.mpr hpos))
          hld)
  refine ⟨L, hsq, hc, hp, (Nat.cast_le.mpr (totientProductCap_le_concentration hpos hm)).trans ?_⟩
  have hlog := Real.log_nonneg (Nat.one_le_cast (α := ℝ).mpr hpos)
  exact (Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) hlog)).trans hb

/-- Good divisors of the primorial and a numerical second-stage margin give a Carmichael
witness passing every base in W. The margin uses an explicit cap independent of the seed. -/
theorem eventually_witness_of_good_theta :
    ∃ J D Xθ : ℕ,
      2 ≤ J ∧
        ∀ {a c ρ α ε : ℝ},
          0 < a →
            a < c →
              0 < ρ →
                α < 1 →
                  0 < ε →
                    ∀ᶠ z : ℕ in Filter.atTop,
                      let X := Real.exp (ρ * (z : ℝ))
                      let u := X ^ (1 - α)
                      let v := (z : ℝ) / Real.log z
                      let s := ⌊Real.exp (a * v)⌋₊
                      let N := (NumberTheory.PrimeProducts.primeSetLE z).prod id
                      let β := 1 + (1 - α) * ρ
                      let K := ⌊Real.exp ((β + ε) * z)⌋₊
                      let Y := AnalyticNumberTheory.AGP.mixedSeedScale J Xθ ⌊X⌋₊ s
                      ∀ G W : Finset ℕ,
                        Real.exp (c * v) ≤ G.card →
                          (∀ d ∈ G, d ∣ N ∧ (d : ℝ) ≤ X ^ α) →
                          (∀ d ∈ G,
                            u / 2 ≤
                              AnalyticNumberTheory.AGP.thetaInProgressionReal ((d : ℝ) * u) d 1) →
                          (∀ b ∈ W, 0 < b) →
                          (2 ^ squareClassRank W * (K - 1) : ℕ) +
                              4 *
                                  ((AnalyticNumberTheory.AGP.threeModFourBaseFactorCount W + s :
                                      ℕ) :
                                    ℝ) /
                                (Y : ℝ) ^ 3 <
                            251 / (1050 * Real.log Y) * ((2 ^ (s / 2 - D) - 1 : ℕ) : ℝ) →
                          ∃ n : ℕ,
                            (n : ℝ) ≤ Real.exp (Real.exp ((β + 2 * ε) * z)) ∧
                              Nat.IsCarmichael n ∧
                              ∀ b ∈ W, PrimeTest.StrongMillerRabinPass n (b : ZMod n) := by
  obtain ⟨J, D, Xθ, hJ, hw⟩ := eventually_bounded_mixed_bases
  refine ⟨J, D, Xθ, hJ, ?_⟩
  intro a c ρ α ε ha hac hρ hα hε
  filter_upwards [eventually_capped_seed_of_good_theta ha hac hρ hα hε,
    hw ha hρ hε (1 + (1 - α) * ρ)] with z hseed hpass
  intro X u v s N β K Y G W hcard hd ht hW hm
  obtain ⟨L, hsq, hc, hp, hcap⟩ := hseed G hcard hd ht
  have hK : totientProductCap L ≤ K := Nat.le_floor hcap
  have hbudget := Nat.mul_le_mul_left (2 ^ squareClassRank W) (Nat.sub_le_sub_right hK 1)
  exact
    hpass W hsq (hc.symm.le.trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))) hc.le hp hcap hW
      ((add_le_add (Nat.cast_le (α := ℝ).mpr hbudget) (le_refl _)).trans_lt hm)

/-- Below the smaller exponential height scale the mixed sieve margin holds uniformly
over base sets. The larger seed exponent absorbs the product cap and both exclusion terms. -/
theorem eventually_mixed_height_margin {a b ρ : ℝ} (hb : 0 < b) (hba : b < a) (hρ : 0 < ρ) (γ : ℝ)
    {J : ℕ} (hJ : 0 < J) (D Xθ : ℕ) :
    ∀ᶠ z : ℕ in Filter.atTop,
      let w := (z : ℝ) / Real.log z
      let s := ⌊Real.exp (a * w)⌋₊
      let x := ⌊Real.exp (ρ * (z : ℝ))⌋₊
      let Y := AnalyticNumberTheory.AGP.mixedSeedScale J Xθ x s
      let K := ⌊Real.exp (γ * z)⌋₊
      ∀ W : Finset ℕ,
        structuralHeight 0 W ≤ Real.exp (b * w) →
          (2 ^ squareClassRank W * (K - 1) : ℕ) +
              4 * ((AnalyticNumberTheory.AGP.threeModFourBaseFactorCount W + s : ℕ) : ℝ) /
                (Y : ℝ) ^ 3 <
            251 / (1050 * Real.log Y) * ((2 ^ (s / 2 - D) - 1 : ℕ) : ℝ) := by
  filter_upwards [AnalyticNumberTheory.AGP.eventually_mixed_net_growth hb hba hρ 4 hJ D Xθ,
    AnalyticNumberTheory.AGP.eventually_sq_le_seed_count hb,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop γ,
    AnalyticNumberTheory.AGP.eventually_linear_exp_le (b := a) (ε := 1) zero_lt_one,
    Filter.eventually_ge_atTop (2 : ℕ)] with z hnet hsq hγ hlin hz
  intro w s x Y K W hH
  let E := Real.exp (b * w)
  have hz₁ : (1 : ℝ) ≤ z := Nat.one_le_cast.mpr ((by decide : 1 ≤ 2).trans hz)
  have hsq' : (z : ℝ) ^ 2 ≤ E := hsq.trans (Nat.floor_le (Real.exp_pos _).le)
  have hzE : (z : ℝ) ≤ E := (le_self_pow₀ hz₁ (by decide : 2 ≠ 0)).trans hsq'
  have hγE :=
    (mul_le_mul_of_nonneg_right hγ (Nat.cast_nonneg z)).trans ((sq (z : ℝ)).symm.le.trans hsq')
  let ν := AnalyticNumberTheory.AGP.threeModFourBaseFactorCount W
  have hl := Real.log_nonneg (show 1 ≤ (ν : ℝ) + 2 by linarith only [Nat.cast_nonneg (α := ℝ) ν])
  change 0 + (squareClassRank W : ℝ) + Real.log ((ν : ℝ) + 2) ≤ E at hH
  have hr : (squareClassRank W : ℝ) ≤ E := by linarith only [hH, hl]
  have hν : (ν : ℝ) ≤ Real.exp E := by
    have h :=
      (Real.log_le_iff_le_exp
            (show 0 < (ν : ℝ) + 2 by linarith only [Nat.cast_nonneg (α := ℝ) ν])).mp
        (show Real.log ((ν : ℝ) + 2) ≤ E by
          linarith only [hH, Nat.cast_nonneg (α := ℝ) (squareClassRank W)])
    linarith only [h]
  have hs : (s : ℝ) ≤ Real.exp E :=
    (Nat.floor_le (Real.exp_pos _).le).trans
      (((le_mul_of_one_le_left (Real.exp_pos _).le hz₁).trans hlin).trans
        (Real.exp_le_exp.mpr (show 1 * (z : ℝ) ≤ E by simpa only [one_mul] using hzE)))
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by
    simpa only [one_add_one_eq_two] using Real.add_one_le_exp (1 : ℝ)
  have hrank := pow_le_pow_left₀ (by norm_num only : (0 : ℝ) ≤ 2) h2 (squareClassRank W)
  rw [← Real.exp_natCast_mul, mul_one] at hrank
  have hk : ((K - 1 : ℕ) : ℝ) ≤ Real.exp E :=
    (Nat.cast_le.mpr (Nat.sub_le K 1)).trans
      ((Nat.floor_le (Real.exp_pos _).le).trans (Real.exp_le_exp.mpr hγE))
  have hprod :=
    mul_le_mul (hrank.trans (Real.exp_le_exp.mpr hr)) hk (Nat.cast_nonneg _) (Real.exp_pos E).le
  have hY :=
    ((le_max_left (2 ^ 56) Xθ).trans (le_max_left _ _)).trans
      (AnalyticNumberTheory.AGP.mixedSeedScale_bounds J Xθ x s).2.1
  have hYr : (4 : ℝ) ≤ Y := by exact_mod_cast (show 4 ≤ Y from (by decide : 4 ≤ 2 ^ 56).trans hY)
  have hden :=
    hYr.trans (le_self_pow₀ (show (1 : ℝ) ≤ Y by linarith only [hYr]) (by decide : 3 ≠ 0))
  have hdiv : 4 * ((ν : ℝ) + s) / (Y : ℝ) ^ 3 ≤ (ν : ℝ) + s := by
    apply (div_le_iff₀ (by linarith only [hden])).mpr
    exact
      (mul_comm _ _).le.trans
        (mul_le_mul_of_nonneg_left hden (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
  have hE3 : 3 ≤ Real.exp E := by
    have h := Real.add_one_le_exp E
    have hz₂ : (2 : ℝ) ≤ z := by exact_mod_cast hz
    linarith only [h, hzE, hz₂]
  have hbig := mul_le_mul_of_nonneg_right hE3 (mul_self_nonneg (Real.exp E))
  have h1 := Real.one_le_exp (Real.exp_pos (b * w)).le
  have hsmall := mul_le_mul_of_nonneg_right h1 (Real.exp_pos E).le
  rw [one_mul] at hsmall
  apply lt_of_le_of_lt _ hnet
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add]
  change _ + 4 * ((ν : ℝ) + s) / (Y : ℝ) ^ 3 ≤ Real.exp (4 * E)
  have h3 : Real.exp E * (Real.exp E * Real.exp E) ≤ Real.exp (4 * E) := by
    rw [← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith only [Real.exp_pos (b * w)]
  linarith only [hprod, hdiv, hν, hs, hsmall, hbig, h3]

/-- For all sufficiently large z, a good primorial divisor family supplies witnesses
simultaneously for all positive base sets of structural height at most exp(b z/log z).
The second-stage numerical margin follows from b < a. -/
theorem eventually_height_witness_of_good_theta {a b c ρ α ε : ℝ} (hb : 0 < b) (hba : b < a)
    (hac : a < c) (hρ : 0 < ρ) (hα : α < 1) (hε : 0 < ε) :
    ∀ᶠ z : ℕ in Filter.atTop,
      let X := Real.exp (ρ * (z : ℝ))
      let u := X ^ (1 - α)
      let v := (z : ℝ) / Real.log z
      let N := (NumberTheory.PrimeProducts.primeSetLE z).prod id
      ∀ G W : Finset ℕ,
        Real.exp (c * v) ≤ G.card →
          (∀ d ∈ G, d ∣ N ∧ (d : ℝ) ≤ X ^ α) →
          (∀ d ∈ G, u / 2 ≤ AnalyticNumberTheory.AGP.thetaInProgressionReal ((d : ℝ) * u) d 1) →
          (∀ b ∈ W, 0 < b) →
          structuralHeight 0 W ≤ Real.exp (b * v) →
          ∃ n : ℕ,
            (n : ℝ) ≤ Real.exp (Real.exp ((1 + (1 - α) * ρ + 2 * ε) * z)) ∧
              Nat.IsCarmichael n ∧ ∀ b ∈ W, PrimeTest.StrongMillerRabinPass n (b : ZMod n) := by
  obtain ⟨J, D, Xθ, hJ, hw⟩ := eventually_witness_of_good_theta
  filter_upwards [hw (hb.trans hba) hac hρ hα hε,
    eventually_mixed_height_margin hb hba hρ (1 + (1 - α) * ρ + ε) ((by decide : 0 < 2).trans_le hJ)
      D Xθ] with
    z hpass hmargin
  intro X u v N G W hcard hd ht hW hH
  exact hpass G W hcard hd ht hW (hmargin W hH)

/-- A good primorial divisor family of rate c gives every height coefficient A with
1 + (1 - α)ρ < Ac. The height offset absorbs the starting scale uniformly in the bases. -/
theorem uniform_witness_of_good_theta {c ρ α A : ℝ} (hc : 0 < c) (hρ : 0 < ρ) (hα : α < 1)
    (hA : 1 + (1 - α) * ρ < A * c)
    (hsupply :
      ∀ᶠ z : ℕ in Filter.atTop,
        let X := Real.exp (ρ * (z : ℝ))
        let u := X ^ (1 - α)
        let N := (NumberTheory.PrimeProducts.primeSetLE z).prod id
        ∃ G : Finset ℕ,
          Real.exp (c * (z / Real.log z)) ≤ G.card ∧
            (∀ d ∈ G, d ∣ N ∧ (d : ℝ) ≤ X ^ α) ∧
            ∀ d ∈ G, u / 2 ≤ AnalyticNumberTheory.AGP.thetaInProgressionReal ((d : ℝ) * u) d 1) :
    ∃ C > Real.exp (Real.exp 1),
      ∀ W : Finset ℕ,
        (∀ j ∈ W, 0 < j) →
          ∃ n : ℕ,
            (n : ℝ) ≤
                Real.exp
                  ((structuralHeight C W) ^ (A * Real.log (Real.log (structuralHeight C W)))) ∧
              Nat.IsCarmichael n ∧ ∀ j ∈ W, PrimeTest.StrongMillerRabinPass n (j : ZMod n) := by
  let β := 1 + (1 - α) * ρ
  have hβ : 0 < β := add_pos zero_lt_one (mul_pos (sub_pos.mpr hα) hρ)
  have hApos := pos_of_mul_pos_left (hβ.trans hA) hc.le
  obtain ⟨b, hl, hbc⟩ :=
    exists_between ((div_lt_iff₀ hApos).mpr (show β < c * A by simpa only [mul_comm c A] using hA))
  have hb := (div_pos hβ hApos).trans hl
  obtain ⟨a, hba, hac⟩ := exists_between hbc
  obtain ⟨K, hlo, hhi⟩ :=
    exists_between
      (show 1 / b < A / β by
        apply (div_lt_div_iff₀ hb hβ).mpr
        simpa only [one_mul, mul_comm A b] using (div_lt_iff₀ hApos).mp hl)
  have hK := (one_div_pos.mpr hb).trans hlo
  have hβK : β < A / K :=
    (lt_div_iff₀ hK).mpr (by simpa only [mul_comm K β] using (lt_div_iff₀ hβ).mp hhi)
  let ε := (A / K - β) / 4
  have hε : 0 < ε := div_pos (sub_pos.mpr hβK) (by norm_num only)
  have hcoef : β + 2 * ε < A / K := by
    dsimp only [ε]; linarith only [hβK]
  have hw := eventually_height_witness_of_good_theta hb hba hac hρ hα hε
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hsupply.and hw)
  have hround :=
    rounded_seed_of_strict_margins hb (by linarith only [hβ, hε] : 0 < β + 2 * ε)
      (by simpa only [mul_comm K b] using (div_lt_iff₀ hb).mp hlo) ((lt_div_iff₀ hK).mp hcoef) N
  obtain ⟨H₀, h₀⟩ := Filter.eventually_atTop.mp (Real.tendsto_log_atTop.eventually hround)
  let C := max H₀ (Real.exp (Real.exp 1)) + 1
  have hC : Real.exp (Real.exp 1) < C := (le_max_right _ _).trans_lt (lt_add_one _)
  refine ⟨C, hC, fun W hW => ?_⟩
  let H := structuralHeight C W
  have hbase : 0 ≤ structuralHeight 0 W := by
    have hν := Nat.cast_nonneg (α := ℝ) (AnalyticNumberTheory.AGP.threeModFourBaseFactorCount W)
    unfold structuralHeight
    exact
      add_nonneg (add_nonneg le_rfl (Nat.cast_nonneg _)) (Real.log_nonneg (by linarith only [hν]))
  have hsum : H = C + structuralHeight 0 W := by
    unfold H structuralHeight; ring
  have hstart : H₀ ≤ H := by
    rw [hsum]
    exact
      (le_max_left _ _).trans
        ((le_add_of_nonneg_right zero_le_one).trans (le_add_of_nonneg_right hbase))
  have hp : 0 < H := hsum ▸ add_pos_of_pos_of_nonneg ((Real.exp_pos _).trans hC) hbase
  obtain ⟨hz, hlz, huz⟩ := h₀ H hstart
  obtain ⟨⟨G, hG, hd, ht⟩, hpass⟩ := hN _ hz
  have hWH : structuralHeight 0 W ≤ H := hsum ▸ le_add_of_nonneg_left ((Real.exp_pos _).trans hC).le
  obtain ⟨n, hn, hcar, hmr⟩ :=
    hpass G W hG hd ht hW (hWH.trans ((Real.log_le_iff_le_exp hp).mp hlz))
  refine ⟨n, hn.trans (Real.exp_le_exp.mpr ?_), hcar, hmr⟩
  change _ ≤ H ^ (A * Real.log (Real.log H))
  rw [Real.rpow_def_of_pos hp]
  apply Real.exp_le_exp.mpr
  exact huz.le.trans_eq (by ring)

end PseudoPrime.PrimeTest.MillerRabin.AGP
