/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTest.MillerRabin.AGP.LegendreSignature
public import PseudoPrime.PrimeTest.MillerRabin.AGP.ProgressionNormalization
public import PseudoPrime.AnalyticNumberTheory.AGP.PrimeSupply
public import PseudoPrime.AnalyticNumberTheory.AGP.NarrowSeedMargins
public import PseudoPrime.AnalyticNumberTheory.AGP.ThirdDivisorCount
public import Mathlib.NumberTheory.PrimeCounting
public import PseudoPrime.AnalyticNumberTheory.GRH.Definition
import PseudoPrime.AnalyticNumberTheory.AGP.ExplicitNarrowTheta

/-! # Bounded Carmichael witnesses from finite AGP count data -/

@[expose] public section

namespace PseudoPrime.PrimeTest.MillerRabin.AGP

/-- Bound the product of a nonempty finite prime set by the common upper bound
raised to a bound on its cardinality. Any factor gives the strict lower bound. -/
private theorem product_between_of_card {U : Finset ℕ} {C x N : ℕ} (hUpos : 0 < U.card)
    (hcard : U.card ≤ N) (hPrime : ∀ p ∈ U, p.Prime) (hAbove : ∀ p ∈ U, C < p)
    (hUpper : ∀ p ∈ U, p ≤ x) : C < (∏ p ∈ U, p) ∧ (∏ p ∈ U, p) ≤ x ^ N := by
  obtain ⟨p, hpU⟩ := Finset.card_pos.mp hUpos
  have hpC := hAbove p hpU
  have hpos : 0 < ∏ q ∈ U.erase p, q :=
    Finset.prod_pos fun q hq => (hPrime q (Finset.mem_erase.mp hq).2).pos
  have hlarge : C < ∏ q ∈ U, q := by
    calc
      C < p := hpC
      _ ≤ p * ∏ q ∈ U.erase p, q := Nat.le_mul_of_pos_right p hpos
      _ = (∏ q ∈ U.erase p, q) * p := Nat.mul_comm _ _
      _ = ∏ q ∈ U, q := Finset.prod_erase_mul U id hpU
  have hpx := hUpper p hpU
  have hx : 1 ≤ x := ((hPrime p hpU).two_le.trans' (by decide : 1 ≤ 2)).trans hpx
  refine ⟨hlarge, ?_⟩
  calc
    _ ≤ ∏ _q ∈ U, x := Finset.prod_le_prod fun q hq => hUpper q hq
    _ = x ^ U.card := Finset.prod_const _
    _ ≤ _ := Nat.pow_le_pow_right hx hcard

/-- Given concrete progression-count data for positive bases, construct a Carmichael
number above `C` passing every base in `W`. Each selected prime is at most
`data.x`, and the trimmed signature class bounds the number of factors by
one more than the floor of `carmichael data.L * log data.L`. -/
theorem exists_bounded_carmichael_of_countData {W : Finset ℕ} {C x₀ : ℕ} {c₀ : ℝ}
    (data : PseudoPrime.AnalyticNumberTheory.AGP.AGPProgressionCountData W C c₀ x₀)
    (hWpos : ∀ b ∈ W, 0 < b) :
    ∃ n : ℕ,
      C < n ∧
        n ≤
          data.x ^ (Nat.floor ((ArithmeticFunction.carmichael data.L : ℝ) * Real.log data.L) + 1) ∧
        Nat.IsCarmichael n ∧ ∀ b ∈ W, PrimeTest.StrongMillerRabinPass n (b : ZMod n) := by
  obtain ⟨P, hP, hsize⟩ :=
    PseudoPrime.AnalyticNumberTheory.AGP.bounded_primes_of_countData data hWpos
  let : NeZero data.L := ⟨(Nat.zero_lt_two.trans data.hL).ne'⟩
  let : NeZero (ArithmeticFunction.carmichael data.L) :=
    ⟨(lt_of_lt_of_le (by decide : 0 < 3) data.hlambda).ne'⟩
  obtain ⟨U, hUP, hUcard, hcard, hcar, hpass⟩ :=
    exists_bounded_carmichael_subset data.L data.hL data.hlambda W P data.k data.hcoprime
      (fun p hp => (hP p hp).1) (fun p hp => (hP p hp).2.1) (fun p hp => (hP p hp).2.2.1)
      (fun p hp => (hP p hp).2.2.2.1) hWpos (fun p hp => (hP p hp).2.2.2.2.2.1) hsize
  have hBounds :=
    product_between_of_card ((by decide : 0 < 2).trans_le hUcard) hcard
      (fun p hp => (hP p (hUP hp)).1) (fun p hp => (hP p (hUP hp)).2.2.2.2.1)
      (fun p hp => (hP p (hUP hp)).2.2.2.2.2.2)
  exact ⟨∏ p ∈ U, p, hBounds.1, hBounds.2, hcar, hpass⟩

/-- From count data indexed by prime bases at most `B` and lower bound `max B C`,
obtain a Carmichael number above `C` passing every positive base up to `B`.
The count data need only pay for the prime-base signature classes. -/
theorem bounded_initial_bases_of_prime_data {B C x₀ : ℕ} {c₀ : ℝ}
    (data :
      PseudoPrime.AnalyticNumberTheory.AGP.AGPProgressionCountData (Nat.primesLE B) (max B C) c₀
        x₀) :
    ∃ n : ℕ,
      C < n ∧
        n ≤
          data.x ^ (Nat.floor ((ArithmeticFunction.carmichael data.L : ℝ) * Real.log data.L) + 1) ∧
        Nat.IsCarmichael n ∧
        ∀ b ∈ Finset.Icc 1 B, PrimeTest.StrongMillerRabinPass n (b : ZMod n) := by
  obtain ⟨P, hP, hsize⟩ :=
    PseudoPrime.AnalyticNumberTheory.AGP.bounded_primes_of_countData data
      (fun _ h => (Nat.prime_of_mem_primesLE h).pos)
  let : NeZero data.L := ⟨(Nat.zero_lt_two.trans data.hL).ne'⟩
  let : NeZero (ArithmeticFunction.carmichael data.L) :=
    ⟨(lt_of_lt_of_le (by decide : 0 < 3) data.hlambda).ne'⟩
  have hcount := hsize
  rw [Nat.primesLE_card_eq_primeCounting] at hcount
  obtain ⟨U, hUP, hUcard, hcard, hcar, hpass⟩ :=
    exists_bounded_subset_of_prime_bases data.L data.hL data.hlambda B P data.k data.hcoprime
      (fun p hp => (hP p hp).1) (fun p hp => (hP p hp).2.1) (fun p hp => (hP p hp).2.2.1)
      (fun p hp => (hP p hp).2.2.2.1) (fun p hp => (le_max_left B C).trans_lt (hP p hp).2.2.2.2.1)
      hcount
  have hBounds :=
    product_between_of_card ((by decide : 0 < 2).trans_le hUcard) hcard
      (fun p hp => (hP p (hUP hp)).1)
      (fun p hp => (le_max_right B C).trans_lt (hP p (hUP hp)).2.2.2.2.1)
      (fun p hp => (hP p (hUP hp)).2.2.2.2.2.2)
  exact ⟨∏ p ∈ U, p, hBounds.1, hBounds.2, hcar, hpass⟩

/-- With the primorial seed bounds on the modulus and its Carmichael function,
the initial-base witness is bounded by a power depending only on the seed
parameters. Monotonicity bounds the base and the floored exponent separately. -/
theorem bounded_initial_bases_of_seed {B C x₀ J q t : ℕ} {c₀ : ℝ}
    (data :
      PseudoPrime.AnalyticNumberTheory.AGP.AGPProgressionCountData (Nat.primesLE B) (max B C) c₀ x₀)
    (hq : 0 < q) (hL : data.L ≤ q ^ t) (hLambda : ArithmeticFunction.carmichael data.L ≤ q ^ 2)
    (hx : data.x ≤ (4 * q * data.L) ^ (5 * J)) :
    ∃ n : ℕ,
      C < n ∧
        n ≤ (4 * q ^ (t + 1)) ^ (5 * J * (Nat.floor ((q : ℝ) ^ 2 * (t : ℝ) * Real.log q) + 1)) ∧
        Nat.IsCarmichael n ∧
        ∀ b ∈ Finset.Icc 1 B, PrimeTest.StrongMillerRabinPass n (b : ZMod n) := by
  obtain ⟨n, hnC, hn, hcar, hpass⟩ := bounded_initial_bases_of_prime_data data
  have hmod : 4 * q * data.L ≤ 4 * q ^ (t + 1) := by
    calc
      _ ≤ 4 * q * q ^ t := Nat.mul_le_mul_left _ hL
      _ = _ := by rw [pow_succ', Nat.mul_assoc]
  have hlogL : 0 ≤ Real.log (data.L : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (Nat.le_of_lt data.hL).trans' (by decide : 1 ≤ 2))
  have hlog : Real.log (data.L : ℝ) ≤ (t : ℝ) * Real.log q := by
    have hpos : 0 < (data.L : ℝ) := by exact_mod_cast Nat.zero_lt_two.trans data.hL
    have hpow : (data.L : ℝ) ≤ (q : ℝ) ^ t := by exact_mod_cast hL
    simpa only [Real.log_pow] using Real.log_le_log hpos hpow
  have hLambdaR : (ArithmeticFunction.carmichael data.L : ℝ) ≤ (q : ℝ) ^ 2 := by
    exact_mod_cast hLambda
  have hExp :
    (ArithmeticFunction.carmichael data.L : ℝ) * Real.log data.L ≤
      (q : ℝ) ^ 2 * (t : ℝ) * Real.log q := by
    rw [mul_assoc]
    exact
      (mul_le_mul_of_nonneg_right hLambdaR hlogL).trans
        (mul_le_mul_of_nonneg_left hlog (sq_nonneg (q : ℝ)))
  have hbase : 1 ≤ (4 * q ^ (t + 1)) ^ (5 * J) :=
    Nat.succ_le_iff.mpr (Nat.pow_pos (Nat.mul_pos (by decide) (Nat.pow_pos hq)))
  refine ⟨n, hnC, ?_, hcar, hpass⟩
  have hbaseBound := hx.trans (Nat.pow_le_pow_left hmod (5 * J))
  have hExpBound := Nat.succ_le_succ (Nat.floor_mono hExp)
  exact
    hn.trans
      ((Nat.pow_le_pow_left hbaseBound _).trans
        ((Nat.pow_le_pow_right hbase hExpBound).trans_eq (pow_mul ..).symm))

/-- For progression count data indexed by prime bases, the Carmichael witness
is bounded by the prime ceiling raised to the exact totient segment length. -/
theorem bounded_initial_bases_min {B C x₀ : ℕ} {c₀ : ℝ}
    (data :
      PseudoPrime.AnalyticNumberTheory.AGP.AGPProgressionCountData (Nat.primesLE B) (max B C) c₀
        x₀) :
    ∃ n : ℕ,
      C < n ∧
        n ≤ (min data.x (data.L * data.k + 1)) ^ totientProductCap data.L ∧
        Nat.IsCarmichael n ∧
        ∀ b ∈ Finset.Icc 1 B, PrimeTest.StrongMillerRabinPass n (b : ZMod n) := by
  obtain ⟨P, hP, hsize⟩ :=
    PseudoPrime.AnalyticNumberTheory.AGP.primes_of_countData_min data
      (fun _ h => (Nat.prime_of_mem_primesLE h).pos)
  let : NeZero data.L := ⟨(Nat.zero_lt_two.trans data.hL).ne'⟩
  let : NeZero (ArithmeticFunction.carmichael data.L) :=
    ⟨(lt_of_lt_of_le (by decide : 0 < 3) data.hlambda).ne'⟩
  have hcount := hsize
  rw [Nat.primesLE_card_eq_primeCounting] at hcount
  have hm :=
    Nat.le_of_dvd (Nat.totient_pos.mpr (NeZero.pos data.L))
      (ArithmeticFunction.carmichael_dvd_totient data.L)
  have hcap :
    totientProductCap data.L ≤ ⌊(ArithmeticFunction.carmichael data.L : ℝ) * Real.log data.L⌋₊ :=
    Combinatorics.AbelianZeroSum.log_with_tail_le_floor_log _ _ _ data.hlambda hm (Nat.totient_le _)
  have hsmall := (Nat.mul_le_mul_left (2 ^ Nat.primeCounting B) hcap).trans_lt hcount
  obtain ⟨U, hUP, hUcard, hcard, hcar, hpass⟩ :=
    totient_subset_of_prime_bases data.L data.hlambda B P data.k data.hcoprime
      (fun p hp => (hP p hp).1) (fun p hp => (hP p hp).2.1) (fun p hp => (hP p hp).2.2.1)
      (fun p hp => (hP p hp).2.2.2.1) (fun p hp => (le_max_left B C).trans_lt (hP p hp).2.2.2.2.1)
      hsmall
  have hBounds :=
    product_between_of_card ((by decide : 0 < 2).trans_le hUcard) hcard
      (fun p hp => (hP p (hUP hp)).1)
      (fun p hp => (le_max_right B C).trans_lt (hP p (hUP hp)).2.2.2.2.1)
      (fun p hp => (hP p (hUP hp)).2.2.2.2.2.2)
  exact ⟨∏ p ∈ U, p, hBounds.1, hBounds.2, hcar, hpass⟩

/-- The totient-length witness bound using the progression count cutoff. -/
theorem bounded_initial_bases_totient {B C x₀ : ℕ} {c₀ : ℝ}
    (data :
      PseudoPrime.AnalyticNumberTheory.AGP.AGPProgressionCountData (Nat.primesLE B) (max B C) c₀
        x₀) :
    ∃ n : ℕ,
      C < n ∧
        n ≤ data.x ^ totientProductCap data.L ∧
        Nat.IsCarmichael n ∧
        ∀ b ∈ Finset.Icc 1 B, PrimeTest.StrongMillerRabinPass n (b : ZMod n) := by
  obtain ⟨n, hC, hn, hcar, hpass⟩ := bounded_initial_bases_min data
  exact ⟨n, hC, hn.trans (Nat.pow_le_pow_left (min_le_left _ _) _), hcar, hpass⟩

/-- The second-stage prime set yields a bounded Carmichael witness when its
divisor cutoff excludes both the prime bases and the seed prime factors.
Only the primes at most `B` contribute to the signature count. -/
theorem bounded_witness_of_large_divisors {B C x Y L k q : ℕ} {P : Finset ℕ} (hL : 2 < L)
    (hlam : 3 ≤ ArithmeticFunction.carmichael L) (hk : 0 < k) (hkL : Nat.Coprime k L) (hB : B ≤ q)
    (hC : C ≤ q) (hx : x ≤ q) (hfac : ∀ p ∈ L.primeFactors, p ≤ x)
    (hprime : ∀ p ∈ P, Nat.Prime p ∧ p ≤ Y ∧ p % 4 = 3 ∧ ∃ d, d ∣ L ∧ q < d ∧ p = d * k + 1)
    (hsize :
      2 ^ Nat.primeCounting B * ⌊(ArithmeticFunction.carmichael L : ℝ) * Real.log (L : ℝ)⌋₊ <
        P.card) :
    ∃ n : ℕ,
      C < n ∧
        n ≤ Y ^ (⌊(ArithmeticFunction.carmichael L : ℝ) * Real.log (L : ℝ)⌋₊ + 1) ∧
        Nat.IsCarmichael n ∧
        ∀ b ∈ Finset.Icc 1 B, PrimeTest.StrongMillerRabinPass n (b : ZMod n) := by
  have hq (p : ℕ) (hp : p ∈ P) : q < p := by
    obtain ⟨d, _, hqd, rfl⟩ := (hprime p hp).2.2.2
    exact (hqd.trans_le (Nat.le_mul_of_pos_right d hk)).trans (Nat.lt_succ_self _)
  have hcop (p : ℕ) (hp : p ∈ P) : Nat.Coprime p L := by
    have hpp := (hprime p hp).1
    apply hpp.coprime_iff_not_dvd.mpr
    intro hdvd
    have hm := Nat.mem_primeFactors.mpr ⟨hpp, hdvd, (Nat.zero_lt_two.trans hL).ne'⟩
    exact (not_le_of_gt (hq p hp)) ((hfac p hm).trans hx)
  have hform (p : ℕ) (hp : p ∈ P) : ∃ d, d ∣ L ∧ p = d * k + 1 := by
    obtain ⟨d, hdL, _, heq⟩ := (hprime p hp).2.2.2
    exact ⟨d, hdL, heq⟩
  let : NeZero L := ⟨(Nat.zero_lt_two.trans hL).ne'⟩
  let : NeZero (ArithmeticFunction.carmichael L) := ⟨((by decide : 0 < 3).trans_le hlam).ne'⟩
  obtain ⟨U, hUP, hU₂, hUbound, hcar, hpass⟩ :=
    exists_bounded_subset_of_prime_bases L hL hlam B P k hkL (fun p hp => (hprime p hp).1) hcop
      hform (fun p hp => (hprime p hp).2.2.1) (fun p hp => hB.trans_lt (hq p hp)) hsize
  have hprod :=
    product_between_of_card ((by decide : 0 < 2).trans_le hU₂) hUbound
      (fun p hp => (hprime p (hUP hp)).1) (fun p hp => hC.trans_lt (hq p (hUP hp)))
      (fun p hp => (hprime p (hUP hp)).2.1)
  exact ⟨_, hprod.1, hprod.2, hcar, hpass⟩

/-- At base cutoff B, a single aggregate prime count at the actual Carmichael
threshold supplies a bounded witness. The divisor cutoff q excludes the bases
and seed prime factors; the multiplier set may be any eligible subset. -/
theorem bounded_witness_of_selected_pairs {B L u q : ℕ} (hL : 2 < L)
    (hlam : 3 ≤ ArithmeticFunction.carmichael L) (hB : B ≤ q)
    (hfac : ∀ p ∈ L.primeFactors, p ≤ q) (K : Finset ℕ)
    (hK : K ⊆ (AnalyticNumberTheory.AGP.positiveCoprimeParameters L (u ^ 3)).filter
      (fun k ↦ k % 4 = 2))
    (h : let M := ⌊(ArithmeticFunction.carmichael L : ℝ) * Real.log L⌋₊
         K.card * (2 ^ Nat.primeCounting B * M) <
           ∑ d ∈ AnalyticNumberTheory.AGP.largeRestrictedDivisors L (u ^ 2) q,
             (K.filter (fun k ↦ Nat.Prime (d * k + 1))).card) :
    ∃ n : ℕ, B < n ∧
      n ≤ (u ^ 5) ^ (⌊(ArithmeticFunction.carmichael L : ℝ) * Real.log L⌋₊ + 1) ∧
      Nat.IsCarmichael n ∧
      ∀ b ∈ Finset.Icc 1 B, PrimeTest.StrongMillerRabinPass n (b : ZMod n) := by
  obtain ⟨k, hk, P, hsize, hp⟩ :=
    AnalyticNumberTheory.AGP.second_stage_of_large_divisor_pairs (L := L) u q _ K hK h
  obtain ⟨hkpos, _, hkL⟩ := AnalyticNumberTheory.AGP.mem_positiveCoprimeParameters.mp hk
  apply bounded_witness_of_large_divisors hL hlam hkpos hkL hB hB le_rfl hfac _ hsize
  intro p hmem
  obtain ⟨hpr, hle, hmod, d, hd, hlo, _, he⟩ := hp p hmem
  exact ⟨hpr, hle, hmod, d, hd, hlo, he⟩

/-- A sieve budget covering both the seed cutoff and the signature and concentration
costs yields a Carmichael witness through every base up to the selection count. -/
theorem seed_bounded_witness_of_budget {R ε β a ρ : ℝ} (hε : 0 < ε) (hβ : 0 ≤ β)
    (hbudget : β + ε + 1 ≤ R) (hρ : ρ ≤ R) {z : ℕ}
    (hz :
      let s := ⌊Real.exp (a * (z / Real.log z))⌋₊
      z ≤ s)
    (hprimes :
      let w := (z : ℝ) / Real.log z
      let s := ⌊Real.exp (a * w)⌋₊
      let x := ⌊Real.exp (ρ * (z : ℝ))⌋₊
      let u := ⌈Real.sqrt (x : ℝ)⌉₊ ^ s
      ∀ T q : ℕ,
        (T : ℝ) ≤ Real.exp (R * s) →
          (q : ℝ) ≤ Real.exp (R * s) →
          ∃ L,
            2 < L ∧
              3 ≤ ArithmeticFunction.carmichael L ∧
              (∀ p ∈ L.primeFactors, p ≤ x) ∧
              (ArithmeticFunction.carmichael L : ℝ) * Real.log (L : ℝ) ≤
                Real.exp ((β + ε) * (z : ℝ)) ∧
              ∃ k ∈ AnalyticNumberTheory.AGP.positiveCoprimeParameters L (u ^ 3),
                ∃ P : Finset ℕ,
                  T < P.card ∧
                    ∀ p ∈ P,
                      Nat.Prime p ∧
                        p ≤ u ^ 5 ∧ p % 4 = 3 ∧ ∃ d, d ∣ L ∧ q < d ∧ d ≤ u ^ 2 ∧ p = d * k + 1) :
      let s := ⌊Real.exp (a * (z / Real.log z))⌋₊
      let x := ⌊Real.exp (ρ * (z : ℝ))⌋₊
      let Y := (⌈Real.sqrt (x : ℝ)⌉₊ ^ s) ^ 5
      ∀ B : ℕ,
      B ≤ s →
        ∃ n : ℕ,
          B < n ∧
            n ≤ Y ^ (⌊Real.exp ((β + ε) * (z : ℝ))⌋₊ + 1) ∧
            Nat.IsCarmichael n ∧
            ∀ b ∈ Finset.Icc 1 B, PrimeTest.StrongMillerRabinPass n (b : ZMod n) := by
  have hβε : 0 ≤ β + ε := add_nonneg hβ hε.le
  have hR : 1 ≤ R := by linarith only [hβε, hbudget]
  dsimp only at hprimes ⊢
  intro B hB
  let s := ⌊Real.exp (a * (z / Real.log z))⌋₊
  let x := ⌊Real.exp (ρ * (z : ℝ))⌋₊
  let H := Real.exp ((β + ε) * (z : ℝ))
  let T := 2 ^ Nat.primeCounting B * ⌊H⌋₊
  let q := max B x
  have hzs : (z : ℝ) ≤ (s : ℝ) := by exact_mod_cast hz
  have hBs : (Nat.primeCounting B : ℝ) ≤ s := by
    have hsub : Nat.primesLE B ⊆ Finset.Icc 1 B := fun p hp =>
      Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primesLE hp).pos, Nat.le_of_mem_primesLE hp⟩
    have hcard := Finset.card_le_card hsub
    rw [Nat.primesLE_card_eq_primeCounting, Nat.card_Icc, Nat.add_sub_cancel] at hcard
    exact_mod_cast hcard.trans hB
  have hpow : (2 : ℝ) ^ Nat.primeCounting B ≤ Real.exp (s : ℝ) := by
    have htwo : (2 : ℝ) ≤ Real.exp 1 := by
      simpa only [one_add_one_eq_two] using Real.add_one_le_exp (1 : ℝ)
    refine (pow_le_pow_left₀ (by norm_num only) htwo _).trans ?_
    rw [← Real.exp_natCast_mul, mul_one]
    exact Real.exp_le_exp.mpr hBs
  have hT : (T : ℝ) ≤ Real.exp (R * (s : ℝ)) := by
    dsimp only [T]
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    refine
      (mul_le_mul hpow (Nat.floor_le (Real.exp_pos _).le) (Nat.cast_nonneg _)
            (Real.exp_pos _).le).trans
        ?_
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hm := mul_le_mul_of_nonneg_left hzs hβε
    linarith only [hm, mul_le_mul_of_nonneg_right hbudget (Nat.cast_nonneg s)]
  have hx : (x : ℝ) ≤ Real.exp (R * (s : ℝ)) :=
    (Nat.floor_le (Real.exp_pos _).le).trans
      (Real.exp_le_exp.mpr
        ((mul_le_mul_of_nonneg_right hρ (Nat.cast_nonneg z)).trans
          (mul_le_mul_of_nonneg_left hzs (zero_le_one.trans hR))))
  have hq : (q : ℝ) ≤ Real.exp (R * (s : ℝ)) := by
    rw [Nat.cast_max]
    have hB' : (B : ℝ) ≤ s := by exact_mod_cast hB
    exact
      max_le
        ((hB'.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))).trans
          (Real.exp_le_exp.mpr (le_mul_of_one_le_left (Nat.cast_nonneg s) hR)))
        hx
  obtain ⟨L, hL, hlam, hfac, hconcentration, k, hk, P, hP, hp⟩ := hprimes T q hT hq
  obtain ⟨hk₁, _, hkL⟩ := AnalyticNumberTheory.AGP.mem_positiveCoprimeParameters.mp hk
  have hsize :=
    (Nat.mul_le_mul_left (2 ^ Nat.primeCounting B) (Nat.floor_mono hconcentration)).trans_lt hP
  obtain ⟨n, hBn, hn, hcar, hpass⟩ :=
    bounded_witness_of_large_divisors hL hlam hk₁ hkL (le_max_left B x) (le_max_left B x)
      (le_max_right B x) hfac
      (fun p h => by
        obtain ⟨hpp, hle, hmod, d, hdL, hqd, _, heq⟩ := hp p h
        exact ⟨hpp, hle, hmod, d, hdL, hqd, heq⟩)
      hsize
  obtain ⟨p, hpP⟩ := Finset.card_pos.mp ((Nat.zero_le T).trans_lt hP)
  have hY := (hp p hpP).1.pos.trans_le (hp p hpP).2.1
  exact
    ⟨n, hBn, hn.trans (Nat.pow_le_pow_right hY (Nat.succ_le_succ (Nat.floor_mono hconcentration))),
      hcar, hpass⟩

/-- At a fixed primorial scale with `z ≤ s`, use the two-stage primes
and the auxiliary modulus to construct a Carmichael number passing bases
through `B ≤ s`, with size bounded by the rounded prime cutoff. -/
theorem seed_bounded_witness_at {ε β a ρ : ℝ} (hε : 0 < ε) (hβ : 0 ≤ β) (hρ : ρ ≤ 1) {z : ℕ}
    (hz :
      let s := ⌊Real.exp (a * (z / Real.log z))⌋₊
      z ≤ s)
    (hprimes :
      let w := (z : ℝ) / Real.log z
      let s := ⌊Real.exp (a * w)⌋₊
      let x := ⌊Real.exp (ρ * (z : ℝ))⌋₊
      let u := ⌈Real.sqrt (x : ℝ)⌉₊ ^ s
      ∀ T q : ℕ,
        (T : ℝ) ≤ Real.exp ((β + ε + 1) * s) →
          (q : ℝ) ≤ Real.exp ((β + ε + 1) * s) →
          ∃ L,
            2 < L ∧
              3 ≤ ArithmeticFunction.carmichael L ∧
              (∀ p ∈ L.primeFactors, p ≤ x) ∧
              (ArithmeticFunction.carmichael L : ℝ) * Real.log (L : ℝ) ≤
                Real.exp ((β + ε) * (z : ℝ)) ∧
              ∃ k ∈ AnalyticNumberTheory.AGP.positiveCoprimeParameters L (u ^ 3),
                ∃ P : Finset ℕ,
                  T < P.card ∧
                    ∀ p ∈ P,
                      Nat.Prime p ∧
                        p ≤ u ^ 5 ∧ p % 4 = 3 ∧ ∃ d, d ∣ L ∧ q < d ∧ d ≤ u ^ 2 ∧ p = d * k + 1) :
      let s := ⌊Real.exp (a * (z / Real.log z))⌋₊
      let x := ⌊Real.exp (ρ * (z : ℝ))⌋₊
      let Y := (⌈Real.sqrt (x : ℝ)⌉₊ ^ s) ^ 5
      ∀ B : ℕ,
      B ≤ s →
        ∃ n : ℕ,
          B < n ∧
            n ≤ Y ^ (⌊Real.exp ((β + ε) * (z : ℝ))⌋₊ + 1) ∧
            Nat.IsCarmichael n ∧
            ∀ b ∈ Finset.Icc 1 B, PrimeTest.StrongMillerRabinPass n (b : ZMod n) := by
  exact seed_bounded_witness_of_budget hε hβ le_rfl (by linarith only [hρ, hβ, hε]) hz hprimes

/-- For every seed selection rate below entropy, GRH gives a Carmichael witness
passing all bases up to the rounded selection count. Its size is bounded using
the same seed scale and concentration exponent as in the two-stage sieve. -/
theorem eventually_seed_witness_GRH (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis)
    {r b θ η ε : ℝ} (hr : 0 < r) (hr₁ : r < 1) (hb : 0 < b)
    (hbe : b < AnalyticNumberTheory.AGP.seedEntropy r) (hθ : 0 < θ) (hθ' : θ < 1 / 2) (hη : 0 < η)
    (hε : 0 < ε) :
    ∀ᶠ z : ℕ in Filter.atTop,
      let ρ := r / θ + η
      let β := 1 + (1 - θ) * ρ
      let s := ⌊Real.exp (b * (z / Real.log z))⌋₊
      let x := ⌊Real.exp (ρ * (z : ℝ))⌋₊
      let Y := (⌈Real.sqrt (x : ℝ)⌉₊ ^ s) ^ 5
      ∀ B : ℕ,
        B ≤ s →
          ∃ n : ℕ,
            B < n ∧
              n ≤ Y ^ (⌊Real.exp ((β + ε) * (z : ℝ))⌋₊ + 1) ∧
              Nat.IsCarmichael n ∧
              ∀ a ∈ Finset.Icc 1 B, PrimeTest.StrongMillerRabinPass n (a : ZMod n) := by
  let ρ := r / θ + η
  let β := 1 + (1 - θ) * ρ
  let R := max (β + ε + 1) ρ
  have hρ : 0 < ρ := add_pos (div_pos hr hθ) hη
  have hβ : 0 ≤ β := add_nonneg zero_le_one (mul_nonneg (by linarith only [hθ']) hρ.le)
  filter_upwards [AnalyticNumberTheory.AGP.eventually_two_stage_primes_GRH (B := R) hg hr hr₁ hb hbe
      hθ hθ' hη hε (hρ.le.trans (le_max_right _ _)),
    AnalyticNumberTheory.AGP.eventually_floor_exp_scale_ge hb] with z hp hz
  exact seed_bounded_witness_of_budget hε hβ (le_max_left _ _) (le_max_right _ _) hz hp

/-- Specialize the witness size estimate to the three-eighths scale. -/
theorem eighths_bounded_witness_at {ε : ℝ} (hε : 0 < ε) {z : ℕ}
    (hz :
      let β := 1 + (1 - 4999 / 10000) * ((3 / 8) / (4999 / 10000) + 1 / 100000)
      let s := ⌊Real.exp ((β / (52 / 25) + 1 / 40000) * (z / Real.log z))⌋₊
      z ≤ s)
    (hprimes :
      let w := (z : ℝ) / Real.log z
      let β := 1 + (1 - 4999 / 10000) * ((3 / 8) / (4999 / 10000) + 1 / 100000)
      let s := ⌊Real.exp ((β / (52 / 25) + 1 / 40000) * w)⌋₊
      let x := ⌊Real.exp ((3750 / 4999 + 1 / 100000) * (z : ℝ))⌋₊
      let u := ⌈Real.sqrt (x : ℝ)⌉₊ ^ s
      ∀ T q : ℕ,
        (T : ℝ) ≤ Real.exp ((β + ε + 1) * s) →
          (q : ℝ) ≤ Real.exp ((β + ε + 1) * s) →
          ∃ L,
            2 < L ∧
              3 ≤ ArithmeticFunction.carmichael L ∧
              (∀ p ∈ L.primeFactors, p ≤ x) ∧
              (ArithmeticFunction.carmichael L : ℝ) * Real.log (L : ℝ) ≤
                Real.exp ((β + ε) * (z : ℝ)) ∧
              ∃ k ∈ AnalyticNumberTheory.AGP.positiveCoprimeParameters L (u ^ 3),
                ∃ P : Finset ℕ,
                  T < P.card ∧
                    ∀ p ∈ P,
                      Nat.Prime p ∧
                        p ≤ u ^ 5 ∧ p % 4 = 3 ∧ ∃ d, d ∣ L ∧ q < d ∧ d ≤ u ^ 2 ∧ p = d * k + 1) :
      let β := 1 + (1 - 4999 / 10000) * ((3 / 8) / (4999 / 10000) + 1 / 100000)
      let s := ⌊Real.exp ((β / (52 / 25) + 1 / 40000) * (z / Real.log z))⌋₊
      let x := ⌊Real.exp ((3750 / 4999 + 1 / 100000) * (z : ℝ))⌋₊
      let Y := (⌈Real.sqrt (x : ℝ)⌉₊ ^ s) ^ 5
      ∀ B : ℕ,
      B ≤ s →
        ∃ n : ℕ,
          B < n ∧
            n ≤ Y ^ (⌊Real.exp ((β + ε) * (z : ℝ))⌋₊ + 1) ∧
            Nat.IsCarmichael n ∧
            ∀ b ∈ Finset.Icc 1 B, PrimeTest.StrongMillerRabinPass n (b : ZMod n) := by
  exact
    seed_bounded_witness_at (β := 1 + (1 - 4999 / 10000) * ((3 / 8) / (4999 / 10000) + 1 / 100000))
      (a :=
      (1 + (1 - 4999 / 10000) * ((3 / 8) / (4999 / 10000) + 1 / 100000)) / (52 / 25) + 1 / 40000)
      (ρ := 3750 / 4999 + 1 / 100000) hε (by norm_num only) (by norm_num only) hz hprimes

/-- At the three-eighths scale, the two-stage prime supply gives a bounded
Carmichael witness for every base cutoff `B` at most the chosen factor
count `s`. The exponential sieve budget covers the entire prime-base
signature partition as well as the concentration threshold. -/
theorem eventually_eighths_bounded_witness {ε : ℝ} (hε : 0 < ε)
    (hθ :
      ∀ᶠ y : ℝ in Filter.atTop,
        ∀ d a : ℕ,
          0 < d →
            (d : ℝ) ≤ y ^ (4999 / 10000 : ℝ) →
            a.Coprime d →
            y / (2 * (d.totient : ℝ)) ≤ AnalyticNumberTheory.AGP.thetaInProgressionReal y d a) :
    ∀ᶠ z : ℕ in Filter.atTop,
      let β := 1 + (1 - 4999 / 10000) * ((3 / 8) / (4999 / 10000) + 1 / 100000)
      let s := ⌊Real.exp ((β / (52 / 25) + 1 / 40000) * (z / Real.log z))⌋₊
      let x := ⌊Real.exp ((3750 / 4999 + 1 / 100000) * (z : ℝ))⌋₊
      let Y := (⌈Real.sqrt (x : ℝ)⌉₊ ^ s) ^ 5
      ∀ B : ℕ,
        B ≤ s →
          ∃ n : ℕ,
            B < n ∧
              n ≤ Y ^ (⌊Real.exp ((β + ε) * (z : ℝ))⌋₊ + 1) ∧
              Nat.IsCarmichael n ∧
              ∀ b ∈ Finset.Icc 1 B, PrimeTest.StrongMillerRabinPass n (b : ZMod n) := by
  let β : ℝ := 1 + (1 - 4999 / 10000) * ((3 / 8) / (4999 / 10000) + 1 / 100000)
  let a := β / (52 / 25) + 1 / 40000
  let R := β + ε + 1
  have hβ : 0 ≤ β := by norm_num only [β]
  have hβε : 0 ≤ β + ε := add_nonneg hβ hε.le
  have hR : 0 ≤ R := by
    dsimp only [R]; linarith only [hβε]
  filter_upwards [AnalyticNumberTheory.AGP.eventually_eighths_two_stage_primes hε hR hθ,
    AnalyticNumberTheory.AGP.eventually_floor_exp_scale_ge (b := a) (by norm_num only [a, β])] with
    z hprimes hz
  exact eighths_bounded_witness_at hε hz hprimes

/-- Under GRH, the explicit two-stage supply yields a Carmichael witness
passing all bases through `B ≤ s` once `z ≥ 5` and `log z ≥ 10^19`. -/
theorem eighths_bounded_witness_at_GRH (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis)
    {z : ℕ} (hz : 5 ≤ z) (hl : 10000000000000000000 ≤ Real.log z) :
      let β := 1 + (1 - 4999 / 10000) * ((3 / 8) / (4999 / 10000) + 1 / 100000)
      let s := ⌊Real.exp ((β / (52 / 25) + 1 / 40000) * (z / Real.log z))⌋₊
      let x := ⌊Real.exp ((3750 / 4999 + 1 / 100000) * (z : ℝ))⌋₊
      let Y := (⌈Real.sqrt (x : ℝ)⌉₊ ^ s) ^ 5
      ∀ B : ℕ,
      B ≤ s →
        ∃ n : ℕ,
          B < n ∧
            n ≤ Y ^ (⌊Real.exp ((β + 1 / 300000) * (z : ℝ))⌋₊ + 1) ∧
            Nat.IsCarmichael n ∧
            ∀ b ∈ Finset.Icc 1 B, PrimeTest.StrongMillerRabinPass n (b : ZMod n) := by
  let β : ℝ := 1 + (1 - 4999 / 10000) * ((3 / 8) / (4999 / 10000) + 1 / 100000)
  let R := β + 1 / 300000 + 1
  have hl' : (100000000 : ℝ) ≤ Real.log z :=
    (by norm_num only : (100000000 : ℝ) ≤ 10000000000000000000).trans hl
  have hz₂ := (by decide : 2 ≤ 5).trans hz
  have hsq := AnalyticNumberTheory.AGP.eighths_log_sq_at (Nat.zero_lt_two.trans_le hz₂) hl'
  refine
    eighths_bounded_witness_at (ε := 1 / 300000) (by norm_num only) ?_
      (AnalyticNumberTheory.AGP.eighths_two_stage_at_GRH hg (show 0 ≤ R by norm_num only [R, β])
        (show R ≤ 3 by norm_num only [R, β]) hz hl)
  exact
    AnalyticNumberTheory.AGP.floor_exp_scale_ge_at hz₂
      (hsq.trans (mul_le_mul_of_nonneg_right (by norm_num only [β]) (Nat.cast_nonneg z)))

/-- At a fixed scale, the log bound for the prime cutoff and the rounding
allowance turn the power bound on the witness into a double exponential. -/
private theorem seed_witness_double_exp_at {ε β a ρ : ℝ} (hε : 0 < ε) (hβ : 0 ≤ β) {z : ℕ}
    (hw :
      let s := ⌊Real.exp (a * (z / Real.log z))⌋₊
      let x := ⌊Real.exp (ρ * (z : ℝ))⌋₊
      let Y := (⌈Real.sqrt (x : ℝ)⌉₊ ^ s) ^ 5
      ∀ B : ℕ,
        B ≤ s →
          ∃ n : ℕ,
            B < n ∧
              n ≤ Y ^ (⌊Real.exp ((β + ε / 3) * (z : ℝ))⌋₊ + 1) ∧
              Nat.IsCarmichael n ∧
              ∀ b ∈ Finset.Icc 1 B, PrimeTest.StrongMillerRabinPass n (b : ZMod n))
    (hY :
      let s := ⌊Real.exp (a * (z / Real.log z))⌋₊
      let x := ⌊Real.exp (ρ * (z : ℝ))⌋₊
      let Y := (⌈Real.sqrt (x : ℝ)⌉₊ ^ s) ^ 5
      Real.log (Y : ℝ) ≤ Real.exp (ε / 3 * (z : ℝ)))
    (htwo : 2 ≤ Real.exp (ε / 3 * (z : ℝ))) :
      let s := ⌊Real.exp (a * (z / Real.log z))⌋₊
      ∀ B : ℕ,
      B ≤ s →
        ∃ n : ℕ,
          B < n ∧
            (n : ℝ) ≤ Real.exp (Real.exp ((β + ε) * (z : ℝ))) ∧
            Nat.IsCarmichael n ∧
            ∀ b ∈ Finset.Icc 1 B, PrimeTest.StrongMillerRabinPass n (b : ZMod n) := by
  let η := ε / 3
  have hη : 0 < η := div_pos hε (by norm_num only)
  dsimp only at hw hY ⊢
  intro B hB
  obtain ⟨n, hBn, hn, hcar, hpass⟩ := hw B hB
  let H := Real.exp ((β + η) * (z : ℝ))
  let m := ⌊H⌋₊ + 1
  set Y : ℕ :=
    (⌈Real.sqrt ((⌊Real.exp (ρ * (z : ℝ))⌋₊ : ℕ) : ℝ)⌉₊ ^ ⌊Real.exp (a * (z / Real.log z))⌋₊) ^
      5 with
    hYdef
  change n ≤ Y ^ m at hn
  change Real.log (Y : ℝ) ≤ Real.exp (η * (z : ℝ)) at hY
  have hn₀ : (0 : ℝ) < n := Nat.cast_pos.mpr ((Nat.zero_le B).trans_lt hBn)
  have hY₀ : Y ≠ 0 := by
    intro he
    rw [he, zero_pow (Nat.succ_ne_zero _)] at hn
    exact (not_le_of_gt ((Nat.zero_le B).trans_lt hBn)) hn
  have hH : 1 ≤ H := Real.one_le_exp (mul_nonneg (add_nonneg hβ hη.le) (Nat.cast_nonneg z))
  have hm : (m : ℝ) ≤ H * Real.exp (η * (z : ℝ)) := by
    dsimp only [m]
    rw [Nat.cast_add, Nat.cast_one]
    calc
      _ ≤ H + 1 := add_le_add_left (Nat.floor_le (Real.exp_pos _).le) _
      _ ≤ H * 2 := by linarith only [hH]
      _ ≤ _ := mul_le_mul_of_nonneg_left htwo (zero_le_one.trans hH)
  have hlog := Real.log_le_log hn₀ (show (n : ℝ) ≤ ((Y ^ m : ℕ) : ℝ) by exact_mod_cast hn)
  rw [Nat.cast_pow, Real.log_pow] at hlog
  have hYlog : 0 ≤ Real.log (Y : ℝ) :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hY₀)
  have hbound :=
    hlog.trans (mul_le_mul hm hY hYlog (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le))
  refine ⟨n, hBn, (Real.log_le_iff_le_exp hn₀).mp (hbound.trans_eq ?_), hcar, hpass⟩
  dsimp only [H, η]
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

/-- Specialize the witness size estimate to the three-eighths scale. -/
private theorem eighths_witness_double_exp_at {ε : ℝ} (hε : 0 < ε) {z : ℕ}
    (hw :
      let β := 1 + (1 - 4999 / 10000) * ((3 / 8) / (4999 / 10000) + 1 / 100000)
      let s := ⌊Real.exp ((β / (52 / 25) + 1 / 40000) * (z / Real.log z))⌋₊
      let x := ⌊Real.exp ((3750 / 4999 + 1 / 100000) * (z : ℝ))⌋₊
      let Y := (⌈Real.sqrt (x : ℝ)⌉₊ ^ s) ^ 5
      ∀ B : ℕ,
        B ≤ s →
          ∃ n : ℕ,
            B < n ∧
              n ≤ Y ^ (⌊Real.exp ((β + ε / 3) * (z : ℝ))⌋₊ + 1) ∧
              Nat.IsCarmichael n ∧
              ∀ b ∈ Finset.Icc 1 B, PrimeTest.StrongMillerRabinPass n (b : ZMod n))
    (hY :
      let β := 1 + (1 - 4999 / 10000) * ((3 / 8) / (4999 / 10000) + 1 / 100000)
      let s := ⌊Real.exp ((β / (52 / 25) + 1 / 40000) * (z / Real.log z))⌋₊
      let x := ⌊Real.exp ((3750 / 4999 + 1 / 100000) * (z : ℝ))⌋₊
      let Y := (⌈Real.sqrt (x : ℝ)⌉₊ ^ s) ^ 5
      Real.log (Y : ℝ) ≤ Real.exp (ε / 3 * (z : ℝ)))
    (htwo : 2 ≤ Real.exp (ε / 3 * (z : ℝ))) :
      let β := 1 + (1 - 4999 / 10000) * ((3 / 8) / (4999 / 10000) + 1 / 100000)
      let s := ⌊Real.exp ((β / (52 / 25) + 1 / 40000) * (z / Real.log z))⌋₊
      ∀ B : ℕ,
      B ≤ s →
        ∃ n : ℕ,
          B < n ∧
            (n : ℝ) ≤ Real.exp (Real.exp ((β + ε) * (z : ℝ))) ∧
            Nat.IsCarmichael n ∧
            ∀ b ∈ Finset.Icc 1 B, PrimeTest.StrongMillerRabinPass n (b : ZMod n) := by
  exact
    seed_witness_double_exp_at (β :=
      1 + (1 - 4999 / 10000) * ((3 / 8) / (4999 / 10000) + 1 / 100000)) (a :=
      (1 + (1 - 4999 / 10000) * ((3 / 8) / (4999 / 10000) + 1 / 100000)) / (52 / 25) + 1 / 40000)
      (ρ := 3750 / 4999 + 1 / 100000) hε (by norm_num only) hw hY htwo

/-- The rounded prime cutoff and the extra factor from the integer subset
size are absorbed in arbitrary positive slack in the double exponent. -/
theorem eventually_eighths_witness_double_exp {ε : ℝ} (hε : 0 < ε)
    (hθ :
      ∀ᶠ y : ℝ in Filter.atTop,
        ∀ d a : ℕ,
          0 < d →
            (d : ℝ) ≤ y ^ (4999 / 10000 : ℝ) →
            a.Coprime d →
            y / (2 * (d.totient : ℝ)) ≤ AnalyticNumberTheory.AGP.thetaInProgressionReal y d a) :
    ∀ᶠ z : ℕ in Filter.atTop,
      let β := 1 + (1 - 4999 / 10000) * ((3 / 8) / (4999 / 10000) + 1 / 100000)
      let s := ⌊Real.exp ((β / (52 / 25) + 1 / 40000) * (z / Real.log z))⌋₊
      ∀ B : ℕ,
        B ≤ s →
          ∃ n : ℕ,
            B < n ∧
              (n : ℝ) ≤ Real.exp (Real.exp ((β + ε) * (z : ℝ))) ∧
              Nat.IsCarmichael n ∧
              ∀ b ∈ Finset.Icc 1 B, PrimeTest.StrongMillerRabinPass n (b : ZMod n) := by
  let η := ε / 3
  have hη : 0 < η := div_pos hε (by norm_num only)
  have ht : Filter.Tendsto (fun z : ℕ => Real.exp (η * (z : ℝ))) Filter.atTop Filter.atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hη)
  filter_upwards [eventually_eighths_bounded_witness hη hθ,
    AnalyticNumberTheory.AGP.eventually_eighths_sieve_subexp hη, ht.eventually_ge_atTop 2] with z hw
    hY htwo
  exact eighths_witness_double_exp_at hε hw hY htwo

/-- At a fixed real scale, the three scalar inequalities guarantee that
rounding the seed scale upward preserves the lower and upper witness budgets. -/
private theorem rounded_witness_scale_at {b K K' y : ℝ} (hK : 0 < K) (hbK : 1 < b * K)
    (hKK' : K < K') (N : ℕ) (hpow : (K + 1) * (1 + Real.log y) < y ^ ((b * K - 1) / 2))
    (hlog : max 1 (1 / K) ≤ Real.log y) (hy : max 2 (max (N : ℝ) (1 / (K' - K))) ≤ y) :
    let z := ⌈K * y * Real.log y⌉₊
    N ≤ z ∧ y ≤ b * ((z : ℝ) / Real.log z) ∧ (z : ℝ) ≤ K' * y * Real.log y := by
  let δ := (b * K - 1) / 2
  have hb : 0 < b := pos_of_mul_pos_left (zero_lt_one.trans hbK) hK.le
  dsimp only
  let v := K * y * Real.log y
  let z := ⌈v⌉₊
  have hy₂ : 2 ≤ y := (le_max_left _ _).trans hy
  have hy₀ : 0 < y := by linarith only [hy₂]
  have hlog₁ : 1 ≤ Real.log y := (le_max_left _ _).trans hlog
  have hv₀ : 0 ≤ v := mul_nonneg (mul_nonneg hK.le hy₀.le) (zero_le_one.trans hlog₁)
  have hvz : v ≤ (z : ℝ) := Nat.le_ceil v
  have hzv : (z : ℝ) ≤ v + 1 := (Nat.ceil_lt_add_one hv₀).le
  have hyv : y ≤ v := by
    have h := (div_le_iff₀ hK).mp ((le_max_right 1 _).trans hlog)
    calc
      y ≤ (Real.log y * K) * y := le_mul_of_one_le_left hy₀.le h
      _ = v := by
        dsimp only [v]; ring
  have hz₀ : (1 : ℝ) < z := (by linarith only [hy₂] : 1 < y).trans_le (hyv.trans hvz)
  have hzpow : (z : ℝ) ≤ y ^ (1 + δ) := by
    rw [Real.rpow_add hy₀, Real.rpow_one]
    apply hzv.trans
    have h := mul_le_mul_of_nonneg_left hpow.le hy₀.le
    dsimp only [v]
    nlinarith only [h, hy₂, mul_nonneg hy₀.le (zero_le_one.trans hlog₁),
      mul_nonneg (mul_nonneg hK.le hy₀.le) (show 0 ≤ (1 : ℝ) by norm_num only)]
  have hzlog := Real.log_le_log (zero_lt_one.trans hz₀) hzpow
  rw [Real.log_rpow hy₀] at hzlog
  refine ⟨?_, ?_, ?_⟩
  · exact_mod_cast
      ((le_max_left (N : ℝ) _).trans ((le_max_right 2 _).trans hy)).trans (hyv.trans hvz)
  · rw [← mul_div_assoc]
    apply (le_div_iff₀ (Real.log_pos hz₀)).mpr
    calc
      y * Real.log z ≤ y * ((1 + δ) * Real.log y) := mul_le_mul_of_nonneg_left hzlog hy₀.le
      _ ≤ b * v := by
        dsimp only [v]
        have hh : 1 + δ ≤ b * K := by
          dsimp only [δ]; linarith only [hbK]
        nlinarith only [mul_le_mul_of_nonneg_right hh (mul_nonneg hy₀.le (zero_le_one.trans hlog₁))]
      _ ≤ _ := mul_le_mul_of_nonneg_left hvz hb.le
  · apply hzv.trans
    have h :=
      (div_le_iff₀ (sub_pos.mpr hKK')).mp
        ((le_max_right (N : ℝ) _).trans ((le_max_right 2 _).trans hy))
    have hh := mul_le_mul_of_nonneg_left hlog₁ (mul_nonneg hy₀.le (sub_nonneg.mpr hKK'.le))
    dsimp only [v]
    nlinarith only [h, hh]

/-- One explicit logarithmic threshold suffices for the scalar rounding
conditions. A quadratic Taylor lower bound absorbs the logarithm. -/
private theorem rounded_witness_scale_of_log {b K K' y : ℝ} (hK : 0 < K) (hbK : 1 < b * K)
    (hKK' : K < K') (N : ℕ) (hy : max 2 (max (N : ℝ) (1 / (K' - K))) ≤ y)
    (hlog : max (max 1 (1 / K)) (8 * (K + 1) / ((b * K - 1) / 2) ^ 2) ≤ Real.log y) :
    let z := ⌈K * y * Real.log y⌉₊
    N ≤ z ∧ y ≤ b * ((z : ℝ) / Real.log z) ∧ (z : ℝ) ≤ K' * y * Real.log y := by
  let δ := (b * K - 1) / 2
  have hδ : 0 < δ := half_pos (sub_pos.mpr hbK)
  have hlog₁ := (le_max_left (1 : ℝ) (1 / K)).trans ((le_max_left _ _).trans hlog)
  have hy₀ := (by norm_num only : (0 : ℝ) < 2).trans_le ((le_max_left _ _).trans hy)
  have hδL := (div_le_iff₀ (sq_pos_of_pos hδ)).mp ((le_max_right _ _).trans hlog)
  have hL := mul_le_mul_of_nonneg_right hδL (zero_le_one.trans hlog₁)
  have h :=
    Real.pow_div_factorial_le_exp (δ * Real.log y) (mul_nonneg hδ.le (zero_le_one.trans hlog₁)) 2
  norm_num only [Nat.factorial, Nat.cast_ofNat] at h
  apply rounded_witness_scale_at hK hbK hKK' N _ ((le_max_left _ _).trans hlog) hy
  change _ < y ^ δ
  rw [Real.rpow_def_of_pos hy₀, mul_comm (Real.log y)]
  have hmargin : 0 < (K + 1) * Real.log y :=
    mul_pos (by linarith only [hK]) (zero_lt_one.trans_le hlog₁)
  have hlogprod := mul_le_mul_of_nonneg_left hlog₁ (by linarith only [hK] : 0 ≤ K + 1)
  nlinarith only [h, hL, hmargin, hlogprod]

/-- For large real scales, rounding K times y log y preserves both the supply exponent
and the upper size budget whenever bK exceeds one and K is strictly below K'. -/
theorem eventually_rounded_witness_scale {b K K' : ℝ} (hK : 0 < K) (hbK : 1 < b * K) (hKK' : K < K')
    (N : ℕ) :
    ∀ᶠ y : ℝ in Filter.atTop,
      let z := ⌈K * y * Real.log y⌉₊
      N ≤ z ∧ y ≤ b * ((z : ℝ) / Real.log z) ∧ (z : ℝ) ≤ K' * y * Real.log y := by
  filter_upwards [Filter.eventually_ge_atTop (max 2 (max (N : ℝ) (1 / (K' - K)))),
    Real.tendsto_log_atTop.eventually_ge_atTop
      (max (max 1 (1 / K)) (8 * (K + 1) / ((b * K - 1) / 2) ^ 2))] with
    y hy hl
  exact rounded_witness_scale_of_log hK hbK hKK' N hy hl

/-- Strict entropy and cost margins at K survive rounding the seed scale to an integer.
The rounded scale eventually clears any fixed analytic threshold N. -/
theorem rounded_seed_of_strict_margins {a β K A : ℝ} (ha : 0 < a) (hβ : 0 < β) (hl : 1 < a * K)
    (hu : β * K < A) (N : ℕ) :
    ∀ᶠ y : ℝ in Filter.atTop,
      let z := ⌈K * y * Real.log y⌉₊
      N ≤ z ∧ y ≤ a * ((z : ℝ) / Real.log z) ∧ β * z < A * (y * Real.log y) := by
  have hK : 0 < K := pos_of_mul_pos_right (zero_lt_one.trans hl) ha.le
  obtain ⟨K', hKK', hU⟩ := exists_between ((lt_div_iff₀ hβ).mpr ((mul_comm K β) ▸ hu))
  filter_upwards [eventually_rounded_witness_scale hK hl hKK' N,
    Filter.eventually_gt_atTop (1 : ℝ)] with y hz hy
  obtain ⟨hN, hlow, hhigh⟩ := hz
  refine ⟨hN, hlow, (mul_le_mul_of_nonneg_left hhigh hβ.le).trans_lt ?_⟩
  rw [show β * (K' * y * Real.log y) = (K' * β) * (y * Real.log y) by ring]
  exact
    mul_lt_mul_of_pos_right ((lt_div_iff₀ hβ).mp hU)
      (mul_pos (zero_lt_one.trans hy) (Real.log_pos hy))

/-- Under GRH every coefficient above the reciprocal logarithm of the golden ratio
bounds a Carmichael witness by `exp(B^(A * log(log B)))` for all sufficiently large
base cutoffs. The witness exceeds the cutoff and passes every positive base through it. -/
theorem eventually_bounded_witness_GRH (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis)
    {A : ℝ} (hA : 1 / Real.log Real.goldenRatio < A) :
    ∀ᶠ B : ℕ in Filter.atTop,
      ∃ n : ℕ,
        B < n ∧
          (n : ℝ) ≤ Real.exp ((B : ℝ) ^ (A * Real.log (Real.log B))) ∧
          Nat.IsCarmichael n ∧
          ∀ a ∈ Finset.Icc 1 B, PrimeTest.StrongMillerRabinPass n (a : ZMod n) := by
  obtain ⟨r, hr, θ, α, η, K, ht, ht', hα, hα', hη, hlow, hhigh⟩ :=
    AnalyticNumberTheory.AGP.exists_grh_seed_parameters hA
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
  have hρ : 0 < ρ := add_pos (div_pos hr.1 ht) hη
  have hβ : 0 < β :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (by linarith only [ht']) hρ.le)
  obtain ⟨c, hβc, hc⟩ := exists_between ((lt_div_iff₀ hK).mpr hhigh : β < A / K)
  let ε := c - β
  have hε : 0 < ε := sub_pos.mpr hβc
  have hδ : 0 < ε / 3 := div_pos hε (by norm_num only)
  have htδ :=
    Real.tendsto_exp_atTop.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hδ)
  have hw := eventually_seed_witness_GRH hg hr.1 hr₁ hb (mul_lt_of_lt_one_left he hα') ht ht' hη hδ
  have hall :=
    hw.and
      ((AnalyticNumberTheory.AGP.eventually_seed_sieve_subexp (b := b) hρ.le hδ).and
        (htδ.eventually_ge_atTop 2))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hall
  have hcost : (β + ε) * K < A := by
    rw [show β + ε = c by
        dsimp only [ε]; ring]
    exact (lt_div_iff₀ hK).mp hc
  have hround := rounded_seed_of_strict_margins hb (add_pos hβ hε) hlow hcost N
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hlog.eventually hround, Filter.eventually_gt_atTop (0 : ℕ)] with B hB hpos
  let y := Real.log (B : ℝ)
  let z := ⌈K * y * Real.log y⌉₊
  obtain ⟨hz, hrate, hupper⟩ := hB
  obtain ⟨hwz, hY, htwo⟩ := hN z hz
  have hB₀ := Nat.cast_pos (α := ℝ) |>.mpr hpos
  have hfloor := Nat.le_floor ((Real.log_le_iff_le_exp hB₀).mp hrate)
  obtain ⟨n, hBn, hn, hcar, hpass⟩ :=
    seed_witness_double_exp_at (β := β) (a := b) (ρ := ρ) hε hβ.le hwz hY htwo B hfloor
  refine ⟨n, hBn, hn.trans ?_, hcar, hpass⟩
  rw [Real.rpow_def_of_pos hB₀]
  apply Real.exp_le_exp.mpr (Real.exp_le_exp.mpr ?_)
  change (β + ε) * (z : ℝ) ≤ y * (A * Real.log y)
  change (β + ε) * (z : ℝ) < A * (y * Real.log y) at hupper
  exact hupper.le.trans_eq (by ring)

/-- For the constants of the coefficient-2.08 construction,
`log y ≥ 10^12` suffices for the logarithmic rounding budget.
The remaining lower bound on `y` just ensures the chosen seed threshold
and absorbs the integer rounding in the upper budget. -/
theorem rounded_witness_208_at {y : ℝ} (N : ℕ) (hy : max (N : ℝ) 1000000 ≤ y)
    (hlog : 10 ^ 12 ≤ Real.log y) :
    let β : ℝ := 1 + (1 - 4999 / 10000) * ((3 / 8) / (4999 / 10000) + 1 / 100000)
    let a := β / (52 / 25) + 1 / 40000
    let K := (β / (52 / 25) + 1 / 80000)⁻¹
    let K' := (β / (52 / 25) + 1 / 160000)⁻¹
    let z := ⌈K * y * Real.log y⌉₊
    N ≤ z ∧ y ≤ a * ((z : ℝ) / Real.log z) ∧ (z : ℝ) ≤ K' * y * Real.log y := by
  dsimp only
  apply rounded_witness_scale_of_log (by norm_num only) (by norm_num only) (by norm_num only) N
  · apply max_le ((by norm_num only : (2 : ℝ) ≤ 1000000).trans ((le_max_right _ _).trans hy))
    apply max_le ((le_max_left _ _).trans hy)
    exact (by norm_num only : _ ≤ (1000000 : ℝ)).trans ((le_max_right _ _).trans hy)
  · exact (by norm_num only [max_le_iff, and_self] : _ ≤ (10 : ℝ) ^ 12).trans hlog

/-- Given the two exceptional-set theta estimates, the one-third
construction supplies witnesses through the selected factor count and
bounds their size by a double exponential in the primorial scale. -/
theorem eventually_third_witness_double_exp {ε : ℝ} (hε : 0 < ε) (D₂ : ℕ)
    (hfirst : ∀ᶠ z : ℕ in Filter.atTop, AnalyticNumberTheory.AGP.PrimorialDivisorTheta z)
    (hsecond : ∀ᶠ u : ℕ in Filter.atTop, AnalyticNumberTheory.AGP.SeedDivisorTheta u D₂) :
    ∀ᶠ z : ℕ in Filter.atTop,
      let β := 1 + (1 - 83 / 200) * ((1 / 3) / (83 / 200) + 1 / 100000)
      let s := ⌊Real.exp ((β / (231 / 100) + 1 / 80000) * (z / Real.log z))⌋₊
      ∀ B : ℕ,
        B ≤ s →
          ∃ n : ℕ,
            B < n ∧
              (n : ℝ) ≤ Real.exp (Real.exp ((β + ε) * (z : ℝ))) ∧
              Nat.IsCarmichael n ∧
              ∀ b ∈ Finset.Icc 1 B, PrimeTest.StrongMillerRabinPass n (b : ZMod n) := by
  let β : ℝ := 1 + (1 - 83 / 200) * ((1 / 3) / (83 / 200) + 1 / 100000)
  let a := β / (231 / 100) + 1 / 80000
  let η := ε / 3
  have hβ : 0 ≤ β := by norm_num only [β]
  have hη : 0 < η := div_pos hε (by norm_num only)
  have hR : 0 ≤ β + η + 1 := by linarith only [hβ, hη.le]
  have htwo :=
    (Real.tendsto_exp_atTop.comp
          (tendsto_natCast_atTop_atTop.const_mul_atTop hη)).eventually_ge_atTop
      (2 : ℝ)
  have hprimes := AnalyticNumberTheory.AGP.eventually_third_two_stage_primes hη hR D₂ hfirst hsecond
  filter_upwards [hprimes,
    AnalyticNumberTheory.AGP.eventually_floor_exp_scale_ge (b := a) (by norm_num only [a, β]),
    AnalyticNumberTheory.AGP.eventually_third_sieve_subexp hη, htwo] with z hprimes hz hY htwo
  exact
    seed_witness_double_exp_at (β := β) (a := a) (ρ := 200 / 249 + 1 / 100000) hε hβ
      (seed_bounded_witness_at hη hβ (by norm_num only) hz hprimes) hY htwo

/-- A witness at the largest base cutoff of each sufficiently large seed scale
supplies the coefficient-2.31 bound for all sufficiently large base cutoffs. -/
theorem bounded_witness_231_of_seed_scale
    (hseed :
      ∀ᶠ z : ℕ in Filter.atTop,
        let β : ℝ := 1 + (1 - 83 / 200) * ((1 / 3) / (83 / 200) + 1 / 100000)
        let s := ⌊Real.exp ((β / (231 / 100) + 1 / 80000) * (z / Real.log z))⌋₊
        ∃ n : ℕ,
          s < n ∧
            (n : ℝ) ≤ Real.exp (Real.exp ((β + 1 / 1000000) * (z : ℝ))) ∧
            Nat.IsCarmichael n ∧
            ∀ b ∈ Finset.Icc 1 s, PrimeTest.StrongMillerRabinPass n (b : ZMod n)) :
    ∀ᶠ B : ℕ in Filter.atTop,
      ∃ n : ℕ,
        B < n ∧
          (n : ℝ) ≤ Real.exp ((B : ℝ) ^ ((231 / 100) * Real.log (Real.log B))) ∧
          Nat.IsCarmichael n ∧
          ∀ b ∈ Finset.Icc 1 B, PrimeTest.StrongMillerRabinPass n (b : ZMod n) := by
  let β : ℝ := 1 + (1 - 83 / 200) * ((1 / 3) / (83 / 200) + 1 / 100000)
  let a := β / (231 / 100) + 1 / 80000
  let K := (β / (231 / 100) + 1 / 160000)⁻¹
  let K' := (β / (231 / 100) + 1 / 320000)⁻¹
  let ε : ℝ := 1 / 1000000
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hseed
  have hround :
    ∀ᶠ y : ℝ in Filter.atTop,
      let z := ⌈K * y * Real.log y⌉₊
      N ≤ z ∧ y ≤ a * ((z : ℝ) / Real.log z) ∧ (z : ℝ) ≤ K' * y * Real.log y := by
    have hK : 0 < K := by norm_num only [K, β]
    have hbK : 1 < a * K := by norm_num only [a, K, β]
    have hKK' : K < K' := by norm_num only [K, K', β]
    filter_upwards [Filter.eventually_ge_atTop (max 2 (max (N : ℝ) (1 / (K' - K)))),
      Real.tendsto_log_atTop.eventually_ge_atTop
        (max (max 1 (1 / K)) (8 * (K + 1) / ((a * K - 1) / 2) ^ 2))] with
      y hy hlog
    exact rounded_witness_scale_of_log hK hbK hKK' N hy hlog
  have ht : Filter.Tendsto (fun B : ℕ => Real.log (B : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually hround, ht.eventually_ge_atTop 1,
    Filter.eventually_ge_atTop (1 : ℕ)] with B hB hlog hB₁
  let y := Real.log (B : ℝ)
  let z := ⌈K * y * Real.log y⌉₊
  obtain ⟨hz, hs, hupper⟩ := hB
  have hB₀ : (0 : ℝ) < B := Nat.cast_pos.mpr (Nat.zero_lt_one.trans_le hB₁)
  have hBexp : (B : ℝ) ≤ Real.exp (a * ((z : ℝ) / Real.log z)) := (Real.log_le_iff_le_exp hB₀).mp hs
  have hBfloor := (Nat.le_floor_iff (Real.exp_pos _).le).mpr hBexp
  obtain ⟨n, hBn, hn, hcar, hpass⟩ := hN z hz
  have hcoef : (β + ε) * K' ≤ (231 / 100 : ℝ) := by norm_num only [β, ε, K']
  have hprod : 0 ≤ y * Real.log y := mul_nonneg (zero_le_one.trans hlog) (Real.log_nonneg hlog)
  have hbound : (β + ε) * (z : ℝ) ≤ (231 / 100 : ℝ) * Real.log y * y := by
    change (z : ℝ) ≤ K' * y * Real.log y at hupper
    calc
      _ ≤ (β + ε) * (K' * y * Real.log y) :=
        mul_le_mul_of_nonneg_left hupper (by norm_num only [β, ε])
      _ = ((β + ε) * K') * (y * Real.log y) := by ring
      _ ≤ (231 / 100 : ℝ) * (y * Real.log y) := mul_le_mul_of_nonneg_right hcoef hprod
      _ = _ := by ring
  refine
    ⟨n, hBfloor.trans_lt hBn, hn.trans ?_, hcar, fun b hb ↦
      hpass b
        (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hb).1, (Finset.mem_Icc.mp hb).2.trans hBfloor⟩)⟩
  rw [Real.rpow_def_of_pos hB₀]
  exact Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (hbound.trans_eq (mul_comm _ y)))

/-- A selected multiplier set at each sufficiently large seed scale yields the
coefficient-2.31 bound when its prime-pair count exceeds the signature threshold
and the same seed satisfies the logarithmic size budget. -/
theorem bounded_witness_231_of_selected_pairs
    (hseed :
      ∀ᶠ z : ℕ in Filter.atTop,
        let β : ℝ := 1 + (1 - 83 / 200) * ((1 / 3) / (83 / 200) + 1 / 100000)
        let s := ⌊Real.exp ((β / (231 / 100) + 1 / 80000) * (z / Real.log z))⌋₊
        ∃ L u q : ℕ,
          ∃ K : Finset ℕ,
            let M := ⌊(ArithmeticFunction.carmichael L : ℝ) * Real.log L⌋₊
            2 < L ∧
              3 ≤ ArithmeticFunction.carmichael L ∧
              s ≤ q ∧
              (∀ p ∈ L.primeFactors, p ≤ q) ∧
              K ⊆
                (AnalyticNumberTheory.AGP.positiveCoprimeParameters L (u ^ 3)).filter
                  (fun k ↦ k % 4 = 2) ∧
              K.card * (2 ^ Nat.primeCounting s * M) <
                ∑ d ∈ AnalyticNumberTheory.AGP.largeRestrictedDivisors L (u ^ 2) q,
                  (K.filter (fun k ↦ Nat.Prime (d * k + 1))).card ∧
              ((M + 1 : ℕ) : ℝ) * Real.log ((u ^ 5 : ℕ) : ℝ) ≤
                Real.exp ((β + 1 / 1000000) * (z : ℝ))) :
    ∀ᶠ B : ℕ in Filter.atTop,
      ∃ n : ℕ,
        B < n ∧
          (n : ℝ) ≤ Real.exp ((B : ℝ) ^ ((231 / 100) * Real.log (Real.log B))) ∧
          Nat.IsCarmichael n ∧
          ∀ b ∈ Finset.Icc 1 B, PrimeTest.StrongMillerRabinPass n (b : ZMod n) := by
  apply bounded_witness_231_of_seed_scale
  filter_upwards [hseed] with z hz
  obtain ⟨L, u, q, K, hL, hlam, hs, hf, hK, hc, hlog⟩ := hz
  obtain ⟨n, hn, hsize, hcar, hpass⟩ := bounded_witness_of_selected_pairs hL hlam hs hf K hK hc
  refine ⟨n, hn, ?_, hcar, hpass⟩
  have hnpos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hn)
  apply (Real.log_le_iff_le_exp hnpos).mp
  have h := Real.log_le_log hnpos (Nat.cast_le.mpr hsize)
  rw [Nat.cast_pow, Real.log_pow] at h
  exact h.trans hlog

/-- A squarefree modulus larger than six has a prime factor greater than three,
whose predecessor divides the Carmichael exponent. -/
private theorem three_le_seed_exponent {L : ℕ} (hsq : Squarefree L) (hL : 6 < L)
    (hpos : 0 < ArithmeticFunction.carmichael L) : 3 ≤ ArithmeticFunction.carmichael L := by
  by_contra hn
  have hsub : L.primeFactors ⊆ ({2, 3} : Finset ℕ) := by
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hd := ArithmeticFunction.carmichael_dvd (Nat.dvd_of_mem_primeFactors hp)
    rw [ArithmeticFunction.carmichael_of_prime hpr] at hd
    have hle := Nat.le_of_dvd hpos hd
    have hlo := hpr.two_le
    simp only [Finset.mem_insert, Finset.mem_singleton]
    have hhi : p ≤ 3 := Nat.le_of_pred_lt (hle.trans_lt (Nat.lt_of_not_ge hn))
    exact
      (Nat.eq_or_lt_of_le hlo).elim (fun h ↦ Or.inl h.symm) (fun h ↦ Or.inr (Nat.le_antisymm hhi h))
  have hd := Finset.prod_dvd_prod_of_subset _ _ id hsub
  simp only [id_eq] at hd
  rw [Nat.prod_primeFactors_of_squarefree hsq] at hd
  exact (not_le_of_gt hL) (Nat.le_of_dvd (by decide : 0 < 6) (hd.trans (by decide)))

/-- For positive a and N, the least positive multiple of N divisible by a is their lcm.
Thus a positive multiplier at most C exists exactly when the lcm is at most C times N. -/
theorem seed_multiplier_iff_lcm_le {a N C : ℕ} (ha : 0 < a) (hN : 0 < N) :
    (∃ k : ℕ, 0 < k ∧ k ≤ C ∧ a ∣ k * N) ↔ Nat.lcm a N ≤ C * N := by
  constructor
  · rintro ⟨k, hk, hC, hd⟩
    exact
      (Nat.le_of_dvd (Nat.mul_pos hk hN) (Nat.lcm_dvd hd (dvd_mul_left N k))).trans
        (Nat.mul_le_mul_right N hC)
  · intro h
    obtain ⟨k, he⟩ := Nat.dvd_lcm_right a N
    rw [Nat.mul_comm N k] at he
    have hp := Nat.lcm_pos ha hN
    rw [he] at h hp
    exact
      ⟨k, Nat.pos_of_mul_pos_right hp, Nat.le_of_mul_le_mul_right h hN, he ▸ Nat.dvd_lcm_left a N⟩

/-- At the rounded third-divisor scale, the primorial divisibility and seed factor
bounds supply the size budget for the same modulus on which prime pairs are counted. -/
theorem bounded_witness_231_of_seed_pairs
    (hseed :
      ∀ᶠ z : ℕ in Filter.atTop,
        let N := (NumberTheory.PrimeProducts.primeSetLE z).prod id
        let X := Real.exp ((200 / 249 + 1 / 100000) * (z : ℝ))
        let β : ℝ := 1 + (1 - 83 / 200) * ((1 / 3) / (83 / 200) + 1 / 100000)
        let s := ⌊Real.exp ((β / (231 / 100) + 1 / 80000) * (z / Real.log z))⌋₊
        let u := ⌈Real.sqrt ((⌊X⌋₊ : ℕ) : ℝ)⌉₊ ^ s
        let q := max s ⌊X⌋₊
        ∃ L : ℕ,
          ∃ K : Finset ℕ,
            let M := ⌊(ArithmeticFunction.carmichael L : ℝ) * Real.log L⌋₊
            Nat.lcm (ArithmeticFunction.carmichael L) N ≤ ⌈X ^ (1 - 83 / 200 : ℝ)⌉₊ * N ∧
              Squarefree L ∧
              (L.primeFactors.card : ℝ) ≤
                Real.exp ((β / (231 / 100) + 1 / 40000) * (z / Real.log z)) ∧
              (∀ p ∈ L.primeFactors, (p : ℝ) ≤ X) ∧
              K ⊆
                (AnalyticNumberTheory.AGP.positiveCoprimeParameters L (u ^ 3)).filter
                  (fun k ↦ k % 4 = 2) ∧
              K.card * (2 ^ Nat.primeCounting s * M) <
                ∑ d ∈ AnalyticNumberTheory.AGP.largeRestrictedDivisors L (u ^ 2) q,
                  (K.filter (fun k ↦ Nat.Prime (d * k + 1))).card) :
    ∀ᶠ B : ℕ in Filter.atTop,
      ∃ n : ℕ,
        B < n ∧
          (n : ℝ) ≤ Real.exp ((B : ℝ) ^ ((231 / 100) * Real.log (Real.log B))) ∧
          Nat.IsCarmichael n ∧
          ∀ b ∈ Finset.Icc 1 B, PrimeTest.StrongMillerRabinPass n (b : ZMod n) := by
  apply bounded_witness_231_of_selected_pairs
  have hg :=
    (Real.tendsto_exp_atTop.comp
          (tendsto_natCast_atTop_atTop.const_mul_atTop
            (by norm_num only : (0 : ℝ) < 200 / 249 + 1 / 100000))).eventually_ge_atTop
      (6 : ℝ)
  filter_upwards [hg, hseed,
    AnalyticNumberTheory.AGP.eventually_third_seed_size_budget
      (by norm_num only : (0 : ℝ) < 1 / 1000000)] with
    z hX hz hbudget
  obtain ⟨L, K, hlcm, hsq, hcard, hp, hK, hc⟩ := hz
  have hpos :=
    Nat.pos_of_dvd_of_pos (ArithmeticFunction.carmichael_dvd_totient L)
      (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hsq.ne_zero))
  obtain ⟨k, hk, hcut, hd⟩ :=
    (seed_multiplier_iff_lcm_le hpos (NumberTheory.PrimeProducts.primeProductLE_pos z)).mpr hlcm
  change (6 : ℝ) ≤ Real.exp ((200 / 249 + 1 / 100000) * (z : ℝ)) at hX
  have hbig : 6 < L := by
    by_contra! hsmall
    have he : ∀ u q : ℕ, 6 ≤ q → AnalyticNumberTheory.AGP.largeRestrictedDivisors L u q = ∅ := by
      intro u q hq
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro d hdv
      have hm := (AnalyticNumberTheory.AGP.mem_largeRestrictedDivisors hsq.ne_zero).mp hdv
      exact
        (not_lt_of_ge
            ((Nat.le_of_dvd (Nat.pos_of_ne_zero hsq.ne_zero) hm.1).trans (hsmall.trans hq)))
          hm.2.2
    rw [he _ _ ((Nat.le_floor hX).trans (le_max_right _ _)), Finset.sum_empty] at hc
    exact Nat.not_lt_zero _ hc
  have hlam := three_le_seed_exponent hsq hbig hpos
  have hL := (by decide : 2 < 6).trans hbig
  exact
    ⟨L, _, _, K, hL, hlam, le_max_left _ _, fun p h ↦
      (Nat.le_floor (hp p h)).trans (le_max_right _ _), hK, hc, hbudget k L hk hcut hd hsq hcard hp⟩

/-- If the two required theta bounds hold outside bounded exceptional
sets, every sufficiently large base cutoff has a Carmichael witness
bounded by `exp(B^(2.31 * log log B))`. Round the primorial scale using
the strict slack between the seed and selected-factor exponents. -/
theorem eventually_bounded_witness_231 (D₂ : ℕ)
    (hfirst : ∀ᶠ z : ℕ in Filter.atTop, AnalyticNumberTheory.AGP.PrimorialDivisorTheta z)
    (hsecond : ∀ᶠ u : ℕ in Filter.atTop, AnalyticNumberTheory.AGP.SeedDivisorTheta u D₂) :
    ∀ᶠ B : ℕ in Filter.atTop,
      ∃ n : ℕ,
        B < n ∧
          (n : ℝ) ≤ Real.exp ((B : ℝ) ^ ((231 / 100) * Real.log (Real.log B))) ∧
          Nat.IsCarmichael n ∧
          ∀ b ∈ Finset.Icc 1 B, PrimeTest.StrongMillerRabinPass n (b : ZMod n) := by
  apply bounded_witness_231_of_seed_scale
  filter_upwards [eventually_third_witness_double_exp (ε := 1 / 1000000) (by norm_num only) D₂
      hfirst hsecond] with
    z hz
  exact hz _ le_rfl

/-- A common distribution window yields both eventual divisor estimates used at the
one-third scale. The exceptional sets can vary between the two stages. -/
theorem divisor_estimates_of_theta_window (D : ℕ)
    (hθ :
      ∀ᶠ X : ℝ in Filter.atTop,
        ∃ E : Finset ℕ,
          E.card ≤ D ∧
            (∀ e ∈ E, 1 < e) ∧
            (∀ e ∈ E, ¬e ∣ 4) ∧ AnalyticNumberTheory.AGP.ThetaOutsideWindow (83 / 200) X E) :
    (∀ᶠ z : ℕ in Filter.atTop, AnalyticNumberTheory.AGP.PrimorialDivisorTheta z) ∧
      ∀ᶠ u : ℕ in Filter.atTop, AnalyticNumberTheory.AGP.SeedDivisorTheta u D := by
  constructor
  · have hX :
      Filter.Tendsto (fun z : ℕ ↦ Real.exp ((200 / 249 + 1 / 100000) * (z : ℝ))) Filter.atTop
        Filter.atTop :=
      Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num only))
    filter_upwards [hX.eventually hθ, hX.eventually_ge_atTop (1 : ℝ),
      AnalyticNumberTheory.AGP.eventually_fixed_exception_cost D,
      Filter.eventually_ge_atTop (2 : ℕ)] with z hθz hXz hc hz
    obtain ⟨E, hcard, he, _, heθ⟩ := hθz
    refine
      ⟨E, 0, hc E hcard, he, ?_, fun _ hd _ _ hdX hav ↦
        AnalyticNumberTheory.AGP.divisor_theta_of_window hXz heθ hd hdX hav⟩
    rw [Nat.cast_zero, zero_add]
    exact
      Real.one_le_exp
        (mul_nonneg (by norm_num only)
          (div_nonneg (Nat.cast_nonneg z)
            (Real.log_nonneg (Nat.one_le_cast.mpr ((by decide : 1 ≤ 2).trans hz)))))
  · have hu : Filter.Tendsto (fun u : ℕ ↦ (u : ℝ)) Filter.atTop Filter.atTop :=
      tendsto_natCast_atTop_atTop
    have hU := ((tendsto_rpow_atTop (by norm_num only : (0 : ℝ) < 5)).comp hu)
    have hpow :=
      ((tendsto_rpow_atTop (by norm_num only : (0 : ℝ) < 5 * (83 / 200 : ℝ) - 2)).comp
            hu).eventually_ge_atTop
        (4 : ℝ)
    have hθu :
      ∀ᶠ u : ℕ in Filter.atTop,
        ∃ E : Finset ℕ,
          E.card ≤ D ∧
            (∀ e ∈ E, 1 < e) ∧
            (∀ e ∈ E, ¬e ∣ 4) ∧
            AnalyticNumberTheory.AGP.ThetaOutsideWindow (83 / 200) ((u : ℝ) ^ 5) E := by
      simpa only [Function.comp_apply, ← Real.rpow_natCast, Nat.cast_ofNat] using hU.eventually hθ
    filter_upwards [hu.eventually_ge_atTop (1 : ℝ), hpow, hθu] with u hu₁ hup hθu
    obtain ⟨E, hcard, he, he₄, heθ⟩ := hθu
    intro _ s _ _ _ _ _ _ _
    refine ⟨E, hcard, he, he₄, ?_⟩
    intro d _ hd hdu hav hd4
    exact
      AnalyticNumberTheory.AGP.four_fifth_theta_of_window (by norm_num only) hu₁ hup heθ
        ((Nat.zero_le ⌊Real.exp (s : ℝ)⌋₊).trans_lt hd) hdu hav
        (AnalyticNumberTheory.AGP.progressionCoprimeResidue_spec d 4 3 hd4 (by decide)).2.2

/-- A single eventual distribution estimate on cutoff windows at
exponent `83/200` supplies both stages of the coefficient-2.31 witness.
Each window admits its own exceptional set of uniformly bounded size. -/
theorem eventually_bounded_witness_231_of_window (D : ℕ)
    (hθ :
      ∀ᶠ X : ℝ in Filter.atTop,
        ∃ E : Finset ℕ,
          E.card ≤ D ∧
            (∀ e ∈ E, 1 < e) ∧
            (∀ e ∈ E, ¬e ∣ 4) ∧ AnalyticNumberTheory.AGP.ThetaOutsideWindow (83 / 200) X E) :
    ∀ᶠ B : ℕ in Filter.atTop,
      ∃ n : ℕ,
        B < n ∧
          (n : ℝ) ≤ Real.exp ((B : ℝ) ^ ((231 / 100) * Real.log (Real.log B))) ∧
          Nat.IsCarmichael n ∧
          ∀ b ∈ Finset.Icc 1 B, PrimeTest.StrongMillerRabinPass n (b : ZMod n) := by
  obtain ⟨hfirst, hsecond⟩ := divisor_estimates_of_theta_window D hθ
  exact eventually_bounded_witness_231 D hfirst hsecond

/-- A level-wise log-free zero density estimate of exponent `2401/1000`
implies that, for every sufficiently large bound `B`, there is a Carmichael
number of size at most `exp (B^(2.31 log log B))` passing every base from
one through `B`. The density estimate supplies a common exceptional set
throughout each distribution window, which the construction avoids. -/
theorem eventually_bounded_witness_231_of_density {C : ℝ} (hC : 0 ≤ C)
    (hdensity : AnalyticNumberTheory.AGP.LevelDensity231 C) :
    ∀ᶠ B : ℕ in Filter.atTop,
      ∃ n : ℕ,
        B < n ∧
          (n : ℝ) ≤ Real.exp ((B : ℝ) ^ ((231 / 100) * Real.log (Real.log B))) ∧
          Nat.IsCarmichael n ∧
          ∀ b ∈ Finset.Icc 1 B, PrimeTest.StrongMillerRabinPass n (b : ZMod n) := by
  obtain ⟨D, hwindow⟩ := AnalyticNumberTheory.AGP.eventually_theta_window_231 hC hdensity
  exact eventually_bounded_witness_231_of_window D hwindow

/-- A relative Mangoldt lower bound on the coupled cutoff window gives
the coefficient-2.31 witness. Removal of prime powers preserves the
exceptional set and gives the half-main-term theta bound used by the sieve. -/
theorem eventually_bounded_witness_231_of_psi (D : ℕ)
    (hψ :
      ∀ᶠ X : ℝ in Filter.atTop,
        ∃ E : Finset ℕ,
          E.card ≤ D ∧
            (∀ e ∈ E, 1 < e) ∧
            (∀ e ∈ E, ¬e ∣ 4) ∧ AnalyticNumberTheory.AGP.PsiOutsideWindow (83 / 200) X E) :
    ∀ᶠ B : ℕ in Filter.atTop,
      ∃ n : ℕ,
        B < n ∧
          (n : ℝ) ≤ Real.exp ((B : ℝ) ^ ((231 / 100) * Real.log (Real.log B))) ∧
          Nat.IsCarmichael n ∧
          ∀ b ∈ Finset.Icc 1 B, PrimeTest.StrongMillerRabinPass n (b : ZMod n) := by
  apply eventually_bounded_witness_231_of_window D
  filter_upwards [hψ,
    AnalyticNumberTheory.AGP.eventually_theta_of_psi_window (α := 83 / 200) (by norm_num only)] with
    X hX htransfer
  obtain ⟨E, hcard, he, he₄, hψE⟩ := hX
  exact ⟨E, hcard, he, he₄, htransfer E hψE⟩

/-- A uniform progression theta lower bound at exponent `4999/10000`
gives a Carmichael number passing every positive base at most `B`, for
every sufficiently large `B`. The rounded scale preserves coefficient
`2.08` in the exponent of `B`. -/
theorem eventually_bounded_witness_208
    (hθ :
      ∀ᶠ y : ℝ in Filter.atTop,
        ∀ d a : ℕ,
          0 < d →
            (d : ℝ) ≤ y ^ (4999 / 10000 : ℝ) →
            a.Coprime d →
            y / (2 * (d.totient : ℝ)) ≤ AnalyticNumberTheory.AGP.thetaInProgressionReal y d a) :
    ∀ᶠ B : ℕ in Filter.atTop,
      ∃ n : ℕ,
        B < n ∧
          (n : ℝ) ≤ Real.exp ((B : ℝ) ^ ((52 / 25) * Real.log (Real.log B))) ∧
          Nat.IsCarmichael n ∧
          ∀ b ∈ Finset.Icc 1 B, PrimeTest.StrongMillerRabinPass n (b : ZMod n) := by
  let β : ℝ := 1 + (1 - 4999 / 10000) * ((3 / 8) / (4999 / 10000) + 1 / 100000)
  let a := β / (52 / 25) + 1 / 40000
  let K := (β / (52 / 25) + 1 / 80000)⁻¹
  let K' := (β / (52 / 25) + 1 / 160000)⁻¹
  let ε : ℝ := 1 / 100000
  obtain ⟨N, hN⟩ :=
    Filter.eventually_atTop.mp
      (eventually_eighths_witness_double_exp (ε := ε) (by norm_num only [ε]) hθ)
  have hround :
    ∀ᶠ y : ℝ in Filter.atTop,
      let z := ⌈K * y * Real.log y⌉₊
      N ≤ z ∧ y ≤ a * ((z : ℝ) / Real.log z) ∧ (z : ℝ) ≤ K' * y * Real.log y := by
    filter_upwards [Filter.eventually_ge_atTop (max (N : ℝ) 1000000),
      Real.tendsto_log_atTop.eventually_ge_atTop ((10 : ℝ) ^ 12)] with y hy hlog
    exact rounded_witness_208_at N hy hlog
  have ht : Filter.Tendsto (fun B : ℕ => Real.log (B : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually hround, ht.eventually_ge_atTop 1,
    Filter.eventually_ge_atTop (1 : ℕ)] with B hB hlog hB₁
  let y := Real.log (B : ℝ)
  let z := ⌈K * y * Real.log y⌉₊
  obtain ⟨hz, hs, hupper⟩ := hB
  have hB₀ : (0 : ℝ) < B := Nat.cast_pos.mpr (Nat.zero_lt_one.trans_le hB₁)
  have hBexp : (B : ℝ) ≤ Real.exp (a * ((z : ℝ) / Real.log z)) := (Real.log_le_iff_le_exp hB₀).mp hs
  have hBfloor := (Nat.le_floor_iff (Real.exp_pos _).le).mpr hBexp
  obtain ⟨n, hBn, hn, hcar, hpass⟩ := hN z hz B hBfloor
  have hcoef : (β + ε) * K' ≤ (52 / 25 : ℝ) := by norm_num only [β, ε, K']
  have hprod : 0 ≤ y * Real.log y := mul_nonneg (zero_le_one.trans hlog) (Real.log_nonneg hlog)
  have hbound : (β + ε) * (z : ℝ) ≤ (52 / 25 : ℝ) * Real.log y * y := by
    change (z : ℝ) ≤ K' * y * Real.log y at hupper
    calc
      _ ≤ (β + ε) * (K' * y * Real.log y) :=
        mul_le_mul_of_nonneg_left hupper (by norm_num only [β, ε])
      _ = ((β + ε) * K') * (y * Real.log y) := by ring
      _ ≤ (52 / 25 : ℝ) * (y * Real.log y) := mul_le_mul_of_nonneg_right hcoef hprod
      _ = _ := by ring
  refine ⟨n, hBn, hn.trans ?_, hcar, hpass⟩
  rw [Real.rpow_def_of_pos hB₀]
  exact Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (hbound.trans_eq (mul_comm _ y)))

/-- Under GRH, if `B > 0` and `log log B ≥ 10^19`, rounding a primorial
scale gives a Carmichael number above `B` bounded by
`exp(B^(2.08 * log log B))` that passes all positive bases through `B`. -/
theorem bounded_witness_208_at_GRH (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis)
    {B : ℕ} (hB : 0 < B) (hlog : 10000000000000000000 ≤ Real.log (Real.log B)) :
    ∃ n : ℕ,
      B < n ∧
        (n : ℝ) ≤ Real.exp ((B : ℝ) ^ ((52 / 25) * Real.log (Real.log B))) ∧
        Nat.IsCarmichael n ∧
        ∀ b ∈ Finset.Icc 1 B, PrimeTest.StrongMillerRabinPass n (b : ZMod n) := by
  let y := Real.log (B : ℝ)
  let β : ℝ := 1 + (1 - 4999 / 10000) * ((3 / 8) / (4999 / 10000) + 1 / 100000)
  let a := β / (52 / 25) + 1 / 40000
  let K := (β / (52 / 25) + 1 / 80000)⁻¹
  let K' := (β / (52 / 25) + 1 / 160000)⁻¹
  let ε : ℝ := 1 / 100000
  let z := ⌈K * y * Real.log y⌉₊
  have hB₀ : (0 : ℝ) < B := Nat.cast_pos.mpr hB
  have hy₀ : 0 < y := by
    have hB₁ : 1 ≤ (B : ℝ) := by exact_mod_cast hB
    exact
      lt_of_le_of_ne (Real.log_nonneg hB₁)
        (fun he ↦ by
          have hz : y = 0 := he.symm
          rw [show Real.log (B : ℝ) = y from rfl, hz, Real.log_zero] at hlog
          linarith only [hlog])
  have hy : (1000000 : ℝ) ≤ y := by
    have h := Real.log_le_sub_one_of_pos hy₀
    change 10000000000000000000 ≤ Real.log y at hlog
    linarith only [hlog, h]
  obtain ⟨hz, hs, hupper⟩ :=
    rounded_witness_208_at 5 (max_le ((by norm_num only : (5 : ℝ) ≤ 1000000).trans hy) hy)
      ((by norm_num only : (10 : ℝ) ^ 12 ≤ 10000000000000000000).trans hlog)
  have hlog₁ : 1 ≤ Real.log y := (by norm_num only : (1 : ℝ) ≤ 10000000000000000000).trans hlog
  have hyz : y ≤ (z : ℝ) :=
    (le_mul_of_one_le_right hy₀.le hlog₁).trans
      ((mul_le_mul_of_nonneg_right
            (le_mul_of_one_le_left hy₀.le (show 1 ≤ K by norm_num only [K, β]))
            (zero_le_one.trans hlog₁)).trans
        (Nat.le_ceil _))
  have hzLog := hlog.trans (Real.log_le_log hy₀ hyz)
  have htwo : 2 ≤ Real.exp (ε / 3 * (z : ℝ)) := by
    have h := Real.add_one_le_exp (ε / 3 * (z : ℝ))
    dsimp only [ε] at h
    linarith only [hy, hyz, h]
  have hη : ε / 3 = (1 / 300000 : ℝ) := by norm_num only [ε]
  have hY :=
    AnalyticNumberTheory.AGP.eighths_sieve_subexp_208 hz
      ((by norm_num only : (1000000 : ℝ) ≤ 10000000000000000000).trans hzLog)
  have hw :=
    eighths_witness_double_exp_at (ε := ε) (by norm_num only [ε])
      (by simpa only [hη] using eighths_bounded_witness_at_GRH hg hz hzLog)
      (by simpa only [hη] using hY) htwo
  have hBfloor := (Nat.le_floor_iff (Real.exp_pos _).le).mpr ((Real.log_le_iff_le_exp hB₀).mp hs)
  obtain ⟨n, hBn, hn, hcar, hpass⟩ := hw B hBfloor
  have hcoef : (β + ε) * K' ≤ (52 / 25 : ℝ) := by norm_num only [β, ε, K']
  have hprod : 0 ≤ y * Real.log y := mul_nonneg hy₀.le (zero_le_one.trans hlog₁)
  have hbound : (β + ε) * (z : ℝ) ≤ (52 / 25 : ℝ) * Real.log y * y := by
    change (z : ℝ) ≤ K' * y * Real.log y at hupper
    calc
      _ ≤ (β + ε) * (K' * y * Real.log y) :=
        mul_le_mul_of_nonneg_left hupper (by norm_num only [β, ε])
      _ = ((β + ε) * K') * (y * Real.log y) := by ring
      _ ≤ (52 / 25 : ℝ) * (y * Real.log y) := mul_le_mul_of_nonneg_right hcoef hprod
      _ = _ := by ring
  refine ⟨n, hBn, hn.trans ?_, hcar, hpass⟩
  rw [Real.rpow_def_of_pos hB₀]
  exact Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (hbound.trans_eq (mul_comm _ y)))

/-- Under GRH, for every sufficiently large base cutoff `B`, there is a
Carmichael number above `B` and at most `exp(B^(2.08 * log log B))`
passing strong Miller–Rabin at every positive base through `B`. The
uniform theta input follows from GRH at distribution exponent `4999/10000`. -/
theorem eventually_bounded_witness_208_GRH
    (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) :
    ∀ᶠ B : ℕ in Filter.atTop,
      ∃ n : ℕ,
        B < n ∧
          (n : ℝ) ≤ Real.exp ((B : ℝ) ^ ((52 / 25) * Real.log (Real.log B))) ∧
          Nat.IsCarmichael n ∧
          ∀ b ∈ Finset.Icc 1 B, PrimeTest.StrongMillerRabinPass n (b : ZMod n) := by
  have hlog := Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [hlog.eventually_ge_atTop (10000000000000000000 : ℝ),
    Filter.eventually_gt_atTop (0 : ℕ)] with B hB hpos
  exact bounded_witness_208_at_GRH hg hpos hB

/-- Construct a bounded Carmichael witness from a raw progression prime
set. The size requirement pays for the actual forbidden union before
applying the common-signature construction to the remaining primes. -/
theorem bounded_witness_of_forbidden_count {C Y L k : ℕ} {W P : Finset ℕ} (hL : 2 < L)
    (hlam : 3 ≤ ArithmeticFunction.carmichael L) (hkL : k.Coprime L) (hW : ∀ b ∈ W, 0 < b)
    (hp : ∀ p ∈ P, Nat.Prime p ∧ p ≤ Y ∧ p % 4 = 3 ∧ ∃ d, d ∣ L ∧ p = d * k + 1)
    (hsize :
      2 ^ W.card * ⌊(ArithmeticFunction.carmichael L : ℝ) * Real.log (L : ℝ)⌋₊ +
          (AnalyticNumberTheory.AGP.forbiddenWitnessPrimes L W C).card <
        P.card) :
    ∃ n : ℕ,
      C < n ∧
        n ≤ Y ^ (⌊(ArithmeticFunction.carmichael L : ℝ) * Real.log (L : ℝ)⌋₊ + 1) ∧
        Nat.IsCarmichael n ∧ ∀ b ∈ W, PrimeTest.StrongMillerRabinPass n (b : ZMod n) := by
  obtain ⟨P', hP', hcard, hgood⟩ :=
    AnalyticNumberTheory.AGP.filter_forbidden_witness_primes (Nat.zero_lt_two.trans hL).ne' hW
      (fun p hpP => (hp p hpP).1) hsize
  let : NeZero L := ⟨(Nat.zero_lt_two.trans hL).ne'⟩
  let : NeZero (ArithmeticFunction.carmichael L) := ⟨((by decide : 0 < 3).trans_le hlam).ne'⟩
  obtain ⟨U, hU, hU₂, hUbound, hcar, hpass⟩ :=
    exists_bounded_carmichael_subset L hL hlam W P' k hkL (fun p hpP => (hp p (hP' hpP)).1)
      (fun p hpP => (hgood p hpP).2.1) (fun p hpP => (hp p (hP' hpP)).2.2.2)
      (fun p hpP => (hp p (hP' hpP)).2.2.1) hW (fun p hpP => (hgood p hpP).2.2) hcard
  have hprod :=
    product_between_of_card ((by decide : 0 < 2).trans_le hU₂) hUbound
      (fun p hpU => (hp p (hP' (hU hpU))).1) (fun p hpU => (hgood p (hU hpU)).1)
      (fun p hpU => (hp p (hP' (hU hpU))).2.1)
  exact ⟨_, hprod.1, hprod.2, hcar, hpass⟩

/-- With the exact seed size `s`, count all positive eligible divisors and
pay for forbidden primes only after prime extraction. The output uses the
uniform seed scale `R*s*log(R+1)` to bound the number of selected factors. -/
theorem bounded_witness_of_exact_seed (S E W : Finset ℕ) {C s M R X : ℕ} (hs : 0 < s) (hM : 0 < M)
    (hMR : M ≤ R) (hX : 2 ^ 56 ≤ X) (hRX : R + 1 ≤ X) (hsize : (R + 1) ^ s ≤ X ^ 2)
    (hprime : ∀ p ∈ S, p.Prime) (hprev : ∀ p ∈ S, p - 1 ∣ M)
    (hcount : s + Nat.primeCounting (60 * s) ≤ S.card) (hW : ∀ b ∈ W, 0 < b) (hE : ∀ e ∈ E, 1 < e)
    (hE4 : ∀ e ∈ E, ¬e ∣ 4)
    (hθ :
      ∀ d : ℕ,
        0 < d →
          d ≤ X ^ 2 →
          (∀ e ∈ E, ¬e ∣ d * 4) →
          ∀ hd4 : d.Coprime 4,
            ((d * X ^ 3 : ℕ) : ℝ) / (2 * ((d * 4).totient : ℝ)) ≤
              AnalyticNumberTheory.AGP.thetaInProgressionReal ((d * X ^ 3 : ℕ) : ℝ) (d * 4)
                (AnalyticNumberTheory.AGP.progressionCoprimeResidue d 4 3 hd4)) :
    let H := (R : ℝ) * ((s : ℝ) * Real.log ((R + 1 : ℕ) : ℝ))
    let T := 2 ^ W.card * ⌊H⌋₊ + (Nat.primeCounting C + s + (W.biUnion Nat.primeFactors).card)
    16 * (T : ℝ) * Real.log ((X ^ 5 : ℕ) : ℝ) + 1 < ((2 ^ (s - E.card) : ℕ) : ℝ) →
      ∃ n : ℕ,
        C < n ∧
          n ≤ (X ^ 5) ^ (⌊H⌋₊ + 1) ∧
          Nat.IsCarmichael n ∧ ∀ b ∈ W, PrimeTest.StrongMillerRabinPass n (b : ZMod n) := by
  dsimp only
  intro hmargin
  let H := (R : ℝ) * ((s : ℝ) * Real.log ((R + 1 : ℕ) : ℝ))
  let T := 2 ^ W.card * ⌊H⌋₊ + (Nat.primeCounting C + s + (W.biUnion Nat.primeFactors).card)
  obtain ⟨L, hL, hlam, hω, _, _, hlamR, hLR, _, k, hk, P, hP, hp⟩ :=
    AnalyticNumberTheory.AGP.exists_primes_of_exact_seed S E (q := 0) (T := T) hs hM hMR hX hRX
      hsize hprime hprev hcount hE hE4 hθ (by simpa only [Nat.cast_zero, zero_add] using hmargin)
  have hlog : Real.log (L : ℝ) ≤ (s : ℝ) * Real.log ((R + 1 : ℕ) : ℝ) := by
    have h :=
      Real.log_le_log (Nat.cast_pos.mpr (Nat.zero_lt_two.trans hL)) ((Nat.cast_le (α := ℝ)).2 hLR)
    rwa [Nat.cast_pow, Real.log_pow] at h
  have hH : (ArithmeticFunction.carmichael L : ℝ) * Real.log (L : ℝ) ≤ H := by
    have hlog₀ : 0 ≤ Real.log (L : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ L from (by decide : 1 ≤ 2).trans hL.le))
    exact mul_le_mul (Nat.cast_le.mpr hlamR) hlog hlog₀ (Nat.cast_nonneg R)
  have hf := AnalyticNumberTheory.AGP.forbiddenWitnessPrimes_card_le L W C
  rw [hω] at hf
  have hT :
    2 ^ W.card * ⌊(ArithmeticFunction.carmichael L : ℝ) * Real.log (L : ℝ)⌋₊ +
        (AnalyticNumberTheory.AGP.forbiddenWitnessPrimes L W C).card <
      P.card :=
    (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.floor_mono hH)) hf).trans_lt hP
  have hkL := (AnalyticNumberTheory.AGP.mem_positiveCoprimeParameters.mp hk).2.2
  obtain ⟨n, hCn, hn, hcar, hpass⟩ :=
    bounded_witness_of_forbidden_count hL hlam hkL hW
      (fun p h => by
        obtain ⟨hpp, hle, hmod, d, hdL, _, _, heq⟩ := hp p h
        exact ⟨hpp, hle, hmod, d, hdL, heq⟩)
      hT
  have hY : 1 ≤ X ^ 5 := Nat.one_le_pow _ _ ((by decide : 0 < (2 : ℕ) ^ 56).trans_le hX)
  exact
    ⟨n, hCn, hn.trans (Nat.pow_le_pow_right hY (Nat.succ_le_succ (Nat.floor_mono hH))), hcar, hpass⟩

/-- The finite witness construction charges the actual intersection of
the raw prime set with the forbidden set enlarged by the singleton
exception. It uses the realized signatures and returns an enclosing class
segment of exactly the totient cap, with both product bounds. -/
private theorem bounded_witness_of_signature_bases {C Y L k : ℕ} {Sg W P : Finset ℕ} (hL : 2 < L)
    (hlam : 3 ≤ ArithmeticFunction.carmichael L) (hkL : k.Coprime L) (hVW : Sg ⊆ W)
    (hext :
      ∀ p q,
        ∀ (hp : p.Prime) (hq : q.Prime),
          (∀ b ∈ Sg, @legendreSym p ⟨hp⟩ (b : ℤ) = @legendreSym q ⟨hq⟩ (b : ℤ)) →
            ∀ b ∈ W, @legendreSym p ⟨hp⟩ (b : ℤ) = @legendreSym q ⟨hq⟩ (b : ℤ))
    (hW : ∀ b ∈ W, 0 < b)
    (hp : ∀ p ∈ P, Nat.Prime p ∧ p ≤ Y ∧ p % 4 = 3 ∧ ∃ d, d ∣ L ∧ p = d * k + 1) :
    let F := AnalyticNumberTheory.AGP.forbiddenWitnessPrimes L W C
    let F' := insert (k * L + 1) F
    let P' := P \ F'
    let K := totientProductCap L
    (P ∩ F').card + legendreSignatureCount Sg P' * (K - 1) < P.card →
      ∃ (n : ℕ) (V : Finset ℕ),
        V ⊆ P' ∧
          V.card = K ∧
          C < n ∧
          n ≤ ∏ p ∈ V, p ∧
          (∏ p ∈ V, p) ≤ Y ^ K ∧
          Nat.IsCarmichael n ∧ ∀ b ∈ W, PrimeTest.StrongMillerRabinPass n (b : ZMod n) := by
  dsimp only
  intro hsize
  let F := AnalyticNumberTheory.AGP.forbiddenWitnessPrimes L W C
  let F' := insert (k * L + 1) F
  let Q := P \ F
  let P' := P \ F'
  have hQ : Q ⊆ P := Finset.sdiff_subset
  have he : Q.erase (k * L + 1) = P' := by
    ext p
    simp only [Q, P', F', Finset.mem_erase, Finset.mem_sdiff, Finset.mem_insert, not_or,
      and_left_comm]
  have hprime (p : ℕ) (h : p ∈ Q) := (hp p (hQ h)).1
  have hgood (p : ℕ) (h : p ∈ Q) :=
    AnalyticNumberTheory.AGP.allowed_witness_prime (Nat.zero_lt_two.trans hL).ne' hW (hprime p h)
      (Finset.mem_sdiff.mp h).2
  have hthreshold : legendreSignatureCount Sg P' * (totientProductCap L - 1) < P'.card := by
    have hpart := Finset.card_sdiff_add_card_inter P F'
    change P'.card + (P ∩ F').card = P.card at hpart
    change
      (P ∩ F').card + legendreSignatureCount Sg P' * (totientProductCap L - 1) < P.card at hsize
    rw [← hpart, Nat.add_comm P'.card] at hsize
    exact Nat.lt_of_add_lt_add_left hsize
  let : NeZero L := ⟨(Nat.zero_lt_two.trans hL).ne'⟩
  let : NeZero (ArithmeticFunction.carmichael L) := ⟨((by decide : 0 < 3).trans_le hlam).ne'⟩
  obtain ⟨U, V, hUV, hV, hcard, hU₂, hcar, hpass⟩ :=
    totient_subset_of_signature_bases L hlam Sg W Q k hkL hprime (fun p h => (hgood p h).2.1)
      (fun p h => (hp p (hQ h)).2.2.2) (fun p h => (hp p (hQ h)).2.2.1) hW
      (fun p h => (hgood p h).2.2) hVW (fun p _ q _ => hext p q) (he ▸ hthreshold)
  have hVQ : V ⊆ Q := hV.trans (Finset.erase_subset _ _)
  have hUQ := hUV.trans hVQ
  have hUcap : U.card ≤ totientProductCap L := (Finset.card_le_card hUV).trans_eq hcard
  have hprod :=
    product_between_of_card ((by decide : 0 < 2).trans_le hU₂) hUcap (fun p h => hprime p (hUQ h))
      (fun p h => (hgood p (hUQ h)).1) (fun p h => (hp p (hQ (hUQ h))).2.1)
  have hprodV : (∏ p ∈ U, p) ≤ ∏ p ∈ V, p :=
    Finset.prod_le_prod_of_subset_of_one_le hUV (fun p h _ => (hprime p (hVQ h)).pos)
  have hpow : (∏ p ∈ V, p) ≤ Y ^ totientProductCap L := by
    rw [← hcard]
    exact Finset.prod_le_pow_card V id Y (fun p h => (hp p (hQ (hVQ h))).2.1)
  rw [he] at hV
  exact ⟨_, V, hV, hcard, hprod.1, hprodV, hpow, hcar, hpass⟩

/-- At each seed scale, sum the actual forbidden counts and the realized prime-base
signature budgets over the selected multipliers. A strict surplus selects one multiplier
and yields the coefficient-2.31 witness using the totient product cap for its size. -/
theorem bounded_witness_231_of_realized_pairs
    (hseed :
      ∀ᶠ z : ℕ in Filter.atTop,
        let β : ℝ := 1 + (1 - 83 / 200) * ((1 / 3) / (83 / 200) + 1 / 100000)
        let s := ⌊Real.exp ((β / (231 / 100) + 1 / 80000) * (z / Real.log z))⌋₊
        ∃ L Y : ℕ,
          ∃ K : Finset ℕ,
            ∃ P : ℕ → Finset ℕ,
              let F k :=
                insert (k * L + 1)
                  (AnalyticNumberTheory.AGP.forbiddenWitnessPrimes L (Finset.Icc 1 s) s)
              2 < L ∧
                3 ≤ ArithmeticFunction.carmichael L ∧
                (∀ k ∈ K, Nat.Coprime k L) ∧
                (∀ k ∈ K, ∀ p ∈ P k, Nat.Prime p ∧ p ≤ Y ∧ p % 4 = 3 ∧ ∃ d, d ∣ L ∧ p = d * k + 1) ∧
                (∑ k ∈ K,
                    (((P k) ∩ F k).card +
                      legendreSignatureCount (Nat.primesLE s) (P k \ F k) *
                        (totientProductCap L - 1))) <
                  ∑ k ∈ K, (P k).card ∧
                ((Y ^ totientProductCap L : ℕ) : ℝ) ≤ Real.exp (Real.exp ((β + 1 / 1000000) * z))) :
    ∀ᶠ B : ℕ in Filter.atTop,
      ∃ n : ℕ,
        B < n ∧
          (n : ℝ) ≤ Real.exp ((B : ℝ) ^ ((231 / 100) * Real.log (Real.log B))) ∧
          Nat.IsCarmichael n ∧
          ∀ b ∈ Finset.Icc 1 B, PrimeTest.StrongMillerRabinPass n (b : ZMod n) := by
  apply bounded_witness_231_of_seed_scale
  filter_upwards [hseed] with z hz
  obtain ⟨L, Y, K, P, hL, hlam, hcop, hp, hcount, hsize⟩ := hz
  obtain ⟨k, hk, hbudget⟩ :=
    Finset.exists_lt_of_sum_lt (s := K) (g := fun k ↦ (P k).card) (f := fun k ↦
      (P k ∩ _).card + legendreSignatureCount _ (P k \ _) * (totientProductCap L - 1)) hcount
  obtain ⟨n, _, _, _, hn, hprod, hcap, hcar, hpass⟩ :=
    bounded_witness_of_signature_bases hL hlam (hcop k hk)
      (fun p h ↦ Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primesLE h).pos, Nat.le_of_mem_primesLE h⟩)
      (fun _ _ h₁ h₂ hsign _ hb ↦
        legendre_eq_of_prime_bases h₁ h₂ hsign (Finset.mem_Icc.mp hb).1 (Finset.mem_Icc.mp hb).2)
      (fun _ hb ↦ (Finset.mem_Icc.mp hb).1) (hp k hk) hbudget
  exact ⟨n, hn, (Nat.cast_le.mpr (hprod.trans hcap)).trans hsize, hcar, hpass⟩

/-- Apply the exact forbidden and realized-signature budget using every
requested base as a signature coordinate. -/
theorem bounded_witness_of_realized_count {C Y L k : ℕ} {W P : Finset ℕ} (hL : 2 < L)
    (hlam : 3 ≤ ArithmeticFunction.carmichael L) (hkL : k.Coprime L) (hW : ∀ b ∈ W, 0 < b)
    (hp : ∀ p ∈ P, Nat.Prime p ∧ p ≤ Y ∧ p % 4 = 3 ∧ ∃ d, d ∣ L ∧ p = d * k + 1) :
    let F := AnalyticNumberTheory.AGP.forbiddenWitnessPrimes L W C
    let F' := insert (k * L + 1) F
    let P' := P \ F'
    let K := totientProductCap L
    (P ∩ F').card + legendreSignatureCount W P' * (K - 1) < P.card →
      ∃ (n : ℕ) (V : Finset ℕ),
        V ⊆ P' ∧
          V.card = K ∧
          C < n ∧
          n ≤ ∏ p ∈ V, p ∧
          (∏ p ∈ V, p) ≤ Y ^ K ∧
          Nat.IsCarmichael n ∧ ∀ b ∈ W, PrimeTest.StrongMillerRabinPass n (b : ZMod n) := by
  exact bounded_witness_of_signature_bases hL hlam hkL (fun _ h => h) (fun _ _ _ _ h => h) hW hp

/-- After filtering forbidden primes, a square-rank count supplies K candidates
of one signature and a Carmichael witness passing all positive bases in W. -/
theorem bounded_witness_of_square_rank_count {C Y L k : ℕ} {W P : Finset ℕ} (hL : 2 < L)
    (hlam : 3 ≤ ArithmeticFunction.carmichael L) (hkL : k.Coprime L) (hW : ∀ b ∈ W, 0 < b)
    (hp : ∀ p ∈ P, Nat.Prime p ∧ p ≤ Y ∧ p % 4 = 3 ∧ ∃ d, d ∣ L ∧ p = d * k + 1) :
    let F := AnalyticNumberTheory.AGP.forbiddenWitnessPrimes L W C
    let F' := insert (k * L + 1) F
    let P' := P \ F'
    let K := totientProductCap L
    2 ^ squareClassRank W * (K - 1) < P'.card →
      ∃ (n : ℕ) (V : Finset ℕ),
        V ⊆ P' ∧
          V.card = K ∧
          C < n ∧
          n ≤ ∏ p ∈ V, p ∧
          (∏ p ∈ V, p) ≤ Y ^ K ∧
          Nat.IsCarmichael n ∧ ∀ b ∈ W, PrimeTest.StrongMillerRabinPass n (b : ZMod n) := by
  intro F F' P' K h
  have hsub : P' ⊆ P := Finset.sdiff_subset
  have hn (p) (hmem : p ∈ P') (b) (hb : b ∈ W) (hdiv : p ∣ b) : False := by
    apply (Finset.mem_sdiff.mp hmem).2
    apply Finset.mem_insert_of_mem
    exact
      Finset.mem_union_right _
        (Finset.mem_biUnion.mpr
          ⟨b, hb, Nat.mem_primeFactors.mpr ⟨(hp p (hsub hmem)).1, hdiv, (hW b hb).ne'⟩⟩)
  have hs := signatureCount_le_squareRank hW (fun p ho ↦ (hp p (hsub ho)).1) hn
  apply bounded_witness_of_realized_count hL hlam hkL hW hp
  change (P ∩ F').card + legendreSignatureCount W P' * (K - 1) < P.card
  have hcard := Finset.card_sdiff_add_card_inter P F'
  change P'.card + (P ∩ F').card = P.card at hcard
  linarith only [hcard, (Nat.mul_le_mul_right (K - 1) hs).trans_lt h]

/-- Count all proper-divisor progression pairs before averaging. Removing the forbidden
values once and selecting a quotient gives a bounded Carmichael witness for every base in W. -/
theorem bounded_witness_of_pair_count {C Y L : ℕ} (W K : Finset ℕ) (P : Finset (ℕ × ℕ)) (hL : 2 < L)
    (hlam : 3 ≤ ArithmeticFunction.carmichael L) (hW : ∀ b ∈ W, 0 < b)
    (hd : ∀ z ∈ P, 0 < z.1 ∧ z.1 ∣ L) (hproper : ∀ z ∈ P, z.1 < L) (hk : ∀ z ∈ P, z.2.Coprime L)
    (hK : ∀ z ∈ P, z.2 ∈ K)
    (hp :
      ∀ z ∈ P,
        let p := z.2 * z.1 + 1;
        Nat.Prime p ∧ p ≤ Y ∧ p % 4 = 3)
    (hcount :
      K.card * (2 ^ squareClassRank W * (totientProductCap L - 1)) +
          ((AnalyticNumberTheory.AGP.forbiddenWitnessPrimes L W C) ∩
              P.image (fun z ↦ z.2 * z.1 + 1)).card <
        P.card) :
    ∃ n : ℕ,
      C < n ∧
        n ≤ Y ^ totientProductCap L ∧
        Nat.IsCarmichael n ∧ ∀ b ∈ W, PrimeTest.StrongMillerRabinPass n (b : ZMod n) := by
  let F := AnalyticNumberTheory.AGP.forbiddenWitnessPrimes L W C
  obtain ⟨k, _, Q, hn, hQ⟩ :=
    AnalyticNumberTheory.AGP.exists_quotient_avoiding_primes (L := L) (N :=
      2 ^ squareClassRank W * (totientProductCap L - 1)) P
      (AnalyticNumberTheory.AGP.forbiddenWitnessPrimes L W C ∩ P.image (fun z ↦ z.2 * z.1 + 1)) K hd
      hk hK (by exact hcount)
  obtain ⟨p, hmem⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt hn)
  obtain ⟨_, d, hz, _⟩ := hQ p hmem
  have hcop := hk (d, k) hz
  have hkpos : 0 < k := by
    by_contra! h
    have he : k = 0 := Nat.eq_zero_of_le_zero h
    simp only [he, Nat.coprime_zero_left] at hcop
    linarith only [hcop, hL]
  have hprime (p) (ho : p ∈ Q) := (hQ p ho).2
  have hfilter : Q \ insert (k * L + 1) F = Q := by
    apply Finset.sdiff_eq_self_iff_disjoint.mpr
    apply Finset.disjoint_left.mpr
    intro p ho hf
    obtain ⟨hnF, d, hd', rfl⟩ := hQ p ho
    rcases Finset.mem_insert.mp hf with he | he
    · exact
        (Nat.ne_of_lt (Nat.mul_lt_mul_of_pos_left (hproper _ hd') hkpos)) (Nat.add_right_cancel he)
    · exact hnF (Finset.mem_inter.mpr ⟨he, Finset.mem_image_of_mem _ hd'⟩)
  obtain ⟨n, V, _, _, hCn, hprod, hY, hcar, hpass⟩ :=
    bounded_witness_of_square_rank_count (C := C) (P := Q) hL hlam hcop hW
      (fun p ho ↦ by
        obtain ⟨d, hz, rfl⟩ := hprime p ho
        obtain ⟨h₁, h₂, h₃⟩ := hp _ hz
        exact ⟨h₁, h₂, h₃, d, (hd _ hz).2, by rw [Nat.mul_comm k d]⟩)
      (by
        change _ < (Q \ insert (k * L + 1) F).card; rwa [hfilter])
  exact ⟨n, hCn, hprod.trans hY, hcar, hpass⟩

/-- For even X and proper divisors D, the shifted theta margin with the forbidden
loss paid once yields a Carmichael witness bounded by (LX³)^K for the totient cap K. -/
theorem bounded_witness_of_preaveraged_forbidden {C L X : ℕ} (W D : Finset ℕ) (hX : 2 ^ 56 ≤ X)
    (heven : Even X) (hL : 2 < L) (hLX : L ≤ X) (hL4 : L.Coprime 4)
    (hlam : 3 ≤ ArithmeticFunction.carmichael L) (hW : ∀ b ∈ W, 0 < b) (hd : ∀ d ∈ D, 0 < d ∧ d ∣ L)
    (hlt : ∀ d ∈ D, d < L) (hrec : (∑ r ∈ L.primeFactors, ((r : ℝ) - 1)⁻¹) ≤ 1 / 60)
    (hθ :
      ∀ d ∈ D,
        ∀ hd4 : d.Coprime 4,
          ((d * X ^ 3 : ℕ) : ℝ) / (2 * ((d * 4).totient : ℝ)) ≤
            AnalyticNumberTheory.AGP.thetaInProgressionReal ((d * X ^ 3 : ℕ) : ℝ) (d * 4)
              (AnalyticNumberTheory.AGP.progressionCoprimeResidue d 4 3 hd4))
    (hmargin :
      (2 ^ squareClassRank W * (totientProductCap L - 1) : ℕ) +
          4 *
              (((AnalyticNumberTheory.AGP.forbiddenWitnessPrimes L W C) ∩
                    (AnalyticNumberTheory.AGP.shiftedPrimePairs D L X).image
                      (fun z ↦ z.2 * z.1 + 1)).card :
                ℝ) /
            (X : ℝ) ^ 3 <
        (1 / Real.log ((L * X ^ 3 : ℕ) : ℝ) - 7 / (150 * Real.log X)) * D.card) :
    ∃ n : ℕ,
      C < n ∧
        n ≤ (L * X ^ 3) ^ totientProductCap L ∧
        Nat.IsCarmichael n ∧ ∀ b ∈ W, PrimeTest.StrongMillerRabinPass n (b : ZMod n) := by
  let P := AnalyticNumberTheory.AGP.shiftedPrimePairs D L X
  let K := (AnalyticNumberTheory.AGP.positiveCoprimeParameters L (X ^ 3)).filter (fun k ↦ k % 4 = 2)
  have hmem {z : ℕ × ℕ} (ho : z ∈ P) := AnalyticNumberTheory.AGP.mem_shiftedPrimePairs.mp ho
  apply
    bounded_witness_of_pair_count W K P hL hlam hW (fun _ ho ↦ hd _ (hmem ho).1)
      (fun _ ho ↦ hlt _ (hmem ho).1)
      (fun _ ho ↦ (AnalyticNumberTheory.AGP.mem_positiveCoprimeParameters.mp (hmem ho).2.1).2.2)
  · intro z ho
    obtain ⟨hdD, hk, _, _, hr⟩ := hmem ho
    exact
      Finset.mem_filter.mpr
        ⟨hk,
          AnalyticNumberTheory.AGP.quotient_two_of_progression (hL4.coprime_dvd_left (hd _ hdD).2)
            hr⟩
  · intro z ho
    obtain ⟨hdD, _, hp, hcut, hr⟩ := hmem ho
    rw [Nat.mul_comm z.2 z.1]
    exact ⟨hp, hcut.trans (Nat.mul_le_mul_right _ (hlt _ hdD).le), hr⟩
  · have hK := AnalyticNumberTheory.AGP.two_mod_four_parameters_card_le L (X ^ 3)
    have hdiv : 4 ∣ X ^ 3 := by
      obtain ⟨t, ht⟩ := heven
      exact
        ⟨2 * t ^ 3, by
          rw [ht]; ring⟩
    have hn : 4 * K.card ≤ X ^ 3 := by
      obtain ⟨v, hv⟩ := hdiv
      change K.card ≤ _ at hK
      rw [hv] at hK ⊢
      rw [Nat.mul_add_div (by decide : 0 < 4), show 2 / 4 = 0 by decide, Nat.add_zero] at hK
      exact Nat.mul_le_mul_left 4 hK
    have hP :=
      AnalyticNumberTheory.AGP.shiftedPrimePairs_card_lower D hX (Nat.zero_lt_of_lt hL) hLX hL4 hrec
        hd hθ
    let N := 2 ^ squareClassRank W * (totientProductCap L - 1)
    let F := AnalyticNumberTheory.AGP.forbiddenWitnessPrimes L W C ∩ P.image (fun z ↦ z.2 * z.1 + 1)
    change (N : ℝ) + 4 * (F.card : ℝ) / (X : ℝ) ^ 3 < _ at hmargin
    have hx : 0 < (X : ℝ) ^ 3 :=
      pow_pos (Nat.cast_pos.mpr ((by decide : 0 < (2 : ℕ) ^ 56).trans_le hX)) _
    have hm := mul_lt_mul_of_pos_right hmargin hx
    rw [add_mul, div_mul_cancel₀ _ hx.ne'] at hm
    have hkR : 4 * (K.card : ℝ) ≤ (X : ℝ) ^ 3 := by exact_mod_cast hn
    have hb := mul_le_mul_of_nonneg_right hkR (Nat.cast_nonneg N : 0 ≤ (N : ℝ))
    change _ ≤ (P.card : ℝ) at hP
    change K.card * N + F.card < P.card
    apply Nat.cast_lt (α := ℝ) |>.mp
    push_cast only [Nat.cast_add, Nat.cast_mul]
    simp only [div_eq_mul_inv, mul_inv_rev] at hm hP
    linarith only [hb, hm, hP]

/-- The two explicit margins give a Carmichael witness for every positive base in W.
The first supplies the seed at R = NX³. The second pays for at most s seed factors
and the base factors three modulo four before averaging over quotients. -/
theorem bounded_bases_of_two_stage_margins {J D Xθ z X Y s : ℕ} (W : Finset ℕ) (hJ : 1 ≤ J)
    (hsupply : AnalyticNumberTheory.AGP.NarrowThetaSupply J D Xθ) (hz : 2 ≤ z) (hs : 0 < s)
    (hπ : D < Nat.primeCounting z) (hX : Xθ ≤ X) (hY : Xθ ≤ Y) (hlarge : 2 ^ 56 ≤ Y)
    (heven : Even Y) (hW : ∀ b ∈ W, 0 < b) :
    let N := (NumberTheory.PrimeProducts.primeSetLE z).prod id
    let R := N * X ^ 3
    let K := ⌊(R : ℝ) * (1 + ((s - 1 : ℕ) : ℝ) * Real.log R)⌋₊
    N ^ J ≤ X →
      (4 * R ^ s) ^ J ≤ Y →
      ((s + Nat.primeCounting (60 * s) - 1 : ℕ) : ℝ) <
        ((2 ^ (Nat.primeCounting z - D) - 1 : ℕ) : ℝ) / (2 * Real.log R) →
      (2 ^ squareClassRank W * (K - 1) : ℕ) +
          4 * ((AnalyticNumberTheory.AGP.threeModFourBaseFactorCount W + s : ℕ) : ℝ) / (Y : ℝ) ^ 3 <
        (1 / ((s : ℝ) * Real.log R + 3 * Real.log Y) - 7 / (150 * Real.log Y)) *
          ((2 ^ (s - D) - 1 : ℕ) : ℝ) →
      ∃ n : ℕ,
        n ≤ (R ^ s * Y ^ 3) ^ K ∧
          Nat.IsCarmichael n ∧ ∀ b ∈ W, PrimeTest.StrongMillerRabinPass n (b : ZMod n) := by
  intro N R K hNX hpow hm hmargin
  obtain ⟨L, hL, hL4, hc, hLR, hφ, hlam, hmR, hrec, A, hcard, hd, hθ⟩ :=
    AnalyticNumberTheory.AGP.seed_divisors_of_narrow_margins hJ hsupply hz hs hπ hX hY hpow hNX hm
  have hcap := totientProductCap_le_seed (Nat.zero_lt_of_lt hL) hs hmR hφ
  have hRs : 0 < R ^ s := (Nat.zero_lt_of_lt hL).trans_le hLR
  have hRsY : R ^ s ≤ Y :=
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 4)).trans
      ((Nat.le_self_pow (Nat.ne_of_gt hJ) _).trans hpow)
  have hy : 1 < Y := (by decide : 1 < (2 : ℕ) ^ 56).trans_le hlarge
  have hlog :=
    Real.log_le_log
      (Nat.cast_pos.mpr (Nat.mul_pos (Nat.zero_lt_of_lt hL) (pow_pos (Nat.zero_lt_of_lt hy) 3)))
      (Nat.cast_le.mpr (Nat.mul_le_mul_right (Y ^ 3) hLR))
  have hpos : 0 < Real.log ((L * Y ^ 3 : ℕ) : ℝ) :=
    Real.log_pos
      (Nat.one_lt_cast.mpr
        (((by decide : 1 < 2).trans hL).trans_le
          (Nat.le_mul_of_pos_right _ (pow_pos (Nat.zero_lt_of_lt hy) 3))))
  have hlog' : Real.log ((L * Y ^ 3 : ℕ) : ℝ) ≤ (s : ℝ) * Real.log R + 3 * Real.log Y := by
    apply hlog.trans_eq
    change Real.log ((R ^ s * Y ^ 3 : ℕ) : ℝ) = _
    rw [Nat.cast_mul (R ^ s),
      Real.log_mul (Nat.cast_pos.mpr hRs).ne'
        (Nat.cast_pos.mpr (pow_pos (Nat.zero_lt_of_lt hy) 3)).ne']
    simp only [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat]
  let a := 1 / ((s : ℝ) * Real.log R + 3 * Real.log Y) - 7 / (150 * Real.log Y)
  let B := 2 ^ (s - D) - 1
  have ha : 0 ≤ a := by
    by_contra! hn
    have hneg := mul_nonpos_of_nonpos_of_nonneg hn.le (Nat.cast_nonneg B : (0 : ℝ) ≤ B)
    have hzero :
      0 ≤
        (↑(2 ^ squareClassRank W * (K - 1) : ℕ) : ℝ) +
          4 * ((AnalyticNumberTheory.AGP.threeModFourBaseFactorCount W + s : ℕ) : ℝ) /
            (Y : ℝ) ^ 3 :=
      add_nonneg (Nat.cast_nonneg _)
        (div_nonneg (mul_nonneg (by norm_num only) (Nat.cast_nonneg _))
          (pow_nonneg (Nat.cast_nonneg _) _))
    exact (not_lt_of_ge hneg) (hzero.trans_lt hmargin)
  have hright :=
    mul_le_mul (sub_le_sub_right (one_div_le_one_div_of_le hpos hlog') (7 / (150 * Real.log Y)))
      (Nat.cast_le.mpr hcard) (Nat.cast_nonneg B)
      (ha.trans (sub_le_sub_right (one_div_le_one_div_of_le hpos hlog') _))
  let Q := (AnalyticNumberTheory.AGP.shiftedPrimePairs A L Y).image (fun z ↦ z.2 * z.1 + 1)
  have hforb :=
    AnalyticNumberTheory.AGP.forbidden_three_mod_four_card L W Q
      (by
        intro p hp
        obtain ⟨⟨d, k⟩, ho, rfl⟩ := Finset.mem_image.mp hp
        simpa only [Nat.mul_comm k d] using
          (AnalyticNumberTheory.AGP.mem_shiftedPrimePairs.mp ho).2.2.2.2)
  rw [hc] at hforb
  have hloss :=
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hforb : (_ : ℝ) ≤ _)
        (by norm_num only : (0 : ℝ) ≤ 4))
      (pow_nonneg (Nat.cast_nonneg Y : (0 : ℝ) ≤ Y) 3)
  obtain ⟨n, _, hn, hcar, hpass⟩ :=
    bounded_witness_of_preaveraged_forbidden (C := 0) W A hlarge heven hL (hLR.trans hRsY) hL4 hlam
      hW (fun d ho ↦ ⟨(hd d ho).1, (hd d ho).2.1⟩) (fun d ho ↦ (hd d ho).2.2) hrec hθ
      ((add_le_add (Nat.cast_le.mpr (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right hcap 1)))
            hloss).trans_lt
        (hmargin.trans_le hright))
  exact
    ⟨n,
      hn.trans
        ((Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hLR) _).trans
          (Nat.pow_le_pow_right (Nat.mul_pos hRs (pow_pos (Nat.zero_lt_of_lt hy) 3)) hcap)),
      hcar, hpass⟩

/-- A squarefree first-stage seed with t/2 ≤ ω(L) ≤ t and prime factors between
60t and R gives a passing Carmichael witness at any admissible even scale Y.
The narrow supply is used only at Y; the margin pays for forbidden primes and rank. -/
theorem bounded_bases_of_mixed_seed {J D Xθ L R Y s K : ℕ} (W : Finset ℕ) (hJ : 1 ≤ J)
    (hsupply : AnalyticNumberTheory.AGP.NarrowThetaSupply J D Xθ) (hs : 0 < s) (hR : 2 ≤ R)
    (hsq : Squarefree L) (hlower : s ≤ 2 * L.primeFactors.card) (hc : L.primeFactors.card ≤ s)
    (hp : ∀ p ∈ L.primeFactors, 60 * s < p ∧ p ≤ R) (hcap : totientProductCap L ≤ K) (hY : Xθ ≤ Y)
    (hlarge : 2 ^ 56 ≤ Y) (heven : Even Y) (hpow : (4 * R ^ s) ^ J ≤ Y) (hW : ∀ b ∈ W, 0 < b)
    (hmargin :
      (2 ^ squareClassRank W * (K - 1) : ℕ) +
          4 * ((AnalyticNumberTheory.AGP.threeModFourBaseFactorCount W + s : ℕ) : ℝ) / (Y : ℝ) ^ 3 <
        (1 / ((s : ℝ) * Real.log R + 3 * Real.log Y) - 7 / (150 * Real.log Y)) *
          ((2 ^ (s / 2 - D) - 1 : ℕ) : ℝ)) :
    ∃ n : ℕ,
      n ≤ (R ^ s * Y ^ 3) ^ K ∧
        Nat.IsCarmichael n ∧ ∀ b ∈ W, PrimeTest.StrongMillerRabinPass n (b : ZMod n) := by
  have hposL := Nat.pos_of_ne_zero hsq.ne_zero
  obtain ⟨p, hmem⟩ :=
    Finset.card_pos.mp
      (show 0 < L.primeFactors.card by
        by_contra! h; linarith only [hlower, hs, h])
  have hbig : 4 < p := by linarith only [(hp p hmem).1, hs]
  have hL :=
    (by decide : 2 < 4).trans
      (hbig.trans_le (Nat.le_of_dvd hposL (Nat.dvd_of_mem_primeFactors hmem)))
  have hL4 : L.Coprime 4 := by
    by_contra hn
    obtain ⟨q, hq, hqL, hq4⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
    have hq' := hp q (Nat.mem_primeFactors.mpr ⟨hq, hqL, hsq.ne_zero⟩)
    linarith only [hq'.1, hs, Nat.le_of_dvd (by decide : 0 < 4) hq4]
  have hld := ArithmeticFunction.carmichael_dvd (Nat.dvd_of_mem_primeFactors hmem)
  rw [ArithmeticFunction.carmichael_of_prime (Nat.prime_of_mem_primeFactors hmem)] at hld
  have hlam : 3 ≤ ArithmeticFunction.carmichael L :=
    (show 3 ≤ p - 1 from Nat.le_sub_of_add_le hbig.le).trans
      (Nat.le_of_dvd
        (Nat.pos_of_dvd_of_pos (ArithmeticFunction.carmichael_dvd_totient _)
          (Nat.totient_pos.mpr hposL))
        hld)
  have hLR : L ≤ R ^ s :=
    (Nat.prod_primeFactors_of_squarefree hsq ▸
          Finset.prod_le_pow_card L.primeFactors id R (fun q hq ↦ (hp q hq).2)).trans
      (Nat.pow_le_pow_right (by linarith only [hR]) hc)
  have hRs : 0 < R ^ s := hposL.trans_le hLR
  have hrec : (∑ p ∈ L.primeFactors, ((p : ℝ) - 1)⁻¹) ≤ 1 / 60 := by
    have ht : (0 : ℝ) < s := Nat.cast_pos.mpr hs
    calc
      _ ≤ ∑ _p ∈ L.primeFactors, (60 * (s : ℝ))⁻¹ := by
        apply Finset.sum_le_sum
        intro q hq
        have h : 60 * (s : ℝ) + 1 ≤ q := by exact_mod_cast (show 60 * s + 1 ≤ q from (hp q hq).1)
        exact (inv_anti₀ (mul_pos (by norm_num only) ht) (by linarith only [h]))
      _ ≤ (s : ℝ) * (60 * (s : ℝ))⁻¹ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc)
            (inv_nonneg.mpr (mul_nonneg (by norm_num only) ht.le))
      _ = _ := by rw [mul_inv_rev, mul_inv_cancel_left₀ ht.ne', one_div]
  obtain ⟨A, hA, hd, hθ⟩ :=
    AnalyticNumberTheory.AGP.proper_divisors_of_narrow_supply hsupply hY
      ((Nat.pow_le_pow_left (Nat.mul_le_mul_left 4 hLR) _).trans hpow) hsq hL4 rfl
  have hhalf : s / 2 ≤ L.primeFactors.card :=
    (Nat.div_le_div_right hlower).trans_eq (Nat.mul_div_cancel_left _ (by decide : 0 < 2))
  have hcard :=
    (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le_sub_right hhalf D))
          1).trans
      hA
  have hRsY : R ^ s ≤ Y :=
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 4)).trans
      ((Nat.le_self_pow (Nat.ne_of_gt hJ) _).trans hpow)
  have hy : 1 < Y := (by decide : 1 < (2 : ℕ) ^ 56).trans_le hlarge
  have hlog :=
    Real.log_le_log
      (Nat.cast_pos.mpr (Nat.mul_pos (Nat.zero_lt_of_lt hL) (pow_pos (Nat.zero_lt_of_lt hy) 3)))
      (Nat.cast_le.mpr (Nat.mul_le_mul_right (Y ^ 3) hLR))
  have hpos : 0 < Real.log ((L * Y ^ 3 : ℕ) : ℝ) :=
    Real.log_pos
      (Nat.one_lt_cast.mpr
        (((by decide : 1 < 2).trans hL).trans_le
          (Nat.le_mul_of_pos_right _ (pow_pos (Nat.zero_lt_of_lt hy) 3))))
  have hlog' : Real.log ((L * Y ^ 3 : ℕ) : ℝ) ≤ (s : ℝ) * Real.log R + 3 * Real.log Y := by
    apply hlog.trans_eq
    change Real.log ((R ^ s * Y ^ 3 : ℕ) : ℝ) = _
    rw [Nat.cast_mul (R ^ s),
      Real.log_mul (Nat.cast_pos.mpr hRs).ne'
        (Nat.cast_pos.mpr (pow_pos (Nat.zero_lt_of_lt hy) 3)).ne']
    simp only [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat]
  let a := 1 / ((s : ℝ) * Real.log R + 3 * Real.log Y) - 7 / (150 * Real.log Y)
  let B := 2 ^ (s / 2 - D) - 1
  have ha : 0 ≤ a := by
    by_contra! hn
    have hneg := mul_nonpos_of_nonpos_of_nonneg hn.le (Nat.cast_nonneg B : (0 : ℝ) ≤ B)
    have hzero :
      0 ≤
        (↑(2 ^ squareClassRank W * (K - 1) : ℕ) : ℝ) +
          4 * ((AnalyticNumberTheory.AGP.threeModFourBaseFactorCount W + s : ℕ) : ℝ) /
            (Y : ℝ) ^ 3 :=
      add_nonneg (Nat.cast_nonneg _)
        (div_nonneg (mul_nonneg (by norm_num only) (Nat.cast_nonneg _))
          (pow_nonneg (Nat.cast_nonneg _) _))
    exact (not_lt_of_ge hneg) (hzero.trans_lt hmargin)
  have hright :=
    mul_le_mul (sub_le_sub_right (one_div_le_one_div_of_le hpos hlog') (7 / (150 * Real.log Y)))
      (Nat.cast_le.mpr hcard) (Nat.cast_nonneg B)
      (ha.trans (sub_le_sub_right (one_div_le_one_div_of_le hpos hlog') _))
  let Q := (AnalyticNumberTheory.AGP.shiftedPrimePairs A L Y).image (fun z ↦ z.2 * z.1 + 1)
  have hforb :=
    AnalyticNumberTheory.AGP.forbidden_three_mod_four_card L W Q
      (by
        intro p hp
        obtain ⟨⟨d, k⟩, ho, rfl⟩ := Finset.mem_image.mp hp
        simpa only [Nat.mul_comm k d] using
          (AnalyticNumberTheory.AGP.mem_shiftedPrimePairs.mp ho).2.2.2.2)
  have hforb := hforb.trans (Nat.add_le_add_left hc _)
  have hloss :=
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hforb : (_ : ℝ) ≤ _)
        (by norm_num only : (0 : ℝ) ≤ 4))
      (pow_nonneg (Nat.cast_nonneg Y : (0 : ℝ) ≤ Y) 3)
  obtain ⟨n, _, hn, hcar, hpass⟩ :=
    bounded_witness_of_preaveraged_forbidden (C := 0) W A hlarge heven hL (hLR.trans hRsY) hL4 hlam
      hW (fun d ho ↦ ⟨(hd d ho).1, (hd d ho).2.1⟩) (fun d ho ↦ (hd d ho).2.2) hrec hθ
      ((add_le_add (Nat.cast_le.mpr (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right hcap 1)))
            hloss).trans_lt
        (hmargin.trans_le hright))
  exact
    ⟨n,
      hn.trans
        ((Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hLR) _).trans
          (Nat.pow_le_pow_right (Nat.mul_pos hRs (pow_pos (Nat.zero_lt_of_lt hy) 3)) hcap)),
      hcar, hpass⟩

/-- Choose the unconditional narrow supply once for all first-stage seeds and base sets.
At its least admissible even scale the explicit divisor margin suffices for a witness. -/
theorem bounded_bases_of_mixed_margin :
    ∃ J D Xθ : ℕ,
      2 ≤ J ∧
        ∀ {L R s K : ℕ} (W : Finset ℕ),
          0 < s →
            2 ≤ R →
              Squarefree L →
                s ≤ 2 * L.primeFactors.card →
                  L.primeFactors.card ≤ s →
                    (∀ p ∈ L.primeFactors, 60 * s < p ∧ p ≤ R) →
                      totientProductCap L ≤ K →
                        (∀ b ∈ W, 0 < b) →
                          let Y := AnalyticNumberTheory.AGP.mixedSeedScale J Xθ R s
                          (2 ^ squareClassRank W * (K - 1) : ℕ) +
                                4 *
                                    ((AnalyticNumberTheory.AGP.threeModFourBaseFactorCount W + s :
                                        ℕ) :
                                      ℝ) /
                                  (Y : ℝ) ^ 3 <
                              251 / (1050 * Real.log Y) * ((2 ^ (s / 2 - D) - 1 : ℕ) : ℝ) →
                            ∃ n : ℕ,
                              n ≤ (R ^ s * Y ^ 3) ^ K ∧
                                Nat.IsCarmichael n ∧
                                ∀ b ∈ W, PrimeTest.StrongMillerRabinPass n (b : ZMod n) := by
  obtain ⟨J, D, Xθ, hJ, hθ⟩ := AnalyticNumberTheory.AGP.exists_unconditional_narrow_theta_supply
  refine ⟨J, D, Xθ, hJ, ?_⟩
  intro L R s K W hs hR hsq hl hc hp hcap hW Y hm
  obtain ⟨heven, hy, _⟩ := AnalyticNumberTheory.AGP.mixedSeedScale_bounds J Xθ R s
  have hlarge := ((le_max_left (2 ^ 56) Xθ).trans (le_max_left _ _)).trans hy
  have hstart := ((le_max_right (2 ^ 56) Xθ).trans (le_max_left _ _)).trans hy
  have hpow := (le_max_right _ _).trans hy
  have hnet :=
    AnalyticNumberTheory.AGP.mixedSeedScale_margin hJ hR
      ((by decide : 1 < (2 : ℕ) ^ 56).trans_le hlarge) hpow
  exact
    bounded_bases_of_mixed_seed W ((by decide : 1 ≤ 2).trans hJ) hθ hs hR hsq hl hc hp hcap hstart
      hlarge heven hpow hW (hm.trans_le (mul_le_mul_of_nonneg_right hnet (Nat.cast_nonneg _)))

/-- For positive exponential scale parameters and sufficiently large z, every admissible seed
whose totient product cap is at most exp((β + ε)z) and whose divisor margin covers W
produces a Carmichael number passing W below the double exponential of (β + 2ε)z.
The narrow-supply constants and the threshold in z are uniform over the seeds and bases. -/
theorem eventually_bounded_mixed_bases :
    ∃ J D Xθ : ℕ,
      2 ≤ J ∧
        ∀ {a ρ ε : ℝ},
          0 < a →
            0 < ρ →
              0 < ε →
                ∀ β : ℝ,
                  ∀ᶠ z : ℕ in Filter.atTop,
                    let s := ⌊Real.exp (a * (z / Real.log z))⌋₊
                    let x := ⌊Real.exp (ρ * (z : ℝ))⌋₊
                    let Y := AnalyticNumberTheory.AGP.mixedSeedScale J Xθ x s
                    ∀ {L : ℕ} (W : Finset ℕ),
                      Squarefree L →
                        s ≤ 2 * L.primeFactors.card →
                          L.primeFactors.card ≤ s →
                            (∀ p ∈ L.primeFactors, 60 * s < p ∧ p ≤ x) →
                              let K := totientProductCap L
                              (K : ℝ) ≤ Real.exp ((β + ε) * z) →
                                (∀ b ∈ W, 0 < b) →
                                (2 ^ squareClassRank W * (K - 1) : ℕ) +
                                    4 *
                                        ((AnalyticNumberTheory.AGP.threeModFourBaseFactorCount W +
                                              s :
                                            ℕ) :
                                          ℝ) /
                                      (Y : ℝ) ^ 3 <
                                  251 / (1050 * Real.log Y) * ((2 ^ (s / 2 - D) - 1 : ℕ) : ℝ) →
                                ∃ n : ℕ,
                                  (n : ℝ) ≤ Real.exp (Real.exp ((β + 2 * ε) * z)) ∧
                                    Nat.IsCarmichael n ∧
                                    ∀ b ∈ W, PrimeTest.StrongMillerRabinPass n (b : ZMod n) := by
  obtain ⟨J, D, Xθ, hJ, hfinite⟩ := bounded_bases_of_mixed_margin
  refine ⟨J, D, Xθ, hJ, ?_⟩
  intro a ρ ε ha hρ hε β
  have hx :=
    tendsto_nat_floor_atTop.comp
      (Real.tendsto_exp_atTop.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hρ))
  filter_upwards [AnalyticNumberTheory.AGP.eventually_mixed_witness_size ha hρ hε β
      ((by decide : 0 < 2).trans_le hJ) Xθ,
    hx.eventually_ge_atTop 2, AnalyticNumberTheory.AGP.eventually_floor_exp_scale_ge ha,
    Filter.eventually_ge_atTop (1 : ℕ)] with z hsize hxz hsz hz
  intro s x Y L W hsq hl hc hp K hcap hW hm
  obtain ⟨n, hn, hpass⟩ := hfinite W (hz.trans hsz) hxz hsq hl hc hp (le_refl K) hW hm
  exact ⟨n, (Nat.cast_le.mpr hn).trans (hsize K hcap), hpass⟩

/-- Under GRH the two-stage witness bound uses X = max(65536,N) and needs no
exceptional-conductor budget. The two strict numerical margins use only z, s, Y and W. -/
theorem bounded_bases_of_grh_margins {z s Y : ℕ} (W : Finset ℕ)
    (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hz : 2 ≤ z) (hs : 0 < s)
    (hlarge : 2 ^ 56 ≤ Y) (heven : Even Y) (hW : ∀ b ∈ W, 0 < b) :
    let N := (NumberTheory.PrimeProducts.primeSetLE z).prod id
    let R := N * (max 65536 N) ^ 3
    let K := ⌊(R : ℝ) * (1 + ((s - 1 : ℕ) : ℝ) * Real.log R)⌋₊
    4 * R ^ s ≤ Y →
      ((s + Nat.primeCounting (60 * s) - 1 : ℕ) : ℝ) <
        ((2 ^ Nat.primeCounting z - 1 : ℕ) : ℝ) / (2 * Real.log R) →
      (2 ^ squareClassRank W * (K - 1) : ℕ) +
          4 * ((AnalyticNumberTheory.AGP.threeModFourBaseFactorCount W + s : ℕ) : ℝ) / (Y : ℝ) ^ 3 <
        (1 / ((s : ℝ) * Real.log R + 3 * Real.log Y) - 7 / (150 * Real.log Y)) *
          ((2 ^ s - 1 : ℕ) : ℝ) →
      ∃ n : ℕ,
        n ≤ (R ^ s * Y ^ 3) ^ K ∧
          Nat.IsCarmichael n ∧ ∀ b ∈ W, PrimeTest.StrongMillerRabinPass n (b : ZMod n) := by
  intro N R K hY hfirst hsecond
  have hπ := (by decide : 0 < Nat.primeCounting 2).trans_le (Nat.monotone_primeCounting hz)
  apply
    bounded_bases_of_two_stage_margins W (by decide : 1 ≤ 1)
      (AnalyticNumberTheory.AGP.narrowTheta_of_GRH hg) hz hs hπ (le_max_left 65536 N)
      ((by decide : 65536 ≤ (2 : ℕ) ^ 56).trans hlarge) hlarge heven hW
  · simpa only [pow_one] using le_max_right 65536 N
  · simpa only [pow_one] using hY
  · simpa only [Nat.sub_zero] using hfirst
  · simpa only [Nat.sub_zero] using hsecond

/-- For positive R, Y and n, the logarithmic objective is equivalent to the
integer witness bound. This permits comparing finite parameter choices on the log scale. -/
theorem witness_bound_iff_log_objective {n R Y s K : ℕ} (hn : 0 < n) (hR : 0 < R) (hY : 0 < Y) :
    n ≤ (R ^ s * Y ^ 3) ^ K ↔ Real.log n ≤ (K : ℝ) * ((s : ℝ) * Real.log R + 3 * Real.log Y) := by
  have hp := Nat.mul_pos (pow_pos hR s) (pow_pos hY 3)
  rw [← Nat.cast_le (α := ℝ), ←
    Real.log_le_log_iff (Nat.cast_pos.mpr hn) (Nat.cast_pos.mpr (pow_pos hp K))]
  simp only [Nat.cast_pow, Nat.cast_mul, Real.log_pow,
    Real.log_mul (pow_pos (Nat.cast_pos.mpr hR : (0 : ℝ) < R) _).ne'
        (pow_pos (Nat.cast_pos.mpr hY : (0 : ℝ) < Y) _).ne',
    Nat.cast_ofNat]

/-- Among finitely many verified parameter choices, one Carmichael witness satisfies
every certified upper bound. Choose a parameter minimizing its bound and use its witness. -/
theorem bounded_bases_of_finite_choices {ι : Type*} {W : Finset ℕ} (S : Finset ι) (hS : S.Nonempty)
    (B : ι → ℕ)
    (h :
      ∀ i ∈ S,
        ∃ n : ℕ,
          n ≤ B i ∧ Nat.IsCarmichael n ∧ ∀ b ∈ W, PrimeTest.StrongMillerRabinPass n (b : ZMod n)) :
    ∃ n : ℕ,
      (∀ i ∈ S, n ≤ B i) ∧
        Nat.IsCarmichael n ∧ ∀ b ∈ W, PrimeTest.StrongMillerRabinPass n (b : ZMod n) := by
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image S B hS
  obtain ⟨n, hn, hc, hw⟩ := h i hi
  exact ⟨n, fun j hj ↦ hn.trans (hmin j hj), hc, hw⟩

/-- The exact seed and the totient segment cap give a finite witness bound
using the smaller of the sieve ceiling and the progression ceiling. The
prime budget pays for forbidden primes, the singleton exception, and the
signature count times one less than the uniform cap. -/
private theorem bounded_totient_seed_of_bases (S E Sg W : Finset ℕ) {C s M R X A : ℕ} (hVW : Sg ⊆ W)
    (hext :
      ∀ p q,
        ∀ (hp : p.Prime) (hq : q.Prime),
          (∀ b ∈ Sg, @legendreSym p ⟨hp⟩ (b : ℤ) = @legendreSym q ⟨hq⟩ (b : ℤ)) →
            ∀ b ∈ W, @legendreSym p ⟨hp⟩ (b : ℤ) = @legendreSym q ⟨hq⟩ (b : ℤ))
    (hforbid :
      ∀ L : ℕ,
        L.primeFactors.card = s → (AnalyticNumberTheory.AGP.forbiddenWitnessPrimes L W C).card ≤ A)
    (hs : 0 < s) (hM : 0 < M) (hMR : M ≤ R) (hX : 2 ^ 56 ≤ X) (hRX : R + 1 ≤ X)
    (hsize : (R + 1) ^ s ≤ X ^ 2) (hprime : ∀ p ∈ S, p.Prime) (hprev : ∀ p ∈ S, p - 1 ∣ M)
    (hcount : s + Nat.primeCounting (60 * s) ≤ S.card) (hW : ∀ b ∈ W, 0 < b) (hE : ∀ e ∈ E, 1 < e)
    (hE4 : ∀ e ∈ E, ¬e ∣ 4)
    (hθ :
      ∀ d : ℕ,
        0 < d →
          d ≤ X ^ 2 →
          (∀ e ∈ E, ¬e ∣ d * 4) →
          ∀ hd4 : d.Coprime 4,
            ((d * X ^ 3 : ℕ) : ℝ) / (2 * ((d * 4).totient : ℝ)) ≤
              AnalyticNumberTheory.AGP.thetaInProgressionReal ((d * X ^ 3 : ℕ) : ℝ) (d * 4)
                (AnalyticNumberTheory.AGP.progressionCoprimeResidue d 4 3 hd4)) :
    let K := ⌊(R : ℝ) * (1 + ((s - 1 : ℕ) : ℝ) * Real.log R)⌋₊
    let T := A + 1 + 2 ^ Sg.card * (K - 1)
    16 * (T : ℝ) * Real.log ((X ^ 5 : ℕ) : ℝ) + 1 < ((2 ^ (s - E.card) : ℕ) : ℝ) →
      ∃ n : ℕ,
        C < n ∧
          n ≤ (min (X ^ 5) ((R + 1) ^ s * X ^ 3 + 1)) ^ K ∧
          Nat.IsCarmichael n ∧ ∀ b ∈ W, PrimeTest.StrongMillerRabinPass n (b : ZMod n) := by
  dsimp only
  intro hmargin
  let K := ⌊(R : ℝ) * (1 + ((s - 1 : ℕ) : ℝ) * Real.log R)⌋₊
  let T := A + 1 + 2 ^ Sg.card * (K - 1)
  obtain ⟨L, hL, hlam, hω, _, _, hlamR, hLR, hφ, k, hk, P, hP, hp⟩ :=
    AnalyticNumberTheory.AGP.exists_primes_of_exact_seed S E (q := 0) (T := T) hs hM hMR hX hRX
      hsize hprime hprev hcount hE hE4 hθ (by simpa only [Nat.cast_zero, zero_add] using hmargin)
  have hcap : totientProductCap L ≤ K :=
    totientProductCap_le_seed (Nat.zero_lt_two.trans hL) hs hlamR hφ
  let F := AnalyticNumberTheory.AGP.forbiddenWitnessPrimes L W C
  let F' := insert (k * L + 1) F
  have hf := hforbid L hω
  have hloss : (P ∩ F').card ≤ A + 1 :=
    ((Finset.card_le_card Finset.inter_subset_right).trans (Finset.card_insert_le _ _)).trans
      (Nat.succ_le_succ hf)
  have hT :
    (P ∩ F').card + legendreSignatureCount Sg (P \ F') * (totientProductCap L - 1) < P.card :=
    (Nat.add_le_add hloss
          (Nat.mul_le_mul (legendreSignatureCount_le Sg _) (Nat.sub_le_sub_right hcap _))).trans_lt
      hP
  obtain ⟨_, hkX, hkL⟩ := AnalyticNumberTheory.AGP.mem_positiveCoprimeParameters.mp hk
  let Y := min (X ^ 5) ((R + 1) ^ s * X ^ 3 + 1)
  have hprimeY : ∀ p ∈ P, Nat.Prime p ∧ p ≤ Y ∧ p % 4 = 3 ∧ ∃ d, d ∣ L ∧ p = d * k + 1 := by
    intro p h
    obtain ⟨hpp, hle, hmod, d, hdL, _, _, heq⟩ := hp p h
    have hdR := (Nat.le_of_dvd (Nat.zero_lt_two.trans hL) hdL).trans hLR
    have hle' : p ≤ (R + 1) ^ s * X ^ 3 + 1 :=
      heq.le.trans (Nat.succ_le_succ (Nat.mul_le_mul hdR hkX))
    exact ⟨hpp, le_min hle hle', hmod, d, hdL, heq⟩
  obtain ⟨n, _, _, _, hCn, hn, hprod, hcar, hpass⟩ :=
    bounded_witness_of_signature_bases hL hlam hkL hVW hext hW hprimeY hT
  have hY : 1 ≤ Y :=
    le_min (Nat.one_le_pow _ _ ((by decide : 0 < (2 : ℕ) ^ 56).trans_le hX))
      (Nat.succ_le_succ (Nat.zero_le _))
  exact ⟨n, hCn, (hn.trans hprod).trans (Nat.pow_le_pow_right hY hcap), hcar, hpass⟩

/-- Bound a witness for any finite positive base set using the full base
set for signatures and the union bound for forbidden primes. -/
theorem bounded_totient_witness_exact_seed (S E W : Finset ℕ) {C s M R X : ℕ} (hs : 0 < s)
    (hM : 0 < M) (hMR : M ≤ R) (hX : 2 ^ 56 ≤ X) (hRX : R + 1 ≤ X) (hsize : (R + 1) ^ s ≤ X ^ 2)
    (hprime : ∀ p ∈ S, p.Prime) (hprev : ∀ p ∈ S, p - 1 ∣ M)
    (hcount : s + Nat.primeCounting (60 * s) ≤ S.card) (hW : ∀ b ∈ W, 0 < b) (hE : ∀ e ∈ E, 1 < e)
    (hE4 : ∀ e ∈ E, ¬e ∣ 4)
    (hθ :
      ∀ d : ℕ,
        0 < d →
          d ≤ X ^ 2 →
          (∀ e ∈ E, ¬e ∣ d * 4) →
          ∀ hd4 : d.Coprime 4,
            ((d * X ^ 3 : ℕ) : ℝ) / (2 * ((d * 4).totient : ℝ)) ≤
              AnalyticNumberTheory.AGP.thetaInProgressionReal ((d * X ^ 3 : ℕ) : ℝ) (d * 4)
                (AnalyticNumberTheory.AGP.progressionCoprimeResidue d 4 3 hd4)) :
    let K := ⌊(R : ℝ) * (1 + ((s - 1 : ℕ) : ℝ) * Real.log R)⌋₊
    let T :=
      (Nat.primeCounting C + s + (W.biUnion Nat.primeFactors).card) + 1 + 2 ^ W.card * (K - 1)
    16 * (T : ℝ) * Real.log ((X ^ 5 : ℕ) : ℝ) + 1 < ((2 ^ (s - E.card) : ℕ) : ℝ) →
      ∃ n : ℕ,
        C < n ∧
          n ≤ (min (X ^ 5) ((R + 1) ^ s * X ^ 3 + 1)) ^ K ∧
          Nat.IsCarmichael n ∧ ∀ b ∈ W, PrimeTest.StrongMillerRabinPass n (b : ZMod n) := by
  exact
    bounded_totient_seed_of_bases S E W W (fun _ h => h) (fun _ _ _ _ h => h)
      (fun L h => h ▸ AnalyticNumberTheory.AGP.forbiddenWitnessPrimes_card_le L W C) hs hM hMR hX
      hRX hsize hprime hprev hcount hW hE hE4 hθ

/-- For initial bases through `B`, the exact seed construction counts
only prime-base signature coordinates and pays at most `s + π(max B C)`
for forbidden primes. Multiplicativity extends sign agreement to all bases. -/
theorem bounded_initial_witness_exact_seed (S E : Finset ℕ) {B C s M R X : ℕ} (hs : 0 < s)
    (hM : 0 < M) (hMR : M ≤ R) (hX : 2 ^ 56 ≤ X) (hRX : R + 1 ≤ X) (hsize : (R + 1) ^ s ≤ X ^ 2)
    (hprime : ∀ p ∈ S, p.Prime) (hprev : ∀ p ∈ S, p - 1 ∣ M)
    (hcount : s + Nat.primeCounting (60 * s) ≤ S.card) (hE : ∀ e ∈ E, 1 < e) (hE4 : ∀ e ∈ E, ¬e ∣ 4)
    (hθ :
      ∀ d : ℕ,
        0 < d →
          d ≤ X ^ 2 →
          (∀ e ∈ E, ¬e ∣ d * 4) →
          ∀ hd4 : d.Coprime 4,
            ((d * X ^ 3 : ℕ) : ℝ) / (2 * ((d * 4).totient : ℝ)) ≤
              AnalyticNumberTheory.AGP.thetaInProgressionReal ((d * X ^ 3 : ℕ) : ℝ) (d * 4)
                (AnalyticNumberTheory.AGP.progressionCoprimeResidue d 4 3 hd4)) :
    let K := ⌊(R : ℝ) * (1 + ((s - 1 : ℕ) : ℝ) * Real.log R)⌋₊
    let T := (s + Nat.primeCounting (max B C)) + 1 + 2 ^ Nat.primeCounting B * (K - 1)
    16 * (T : ℝ) * Real.log ((X ^ 5 : ℕ) : ℝ) + 1 < ((2 ^ (s - E.card) : ℕ) : ℝ) →
      ∃ n : ℕ,
        C < n ∧
          n ≤ (min (X ^ 5) ((R + 1) ^ s * X ^ 3 + 1)) ^ K ∧
          Nat.IsCarmichael n ∧
          ∀ b ∈ Finset.Icc 1 B, PrimeTest.StrongMillerRabinPass n (b : ZMod n) := by
  have hsub : Nat.primesLE B ⊆ Finset.Icc 1 B := fun p hp =>
    Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primesLE hp).pos, Nat.le_of_mem_primesLE hp⟩
  have hbound (L : ℕ) (h : L.primeFactors.card = s) :
    (AnalyticNumberTheory.AGP.forbiddenWitnessPrimes L (Finset.Icc 1 B) C).card ≤
      s + Nat.primeCounting (max B C) := by
    rw [← h]
    exact AnalyticNumberTheory.AGP.initialForbiddenPrimes_card_le L B C
  have h :=
    bounded_totient_seed_of_bases S E (Nat.primesLE B) (Finset.Icc 1 B) hsub
      (fun p q hp hq hsign b hb =>
        legendre_eq_of_prime_bases hp hq hsign (Finset.mem_Icc.mp hb).1 (Finset.mem_Icc.mp hb).2)
      hbound hs hM hMR hX hRX hsize hprime hprev hcount (fun b hb => (Finset.mem_Icc.mp hb).1) hE
      hE4 hθ
  simpa only [Nat.primesLE_card_eq_primeCounting] using h

/-- Normalize the divisor labels before the final prime filter. When the
effective Carmichael exponent is at least three, use the smaller segment
cap and exclude the updated singleton candidate `k * lcm(d) + 1`. -/
theorem bounded_witness_of_normalized_labels {C Y L k : ℕ} {W P : Finset ℕ} (d : ℕ → ℕ)
    (hP : P.Nonempty) (hsq : Squarefree L) (hk : 0 < k) (hkL : k.Coprime L) (hW : ∀ b ∈ W, 0 < b)
    (hp : ∀ p ∈ P, p.Prime ∧ p ≤ Y ∧ p % 4 = 3 ∧ d p ∣ L ∧ p = d p * k + 1) :
    let A := P.lcm d / P.gcd d
    let F := insert (k * P.lcm d + 1) (AnalyticNumberTheory.AGP.forbiddenWitnessPrimes A W C)
    3 ≤ ArithmeticFunction.carmichael A →
      (P ∩ F).card + legendreSignatureCount W (P \ F) * (totientProductCap A - 1) < P.card →
      ∃ n : ℕ,
        C < n ∧
          n ≤ Y ^ totientProductCap A ∧
          Nat.IsCarmichael n ∧ ∀ b ∈ W, PrimeTest.StrongMillerRabinPass n (b : ZMod n) := by
  dsimp only
  intro hlam hcount
  let A := P.lcm d / P.gcd d
  let k' := k * P.gcd d
  obtain ⟨_, _, _, hsqA, _, hcop, he, hform, _, _, _⟩ :=
    normalize_progression_divisors d hP hsq hk hkL (fun p h => (hp p h).2.2.2.1)
      (fun p h => (hp p h).2.2.2.2)
  have hA : 2 < A := by
    have hφ := Nat.totient_pos.mpr (Nat.pos_of_ne_zero hsqA.ne_zero)
    have hle := Nat.le_of_dvd hφ (ArithmeticFunction.carmichael_dvd_totient A)
    exact (by decide : 2 < 3).trans_le (hlam.trans (hle.trans (Nat.totient_le A)))
  have hp' : ∀ p ∈ P, p.Prime ∧ p ≤ Y ∧ p % 4 = 3 ∧ ∃ e, e ∣ A ∧ p = e * k' + 1 := fun p h =>
    ⟨(hp p h).1, (hp p h).2.1, (hp p h).2.2.1, d p / P.gcd d, hform p h⟩
  have he' : k' * A + 1 = k * P.lcm d + 1 := he
  obtain ⟨n, _, _, _, hnC, hnP, hPY, hcar, hpass⟩ :=
    bounded_witness_of_realized_count (C := C) (L := A) (k := k') hA hlam hcop hW hp'
      (by simpa only [he'] using hcount)
  exact ⟨n, hnC, hnP.trans hPY, hcar, hpass⟩

/-- Eventual residual zero-weight control on the coupled windows gives a Carmichael
number passing every base through B within the coefficient-2.31 size bound. The
exceptional height is fixed before the ambient cutoff tends to infinity. -/
theorem bounded_witness_231_of_remainder {τ β b : ℝ} (hlo : 73 / 125 ≤ τ) (hτ : τ < 117 / 200)
    (hβ : β < 11829397 / 20000000) (hb : 0 < b)
    (hr :
      ∀ H : ℕ,
        0 < H →
          ∀ᶠ X : ℝ in Filter.atTop, AnalyticNumberTheory.AGP.DivisorRemainderWindow τ β b H X) :
    ∀ᶠ B : ℕ in Filter.atTop,
      ∃ n : ℕ,
        B < n ∧
          (n : ℝ) ≤ Real.exp ((B : ℝ) ^ ((231 / 100) * Real.log (Real.log B))) ∧
          Nat.IsCarmichael n ∧
          ∀ a ∈ Finset.Icc 1 B, PrimeTest.StrongMillerRabinPass n (a : ZMod n) := by
  obtain ⟨H, D, hH, hw⟩ := AnalyticNumberTheory.AGP.theta_window_of_divisor_remainder hlo hτ hβ hb
  apply eventually_bounded_witness_231_of_window D
  filter_upwards [hw, hr H hH] with X hx hrem
  exact hx hrem

/-- A single eventual residual estimate at exceptional height one supplies the
coefficient-2.31 Carmichael witness via height monotonicity of the window. -/
theorem bounded_witness_231_of_height_one {τ β b : ℝ} (hlo : 73 / 125 ≤ τ) (hτ : τ < 117 / 200)
    (hβ : β < 11829397 / 20000000) (hb : 0 < b)
    (hr : ∀ᶠ X : ℝ in Filter.atTop, AnalyticNumberTheory.AGP.DivisorRemainderWindow τ β b 1 X) :
    ∀ᶠ B : ℕ in Filter.atTop,
      ∃ n : ℕ,
        B < n ∧
          (n : ℝ) ≤ Real.exp ((B : ℝ) ^ ((231 / 100) * Real.log (Real.log B))) ∧
          Nat.IsCarmichael n ∧
          ∀ a ∈ Finset.Icc 1 B, PrimeTest.StrongMillerRabinPass n (a : ZMod n) := by
  exact
    bounded_witness_231_of_remainder hlo hτ hβ hb
      ((AnalyticNumberTheory.AGP.divisor_remainder_all_heights_iff hb.le).mpr hr)

/-- An eventual bound x/D with D greater than 5760 for the joint residual packet at height one
gives a coefficient-2.31 Carmichael witness passing every initial base through B for all large B. -/
theorem bounded_witness_231_of_log_height {τ β b D γ δ : ℝ} (hlo : 73 / 125 ≤ τ)
    (hτ : τ < 117 / 200) (hβ : β < 11829397 / 20000000) (hb : 0 < b)
    (hr :
      ∀ᶠ X : ℝ in Filter.atTop, AnalyticNumberTheory.AGP.LogHeightRemainderWindow τ β b 1 X D γ δ)
    (hD : 5760 < D := by norm_num only) (hγ : γ < 11833547 / 20000000 := by norm_num only)
    (hδ : 0 < δ := by norm_num only) :
    ∀ᶠ B : ℕ in Filter.atTop,
      ∃ n : ℕ,
        B < n ∧
          (n : ℝ) ≤ Real.exp ((B : ℝ) ^ ((231 / 100) * Real.log (Real.log B))) ∧
          Nat.IsCarmichael n ∧
          ∀ a ∈ Finset.Icc 1 B, PrimeTest.StrongMillerRabinPass n (a : ZMod n) := by
  apply bounded_witness_231_of_height_one hlo hτ hβ hb
  filter_upwards [AnalyticNumberTheory.AGP.divisor_window_of_log_height hlo (by linarith only [hτ])
      1 D hD γ hγ δ hδ,
    hr] with X hX hlog
  exact hX hlog

end PseudoPrime.PrimeTest.MillerRabin.AGP
