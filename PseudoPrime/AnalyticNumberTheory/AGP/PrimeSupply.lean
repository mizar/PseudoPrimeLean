/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.AGP.ProgressionCountData
public import PseudoPrime.AnalyticNumberTheory.AGP.ExceptionalModuli
public import PseudoPrime.AnalyticNumberTheory.AGP.UniformProgressionFixed
public import PseudoPrime.AnalyticNumberTheory.AGP.BrunTitchmarshSpecialization
public import PseudoPrime.AnalyticNumberTheory.AGP.BrunTitchmarshSieveReduction
public import PseudoPrime.AnalyticNumberTheory.AGP.CoarseProgressionSieve
public import PseudoPrime.AnalyticNumberTheory.AGP.TruncatedSelbergPrimorial
public import PseudoPrime.AnalyticNumberTheory.AGP.FixedThetaCountData
public import PseudoPrime.AnalyticNumberTheory.AGP.PrimorialSeedCount
public import PseudoPrime.AnalyticNumberTheory.AGP.PrimorialP2SeedBridge
public import PseudoPrime.AnalyticNumberTheory.AGP.PrimorialProgressionCountData

/-! # PrimeSupply

The finite prime-supply target and its extraction from progression-count data.
-/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.AGP

/--
Inputs: a finite set `W` of positive bases and a lower bound `C`.

Claim: there are parameters `L` and `k` and a finite set `P` of distinct primes
such that the primes lie in the required progression, have residue `3 mod 4`,
avoid every base in `W`, exceed `C`, and meet the P2 cardinality threshold.

Content: this records the uniform analytic prime-supply assertion required by
the AGP argument. It is a proposition, not an axiom or an assumed theorem.

Role: once proved, it supplies the input to the conditional reduction in the
Miller–Rabin AGP module.
-/
def AGPProgressionPrimeSupply : Prop :=
  ∀ (W : Finset ℕ) (C : ℕ),
    (∀ b ∈ W, 0 < b) →
      ∃ (L k : ℕ) (P : Finset ℕ),
        2 < L ∧
          3 ≤ ArithmeticFunction.carmichael L ∧
          Nat.Coprime k L ∧
          (∀ p ∈ P,
            Nat.Prime p ∧
              Nat.Coprime p L ∧
              (∃ d, d ∣ L ∧ p = d * k + 1) ∧ p % 4 = 3 ∧ C < p ∧ ∀ b ∈ W, ¬p ∣ b) ∧
          2 ^ W.card * Nat.floor ((ArithmeticFunction.carmichael L : ℝ) * Real.log L) < P.card

/-- The retained primes satisfy both the count cutoff and the progression bound
`L * k + 1`, since each progression parameter is a divisor of `L`. -/
theorem primes_of_countData_min {W : Finset ℕ} {C x₀ : ℕ} {c₀ : ℝ}
    (data : AGPProgressionCountData W C c₀ x₀) (hWpos : ∀ b ∈ W, 0 < b) :
    ∃ P : Finset ℕ,
      (∀ p ∈ P,
          Nat.Prime p ∧
            Nat.Coprime p data.L ∧
            (∃ d, d ∣ data.L ∧ p = d * data.k + 1) ∧
            p % 4 = 3 ∧ C < p ∧ (∀ b ∈ W, ¬p ∣ b) ∧ p ≤ min data.x (data.L * data.k + 1)) ∧
        2 ^ W.card * Nat.floor ((ArithmeticFunction.carmichael data.L : ℝ) * Real.log data.L) <
          P.card := by
  classical
  have hL : data.L ≠ 0 := Nat.ne_of_gt (lt_trans Nat.zero_lt_two data.hL)
  let D := restrictedDivisors data.L data.y
  let keep : ℕ → Prop := fun d => data.q < d * data.k + 1
  let good : ℕ → Prop := fun d =>
    Nat.Prime (d * data.k + 1) ∧ d * data.k + 1 ≤ data.x ∧ (d * data.k + 1) % 4 = 3
  have hdiscarded : (((D.filter (fun d => ¬keep d ∧ good d)).card : ℕ) : ℝ) ≤ data.q := by
    have hsubset :
      D.filter (fun d => ¬keep d ∧ good d) ⊆ D.filter (fun d => d * data.k + 1 ≤ data.q) := by
      intro d hd
      have hd' := Finset.mem_filter.mp hd
      have hbad := hd'.2.1
      exact Finset.mem_filter.mpr ⟨hd'.1, Nat.not_lt.mp hbad⟩
    have hcard := Finset.card_le_card hsubset
    exact le_trans (Nat.cast_le.mpr hcard) (card_small_parameters_le D data.k data.q data.hk)
  have hretained :=
    real_card_filter_lower_of_discarded_bound D (keep := keep) (good := good)
      (reliableProp15Coefficient c₀ 4 data.x)
      (2 ^ W.card * Nat.floor ((ArithmeticFunction.carmichael data.L : ℝ) * Real.log data.L)) data.q
      data.hlower data.hProp15 hdiscarded
  have hretainedCount :
    2 ^ W.card * Nat.floor ((ArithmeticFunction.carmichael data.L : ℝ) * Real.log data.L) <
      (D.filter (fun d => keep d ∧ good d)).card :=
    Nat.cast_lt.mp hretained
  obtain ⟨P, hPcard, hP⟩ :=
    exists_prime_set_above_of_divisor_count D data.k data.x 4 3 data.q
      (2 ^ W.card * Nat.floor ((ArithmeticFunction.carmichael data.L : ℝ) * Real.log data.L))
      data.hk hretainedCount
  have hsize :
    2 ^ W.card * Nat.floor ((ArithmeticFunction.carmichael data.L : ℝ) * Real.log data.L) <
      P.card :=
    hPcard
  refine ⟨P, ?_, hsize⟩
  intro p hp
  rcases hP p hp with ⟨hpPrime, hpx, hpm, hqp, d, hdD, hpeq⟩
  have hCq : C ≤ data.q := le_trans (Nat.le_max_left C (W.sup id)) data.hCq
  have hpC : C < p := lt_of_le_of_lt hCq hqp
  have hnot : ¬p ∣ data.L := by
    intro hpL
    exact Nat.not_le_of_gt hqp (data.hfactor p hpL hpPrime)
  have hpcop : Nat.Coprime p data.L := (Nat.Prime.coprime_iff_not_dvd hpPrime).2 hnot
  have hpAvoid : ∀ b ∈ W, ¬p ∣ b := by
    intro b hb hpdiv
    have hpb : p ≤ b := Nat.le_of_dvd (hWpos b hb) hpdiv
    have hbW : b ≤ W.sup id := Finset.le_sup (f := id) hb
    have hbq : b ≤ data.q := le_trans hbW (le_trans (Nat.le_max_right C (W.sup id)) data.hCq)
    exact Nat.not_le_of_gt hqp (le_trans hpb hbq)
  have hd' := (mem_restrictedDivisors hL).mp hdD
  have hdL : d ≤ data.L := Nat.le_of_dvd (Nat.zero_lt_two.trans data.hL) hd'.1
  have hpL : p ≤ data.L * data.k + 1 :=
    hpeq.symm ▸ Nat.add_le_add_right (Nat.mul_le_mul_right data.k hdL) 1
  exact ⟨hpPrime, hpcop, ⟨d, hd'.1, hpeq⟩, hpm, hpC, hpAvoid, le_min hpx hpL⟩

/-- For concrete progression-count data, select enough progression primes above
`C` for the signature-class argument. The divisor-count filter also retains
the upper bound `data.x` for every selected prime. -/
theorem bounded_primes_of_countData {W : Finset ℕ} {C x₀ : ℕ} {c₀ : ℝ}
    (data : AGPProgressionCountData W C c₀ x₀) (hWpos : ∀ b ∈ W, 0 < b) :
    ∃ P : Finset ℕ,
      (∀ p ∈ P,
          Nat.Prime p ∧
            Nat.Coprime p data.L ∧
            (∃ d, d ∣ data.L ∧ p = d * data.k + 1) ∧
            p % 4 = 3 ∧ C < p ∧ (∀ b ∈ W, ¬p ∣ b) ∧ p ≤ data.x) ∧
        2 ^ W.card * Nat.floor ((ArithmeticFunction.carmichael data.L : ℝ) * Real.log data.L) <
          P.card := by
  obtain ⟨P, hP, hsize⟩ := primes_of_countData_min data hWpos
  refine ⟨P, ?_, hsize⟩
  intro p hp
  obtain ⟨hprime, hcop, hprog, hmod, hC, havoid, hbound⟩ := hP p hp
  exact ⟨hprime, hcop, hprog, hmod, hC, havoid, hbound.trans (min_le_left _ _)⟩

/--
Assumption: every positive finite base set and lower bound has
`AGPProgressionCountData` as above.

Claim: `AGPProgressionPrimeSupply` holds, including the residue modulo `4`,
the coprimality and lower-bound conditions for every selected prime, and the
P2 cardinality threshold.

Proof: subtract at most `q` divisors whose prime value is at most `q` from the
full Proposition 1.5 count. The remaining primes exceed every prime factor of
`L`, `C`, and every base in `W`.

Role: this isolates the remaining analytic work as the construction of the
count data, without weakening the unconditional target.
-/
theorem agp_prime_supply_of_progression_count_data (hdata : AGPProgressionCountDataExists) :
    AGPProgressionPrimeSupply := by
  classical
  obtain ⟨c₀, _, x₀, _, hdata⟩ := hdata
  intro W C hWpos
  obtain ⟨_, data, _, _⟩ := hdata W C hWpos
  obtain ⟨P, hP, hsize⟩ := bounded_primes_of_countData data hWpos
  refine ⟨data.L, data.k, P, data.hL, data.hlambda, data.hcoprime, ?_, hsize⟩
  intro p hp
  obtain ⟨hprime, hcop, hprog, hmod, hlarge, havoid, _⟩ := hP p hp
  exact ⟨hprime, hcop, hprog, hmod, hlarge, havoid⟩

/-- The final prime filter forbids primes at most `C`, factors of `L`, and
factors of the requested bases. The finite union avoids forming their product. -/
def forbiddenWitnessPrimes (L : ℕ) (W : Finset ℕ) (C : ℕ) : Finset ℕ :=
  (Nat.primesLE C ∪ L.primeFactors) ∪ W.biUnion Nat.primeFactors

/-- The union bound for the final filter charges each of its three sources
separately, with each prime counted once inside a source. -/
theorem forbiddenWitnessPrimes_card_le (L : ℕ) (W : Finset ℕ) (C : ℕ) :
    (forbiddenWitnessPrimes L W C).card ≤
      Nat.primeCounting C + L.primeFactors.card + (W.biUnion Nat.primeFactors).card := by
  unfold forbiddenWitnessPrimes
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
  rw [← Nat.primesLE_card_eq_primeCounting]
  exact Finset.card_union_le _ _

/-- For initial bases through `B`, all primes excluded for the bases or the
lower bound belong to the primes at most `max B C`. -/
theorem initialForbiddenPrimes_card_le (L B C : ℕ) :
    (forbiddenWitnessPrimes L (Finset.Icc 1 B) C).card ≤
      L.primeFactors.card + Nat.primeCounting (max B C) := by
  unfold forbiddenWitnessPrimes
  rw [← Nat.primesLE_card_eq_primeCounting]
  refine
    (Finset.card_le_card (t := L.primeFactors ∪ Nat.primesLE (max B C)) ?_).trans
      (Finset.card_union_le _ _)
  intro p hp
  rcases Finset.mem_union.mp hp with h | h
  · rcases Finset.mem_union.mp h with hC | hL
    · exact
        Finset.mem_union_right _
          (Nat.mem_primesLE.mpr
            ⟨(Nat.le_of_mem_primesLE hC).trans (le_max_right B C), Nat.prime_of_mem_primesLE hC⟩)
    · exact Finset.mem_union_left _ hL
  · obtain ⟨b, hb, hpb⟩ := Finset.mem_biUnion.mp h
    obtain ⟨hpp, hpd, hb₀⟩ := Nat.mem_primeFactors.mp hpb
    have hpB := (Nat.le_of_dvd (Nat.pos_of_ne_zero hb₀) hpd).trans (Finset.mem_Icc.mp hb).2
    exact Finset.mem_union_right _ (Nat.mem_primesLE.mpr ⟨hpB.trans (le_max_left B C), hpp⟩)

/-- A prime outside the forbidden set exceeds the lower bound, is coprime
to the seed, and divides none of the positive bases. -/
theorem allowed_witness_prime {L C p : ℕ} {W : Finset ℕ} (hL : L ≠ 0) (hW : ∀ b ∈ W, 0 < b)
    (hprime : p.Prime) (hpF : p ∉ forbiddenWitnessPrimes L W C) :
    C < p ∧ p.Coprime L ∧ ∀ b ∈ W, ¬p ∣ b := by
  have hsmall : C < p := by
    apply Nat.lt_of_not_ge
    intro hpC
    exact
      hpF (Finset.mem_union_left _ (Finset.mem_union_left _ (Nat.mem_primesLE.mpr ⟨hpC, hprime⟩)))
  refine ⟨hsmall, hprime.coprime_iff_not_dvd.mpr ?_, ?_⟩
  · intro hpL
    exact
      hpF
        (Finset.mem_union_left _
          (Finset.mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hprime, hpL, hL⟩)))
  · intro b hb hpb
    exact
      hpF
        (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨b, hb, Nat.mem_primeFactors.mpr ⟨hprime, hpb, (hW b hb).ne'⟩⟩))

/-- Removing the forbidden union from a prime set pays at most its
cardinality. All remaining primes exceed `C`, are coprime to `L`, and
divide none of the positive bases. -/
theorem filter_forbidden_witness_primes {L C T : ℕ} {W P : Finset ℕ} (hL : L ≠ 0)
    (hW : ∀ b ∈ W, 0 < b) (hP : ∀ p ∈ P, p.Prime)
    (hcard : T + (forbiddenWitnessPrimes L W C).card < P.card) :
    ∃ P' : Finset ℕ, P' ⊆ P ∧ T < P'.card ∧ ∀ p ∈ P', C < p ∧ p.Coprime L ∧ ∀ b ∈ W, ¬p ∣ b := by
  let F := forbiddenWitnessPrimes L W C
  let P' := P \ F
  have hloss := Finset.le_card_sdiff F P
  have hsize : T < P'.card := by
    change P.card - F.card ≤ P'.card at hloss
    change T + F.card < P.card at hcard
    exact (Nat.lt_sub_of_add_lt hcard).trans_le hloss
  refine ⟨P', Finset.sdiff_subset, hsize, ?_⟩
  intro p hp
  obtain ⟨hpP, hpF⟩ := Finset.mem_sdiff.mp hp
  exact allowed_witness_prime hL hW (hP p hpP) hpF

/-- Count the distinct prime factors of the bases that are three modulo four.
These are the only base factors that can collide with the shifted candidates. -/
def threeModFourBaseFactorCount (W : Finset ℕ) : ℕ :=
  ((W.biUnion Nat.primeFactors).filter (fun p ↦ p % 4 = 3)).card

/-- Among candidates three modulo four, at cutoff zero the forbidden set costs
at most the number of such base factors plus the number of seed factors. -/
theorem forbidden_three_mod_four_card (L : ℕ) (W Q : Finset ℕ) (hQ : ∀ p ∈ Q, p % 4 = 3) :
    ((forbiddenWitnessPrimes L W 0) ∩ Q).card ≤
      threeModFourBaseFactorCount W + L.primeFactors.card := by
  let B := (W.biUnion Nat.primeFactors).filter (fun p ↦ p % 4 = 3)
  apply (Finset.card_le_card (t := B ∪ L.primeFactors) _).trans (Finset.card_union_le _ _)
  intro p hp
  obtain ⟨hf, hmem⟩ := Finset.mem_inter.mp hp
  rcases Finset.mem_union.mp hf with h | h
  · rcases Finset.mem_union.mp h with h | h
    · exact False.elim ((Nat.prime_of_mem_primesLE h).pos.not_ge (Nat.le_of_mem_primesLE h))
    · exact Finset.mem_union_right _ h
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h, hQ p hmem⟩)

end PseudoPrime.AnalyticNumberTheory.AGP
