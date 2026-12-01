/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTest.MillerRabin.AGP.InitialBaseExamples
public import PseudoPrime.PrimeTest.MillerRabin.AGP.SignatureCounterexample
public import PseudoPrime.PrimeTest.MillerRabin.AGP.LegendreSignature
public import PseudoPrime.PrimeTest.MillerRabin.AGP.IndependentSignProducts
public import PseudoPrime.AnalyticNumberTheory.AGP.PrimeSupply

/-! # Finite base-set witness certificates -/

public section

namespace PseudoPrime.PrimeTest.MillerRabin.AGP

/-- The odd-part powers for bases 6, 10 and 15 modulo 3215031751 have
signs minus, plus and minus. Fast modular powering checks the three residues. -/
theorem six_ten_fifteen_odd_powers :
    (6 : ZMod 3215031751) ^ 1607515875 = -1 ∧
      (10 : ZMod 3215031751) ^ 1607515875 = 1 ∧ (15 : ZMod 3215031751) ^ 1607515875 = -1 := by
  have h :
    PrimeTest.zmodPow 3215031751 6 1607515875 = -1 ∧
      PrimeTest.zmodPow 3215031751 10 1607515875 = 1 ∧
      PrimeTest.zmodPow 3215031751 15 1607515875 = -1 := by
    decide +kernel
  simpa only [PrimeTest.zmodPow_eq_pow, Nat.cast_ofNat] using h

/-- The certified Carmichael number 3215031751 passes all three bases 6, 10 and 15.
The last base is checked by modular exponentiation outside the initial interval. -/
theorem six_ten_fifteen_witness :
    Nat.IsCarmichael 3215031751 ∧
      ∀ b ∈ ({6, 10, 15} : Finset ℕ),
        PrimeTest.StrongMillerRabinPass 3215031751 (b : ZMod 3215031751) := by
  refine ⟨initial_bases_3215031751.1, ?_⟩
  intro b hb
  rcases Finset.mem_insert.mp hb with rfl | hb
  · exact initial_bases_3215031751.2.1 6 (by decide)
  rcases Finset.mem_insert.mp hb with rfl | hb
  · exact initial_bases_3215031751.2.1 10 (by decide)
  obtain rfl := Finset.mem_singleton.mp hb
  exact PrimeTest.strongMillerRabinWithBase_eq_true_iff_pass.mp (by decide +kernel)

/-- With no base factor three modulo four, each positive base is coprime to 8911.
Its only prime factors are 7, 19 and 67, all three modulo four. -/
private theorem coprime_8911_of_no_three_factors {W : Finset ℕ} (hW : ∀ b ∈ W, 0 < b)
    (hν : AnalyticNumberTheory.AGP.threeModFourBaseFactorCount W = 0) {b : ℕ} (hb : b ∈ W) :
    b.Coprime 8911 := by
  by_contra h
  obtain ⟨p, hp, hpb, hpn⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  have hf : p ∈ (8911 : ℕ).primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpn, by decide⟩
  have hmod : ∀ q ∈ (8911 : ℕ).primeFactors, q % 4 = 3 := by decide +kernel
  have hmem : p ∈ (W.biUnion Nat.primeFactors).filter (fun q ↦ q % 4 = 3) :=
    Finset.mem_filter.mpr
      ⟨Finset.mem_biUnion.mpr ⟨b, hb, Nat.mem_primeFactors.mpr ⟨hp, hpb, (hW b hb).ne'⟩⟩, hmod p hf⟩
  exact (Finset.card_pos.mpr ⟨p, hmem⟩).ne' hν

/-- If both the square-class rank and the count of base factors three modulo four
vanish, 8911 passes every positive base in W. Each base is a coprime square, and
raising it to the odd part 4455 is the Fermat test of its square root. -/
theorem rank_zero_witness_8911 {W : Finset ℕ} (hW : ∀ b ∈ W, 0 < b) (hr : squareClassRank W = 0)
    (hν : AnalyticNumberTheory.AGP.threeModFourBaseFactorCount W = 0) :
    Nat.IsCarmichael 8911 ∧ ∀ b ∈ W, PrimeTest.StrongMillerRabinPass 8911 (b : ZMod 8911) := by
  obtain ⟨V, _, hc, hgen⟩ := exists_square_class_basis W hW
  have he := Finset.card_eq_zero.mp (hc.trans hr)
  subst V
  refine ⟨mixed_signs_8911.1, ?_⟩
  intro b hb
  obtain ⟨U, hu, hs⟩ := hgen b hb
  rw [Finset.subset_empty.mp hu, Finset.prod_empty, mul_one] at hs
  obtain ⟨a, ha⟩ := hs
  have hcop :=
    (coprime_8911_of_no_three_factors hW hν hb).coprime_dvd_left
      (show a ∣ b from ha ▸ dvd_mul_right a a)
  have hne : a ≠ 0 := by
    intro hz
    exact (hW b hb).ne' (ha.trans (by rw [hz, zero_mul]))
  have hpow :=
    (Nat.probablePrime_iff_zmod_one 8911 hne).mp (mixed_signs_8911.1.probablePrime_of_coprime hcop)
  left
  rw [ha, Nat.cast_mul, ← pow_two, ← pow_mul]
  rw [show 2 * Nat.divMaxPow (8911 - 1) 2 = 8911 - 1 by decide +kernel]
  exact hpow

/-- The witness 561 works for every subset of the singleton base one, including
the empty set. This is the first passing interval of the existing certificate. -/
theorem singleton_subset_witness_561 {W : Finset ℕ} (hW : W ⊆ {1}) :
    Nat.IsCarmichael 561 ∧ ∀ b ∈ W, PrimeTest.StrongMillerRabinPass 561 (b : ZMod 561) := by
  refine ⟨initial_bases_561.1, ?_⟩
  intro b hb
  obtain rfl := Finset.mem_singleton.mp (hW hb)
  exact initial_bases_561.2.1 1 (by decide)

/-- A base set containing zero admits no Carmichael witness, since a passing
residue modulo a Carmichael number must be a unit. -/
theorem no_witness_of_zero_mem {W : Finset ℕ} (hW : 0 ∈ W) :
    ¬∃ n : ℕ, Nat.IsCarmichael n ∧ ∀ b ∈ W, PrimeTest.StrongMillerRabinPass n (b : ZMod n) := by
  rintro ⟨n, hc, hw⟩
  have hn := (by decide : 1 < 2).trans hc.two_lt
  let : Fact (1 < n) := ⟨hn⟩
  have h := PrimeTest.strongMillerRabinPass_isUnit hn hc.odd (hw 0 hW)
  rw [Nat.cast_zero] at h
  exact not_isUnit_zero h

/-- The products 15 and 21 generate all three classes, since 35·15·21 = 105². -/
theorem fifteen_twentyone_generate : GeneratesSquareClasses {15, 21} {15, 21, 35} := by
  intro b hb
  rcases Finset.mem_insert.mp hb with rfl | hb
  · exact ⟨{15}, by decide, 15, by decide⟩
  rcases Finset.mem_insert.mp hb with rfl | hb
  · exact ⟨{21}, by decide, 21, by decide⟩
  obtain rfl := Finset.mem_singleton.mp hb
  exact ⟨{15, 21}, by decide, 105, by decide⟩

/-- None of the individual CRT primes 3, 5 and 7 is generated by the three
product bases. Check each prime against all eight subsets of the bases. -/
theorem product_bases_exclude_prime_classes :
    ∀ p ∈ ({3, 5, 7} : Finset ℕ), ¬GeneratesSquareClasses {15, 21, 35} {p} := by
  have h :
    ∀ p ∈ ({3, 5, 7} : Finset ℕ),
      ∀ U ∈ ({15, 21, 35} : Finset ℕ).powerset, ¬IsSquare (p * U.prod id) := by
    decide +kernel
  intro p hp hg
  obtain ⟨U, hU, hs⟩ := hg p (Finset.mem_singleton_self p)
  exact h p hp U (Finset.mem_powerset.mpr hU) hs

/-- The two product coordinates are independent modulo squares: none of the
three nonempty products of distinct elements of {15, 21} is a square. -/
theorem product_pair_square_free_relations :
    ∀ U ∈ ({15, 21} : Finset ℕ).powerset, IsSquare (U.prod id) → U = ∅ := by decide +kernel

/-- Primes avoiding the three bases realize at most four signatures. The
two product coordinates determine the third by the square relation. -/
theorem signatureCount_product_triple {P : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p)
    (hd : ∀ p ∈ P, ∀ b ∈ ({15, 21, 35} : Finset ℕ), ¬p ∣ b) :
    legendreSignatureCount {15, 21, 35} P ≤ 4 := by
  rw [signatureCount_eq_of_generators (by decide : ({15, 21} : Finset ℕ) ⊆ {15, 21, 35})
      fifteen_twentyone_generate hp hd]
  exact (legendreSignatureCount_le {15, 21} P).trans (by decide)

/-- Modulo 105 the Jacobi signs at 15 and 21 realize all four pairs. The preimage
of the cyclic subgroup of the common sign has order 12 for the identity and 24
otherwise. Use the CRT coordinates at 3, 5 and 7 with shared coordinate 3. -/
theorem product_signs_mod_105 :
    ∃ χ : (ZMod 105)ˣ →* (Fin 2 → ℤˣ),
      Function.Surjective χ ∧
        (∀ (n : ℕ) (hn : n.Coprime 105) (i : Fin 2),
          (χ (ZMod.unitOfCoprime n hn) i : ℤ) = jacobiSym (n : ℤ) (if i = 0 then 15 else 21)) ∧
        ∀ (v : Fin 2 → ℤˣ) [Decidable (v = 1)],
          Nat.card ((Subgroup.zpowers v).comap χ) = if v = 1 then 12 else 24 := by
  let S : Finset ℕ := {3, 5, 7}
  have hS : S ⊆ Nat.primeFactors 105 := by
    intro p hp
    exact
      Nat.mem_primeFactors.mpr
        ⟨(show ∀ p ∈ S, Nat.Prime p by decide) p hp, (show ∀ p ∈ S, p ∣ 105 by decide) p hp, by
          decide⟩
  let r : S := ⟨3, by decide⟩
  let j (i : Fin 2) : S := if i = 0 then ⟨5, by decide⟩ else ⟨7, by decide⟩
  let χ := (sharedSignProducts r j).comp (primeFactorSignMap S hS)
  have hj : Function.Injective j := by decide
  have hr : ∀ i, j i ≠ r := by decide
  have hχ : Function.Surjective χ :=
    (sharedSignProducts_surjective r j hj hr).comp (primeFactorSignMap_surjective S hS (by decide))
  refine ⟨χ, hχ, ?_, ?_⟩
  · intro n hn i
    have he : ∀ i : Fin 2, r.val * (j i).val = if i = 0 then 15 else 21 := by decide
    exact (sharedSignProducts_label S hS r j hn i).trans (congrArg (jacobiSym (n : ℤ)) (he i))
  · intro v _
    rw [card_product_sign_preimage χ hχ v, Fintype.card_fin]
    have h : Nat.totient 105 / 2 ^ 2 = 12 := by decide
    rw [h]
    split_ifs <;> decide

/-- Four primes congruent to three modulo four attain the four-signature upper bound
for the product triple. The coordinates at 15 and 21 distinguish all four primes. -/
theorem product_triple_four_signatures :
    let P : Finset ℕ := {11, 19, 43, 47}
    (∀ p ∈ P, p.Prime ∧ p % 4 = 3) ∧ legendreSignatureCount {15, 21, 35} P = 4 := by
  intro P
  have hp : ∀ p ∈ P, Nat.Prime p ∧ p % 4 = 3 := by decide
  have hinj :
    ∀ p ∈ P,
      ∀ q ∈ P,
        ((jacobiSym 15 p = 1 ↔ jacobiSym 15 q = 1) ∧ (jacobiSym 21 p = 1 ↔ jacobiSym 21 q = 1)) →
          p = q := by
    decide +kernel
  refine ⟨hp, (Finset.card_image_iff.mpr ?_).trans (show P.card = 4 by decide)⟩
  intro p hP q hQ he
  have coord (a : ℕ) (ha : a ∈ ({15, 21, 35} : Finset ℕ)) :
    jacobiSym (a : ℤ) p = 1 ↔ jacobiSym (a : ℤ) q = 1 := by
    have h := congrFun he ⟨a, ha⟩
    simp only [legendreSignature, dite_eq_left (hp p hP).1, dite_eq_left (hp q hQ).1,
      jacobiSym.legendreSym.to_jacobiSym] at h
    split_ifs at h with h₁ h₂ h₂
    · exact iff_of_true h₁ h₂
    · exact iff_of_false h₁ h₂
  exact hinj p hP q hQ ⟨coord 15 (by decide), coord 21 (by decide)⟩

/-- The product triple has square-class rank exactly two. Two generators give the
upper bound, while four realized signatures rule out rank at most one. -/
theorem squareClassRank_product_triple : squareClassRank {15, 21, 35} = 2 := by
  have hW : ∀ b ∈ ({15, 21, 35} : Finset ℕ), 0 < b := by decide
  have hV : ∀ b ∈ ({15, 21} : Finset ℕ), 0 < b := by decide
  have hu :=
    (squareClassRank_le_of_generators hV hW fifteen_twentyone_generate).trans
      (squareClassRank_le_card _ hV)
  obtain ⟨hp, he⟩ := product_triple_four_signatures
  have hl :=
    signatureCount_le_squareRank hW (fun p h => (hp p h).1)
      (by decide : ∀ p ∈ ({11, 19, 43, 47} : Finset ℕ), ∀ b ∈ ({15, 21, 35} : Finset ℕ), ¬p ∣ b)
  rw [he] at hl
  exact
    le_antisymm (hu.trans (by decide))
      ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
        (show 2 ^ 2 ≤ 2 ^ squareClassRank {15, 21, 35} from hl))

/-- At the seed primes dividing 105 the product triple retains its full rank two,
so the general intersection-basis construction supplies two independent signs. -/
theorem product_triple_seed_rank :
    Module.finrank (ZMod 2) (seedClassIntersection {15, 21, 35} {3, 5, 7}) = 2 := by
  apply (seed_rank_eq_of_supported _ _ ?_).trans squareClassRank_product_triple
  intro b hb p hp
  have h : ∀ b ∈ ({15, 21, 35} : Finset ℕ), b.primeFactors ⊆ {3, 5, 7} := by decide +kernel
  have hz := b.factorization.notMem_support_iff.mp (fun hm => hp (h b hb hm))
  simp only [squareClassVector, hz, Nat.cast_zero]

end PseudoPrime.PrimeTest.MillerRabin.AGP
