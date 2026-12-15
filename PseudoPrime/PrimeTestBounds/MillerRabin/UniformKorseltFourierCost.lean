/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.NumberTheory.SubgroupFourierCost
public import PseudoPrime.PrimeTest.MillerRabin.Decomposition
public import PseudoPrime.PrimeTestBounds.MillerRabin.UniformKorseltFactors
import PseudoPrime.PrimeTest.MillerRabin.PairedQuadraticAnnihilator
import PseudoPrime.PrimeTest.MillerRabin.SynchronizedCyclic
import PseudoPrime.PrimeTestBounds.MillerRabin.QuadraticPairSign

/-! # Fourier conductor cost for uniform Korselt triples -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- A divisor of a squarefree product of three increasing primes is at least
the product of the first two if it is neither one nor a single prime factor. -/
private theorem pair_le_of_divisor {p q r n d : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) (hn : n = p * q * r) (hnSF : Squarefree n) (hd : d ∣ n) (h1 : d ≠ 1)
    (hP : d ≠ p) (hQ : d ≠ q) (hR : d ≠ r) : p * q ≤ d := by
  have hfac (x : ℕ) (hx : x.Prime) (hxd : x ∣ d) : x = p ∨ x = q ∨ x = r := by
    have hxprod := hn ▸ hxd.trans hd
    rcases hx.dvd_mul.mp hxprod with h | h
    · rcases hx.dvd_mul.mp h with h | h
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hx hp).mp h)
      · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hx hq).mp h))
    · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hx hr).mp h))
  have hcard : 1 < d.primeFactors.card := by
    by_contra! h
    have hprod := Nat.prod_primeFactors_of_squarefree (hnSF.squarefree_of_dvd hd)
    rcases Nat.eq_zero_or_pos d.primeFactors.card with h0 | hpos
    · rw [Finset.card_eq_zero.mp h0, Finset.prod_empty] at hprod
      exact h1 hprod.symm
    · obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (Nat.le_antisymm h hpos)
      have hxmem : x ∈ d.primeFactors := hx ▸ Finset.mem_singleton_self x
      rw [hx, Finset.prod_singleton] at hprod
      have hxP := Nat.mem_primeFactors.mp hxmem
      rcases hfac x hxP.1 hxP.2.1 with h | h | h
      · exact hP (hprod.symm.trans h)
      · exact hQ (hprod.symm.trans h)
      · exact hR (hprod.symm.trans h)
  have hpair (x y : ℕ) (hx : x ∈ d.primeFactors) (hy : y ∈ d.primeFactors) (hxy : x < y) :
    p * q ≤ d := by
    obtain ⟨hxP, hxD, hd₀⟩ := Nat.mem_primeFactors.mp hx
    obtain ⟨hyP, hyD, _⟩ := Nat.mem_primeFactors.mp hy
    have hxlo : p ≤ x := by
      rcases hfac x hxP hxD with h | h | h
      · exact h.ge
      · exact hpq.le.trans_eq h.symm
      · exact (hpq.trans hqr).le.trans_eq h.symm
    have hylo : q ≤ y := by
      rcases hfac y hyP hyD with h | h | h
      · exact ((hxlo.trans_lt hxy).ne h.symm).elim
      · exact h.ge
      · exact hqr.le.trans_eq h.symm
    exact
      (Nat.mul_le_mul hxlo hylo).trans
        (Nat.le_of_dvd (Nat.pos_of_ne_zero hd₀)
          (((Nat.coprime_primes hxP hyP).mpr hxy.ne).mul_dvd_of_dvd_of_dvd hxD hyD))
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hcard
  exact (lt_or_gt_of_ne hxy).elim (hpair x y hx hy) (hpair y x hy hx)

/-- A subgroup of a uniform Korselt triple's units which surjects to each
prime coordinate has no nonprincipal annihilator conductor below `p * q`.
Surjectivity rules out each single-prime conductor, including the largest one. -/
theorem ukt_ann_conductor_ge {n p q r : ℕ} [NeZero n] (hu : UniformKorseltTriple n) (hp : p.Prime)
    (hq : q.Prime) (hr : r.Prime) (hpq : p < q) (hqr : q < r) (hn : n = p * q * r)
    (H : Subgroup (ZMod n)ˣ) (hpD : p ∣ n) (hqD : q ∣ n) (hrD : r ∣ n)
    (hP : Function.Surjective (fun u : H ↦ ZMod.unitsMap hpD u.val))
    (hQ : Function.Surjective (fun u : H ↦ ZMod.unitsMap hqD u.val))
    (hR : Function.Surjective (fun u : H ↦ ZMod.unitsMap hrD u.val)) (χ : DirichletCharacter ℂ n)
    (hχ : χ ∈ NumberTheory.subgroupAnnihilator H) (hne : χ ≠ 1) : p * q ≤ χ.conductor := by
  exact
    pair_le_of_divisor hp hq hr hpq hqr hn hu.1 χ.conductor_dvd_level
      (fun h ↦ hne (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr h))
      (NumberTheory.conductor_ne_of_surjective_units H hpD hP χ hχ hne)
      (NumberTheory.conductor_ne_of_surjective_units H hqD hQ χ hχ hne)
      (NumberTheory.conductor_ne_of_surjective_units H hrD hR χ hχ hne)

/-- The UKT Fourier cost is at least the full-unit mean times `log (p * q)`
once a subgroup of passing bases surjecting onto all three prime coordinates
is supplied. This isolates the subgroup construction from the cost argument. -/
theorem ukt_fourier_cost_ge_of_subgroup {n p q r : ℕ} [NeZero n] (hu : UniformKorseltTriple n)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p < q) (hqr : q < r) (hn : n = p * q * r)
    (H : Subgroup (ZMod n)ˣ) (F : (ZMod n)ˣ → ℝ)
    (hpass : ∀ u : (ZMod n)ˣ, PrimeTest.StrongMillerRabinPass n (u : ZMod n) → F u ≤ 0)
    (hH : ∀ u ∈ H, PrimeTest.StrongMillerRabinPass n (u : ZMod n)) (hpD : p ∣ n) (hqD : q ∣ n)
    (hrD : r ∣ n) (hP : Function.Surjective (fun u : H ↦ ZMod.unitsMap hpD u.val))
    (hQ : Function.Surjective (fun u : H ↦ ZMod.unitsMap hqD u.val))
    (hR : Function.Surjective (fun u : H ↦ ZMod.unitsMap hrD u.val)) :
    letI : DecidableEq (DirichletCharacter ℂ n) := Classical.decEq _
    ((∑ u : (ZMod n)ˣ, F u) / (Fintype.card (ZMod n)ˣ : ℝ)) * Real.log (p * q : ℕ) ≤
      ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ n),
        ‖NumberTheory.unitFourierCoeff F χ‖ * Real.log χ.conductor := by
  exact
    NumberTheory.unit_log_conductor_cost_ge F H (fun u hu ↦ hpass u (hH u hu))
      (Nat.mul_pos hp.pos hq.pos)
      (ukt_ann_conductor_ge hu hp hq hr hpq hqr hn H hpD hqD hrD hP hQ hR)

/-- For an odd uniform Korselt triple, averaging over a cyclic subgroup of
passing bases bounds the Fourier conductor cost below by the full-unit mean
times the logarithm of the product of the two smallest prime factors. -/
theorem ukt_fourier_cost_ge {n p q r : ℕ} [NeZero n] (h₁ : 1 < n) (ho : Odd n)
    (hu : UniformKorseltTriple n) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p < q)
    (hqr : q < r) (hn : n = p * q * r) (F : (ZMod n)ˣ → ℝ)
    (hpass : ∀ u : (ZMod n)ˣ, PrimeTest.StrongMillerRabinPass n (u : ZMod n) → F u ≤ 0) :
    letI : DecidableEq (DirichletCharacter ℂ n) := Classical.decEq _
    ((∑ u : (ZMod n)ˣ, F u) / (Fintype.card (ZMod n)ˣ : ℝ)) * Real.log (p * q : ℕ) ≤
      ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ n),
        ‖NumberTheory.unitFourierCoeff F χ‖ * Real.log χ.conductor := by
  subst n
  let : Fact p.Prime := ⟨hp⟩
  let : Fact q.Prime := ⟨hq⟩
  let : Fact r.Prime := ⟨hr⟩
  have dp := (dvd_mul_right p q).trans (dvd_mul_right (p * q) r)
  have dq := (dvd_mul_left q p).trans (dvd_mul_right (p * q) r)
  have dr := dvd_mul_left r (p * q)
  have hprime (s : ℕ) (hs : s ∈ [p, q, r]) : s.Prime := by
    rcases List.mem_cons.mp hs with rfl | hs
    · exact hp
    rcases List.mem_cons.mp hs with rfl | hs
    · exact hq
    exact List.mem_singleton.mp hs ▸ hr
  have hd (s : ℕ) (hs : s ∈ [p, q, r]) : s ∣ p * q * r := by
    simpa only [List.prod_cons, List.prod_nil, mul_one, mul_assoc] using List.dvd_prod hs
  obtain ⟨g, hg, hP, hQ, hR⟩ :=
    PrimeTest.exists_cyclic_passing_triple hpq.ne (hpq.trans hqr).ne hqr.ne ho h₁ dp dq dr
      (fun s hs ↦ hu.2.2.1 s (hprime s hs) (hd s hs))
      (fun s hs ↦ hu.2.2.2 s p (hprime s hs) hp (hd s hs) dp)
  exact
    ukt_fourier_cost_ge_of_subgroup hu hp hq hr hpq hqr rfl (Subgroup.zpowers g) F hpass hg dp dq dr
      hP hQ hR

/-- Two distinct odd factors with matching Korselt valuations supply a real
detector of mean one and Fourier cost exactly `log (p * q)`. Its sole
nonprincipal coefficient belongs to the lifted paired quadratic character. -/
theorem pair_fourier_cost_attained {n p q : ℕ} [NeZero n] (hn : 1 < n) (ho : Odd n) (hp : p.Prime)
    (hq : q.Prime) (hpq : p ≠ q) (hop : Odd p) (hoq : Odd q) (hpn : p ∣ n) (hqn : q ∣ n)
    (hpk : p - 1 ∣ n - 1) (hqk : q - 1 ∣ n - 1)
    (hv : padicValNat 2 (q - 1) = padicValNat 2 (p - 1)) :
    letI : DecidableEq (DirichletCharacter ℂ n) := Classical.decEq _
    ∃ F : (ZMod n)ˣ → ℝ,
      (∀ u : (ZMod n)ˣ, PrimeTest.StrongMillerRabinPass n (u : ZMod n) → F u ≤ 0) ∧
        (∑ u : (ZMod n)ˣ, F u) / (Fintype.card (ZMod n)ˣ : ℝ) = 1 ∧
        (∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ n),
            ‖NumberTheory.unitFourierCoeff F χ‖ * Real.log χ.conductor) =
          Real.log (p * q : ℕ) := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let : Fact q.Prime := ⟨hq⟩
  let : NeZero p := ⟨hp.ne_zero⟩
  let : NeZero q := ⟨hq.ne_zero⟩
  let : Fact (2 < p) := ⟨hp.two_le.lt_of_ne (hop.ne_two_of_dvd_nat dvd_rfl).symm⟩
  let : Fact (2 < q) := ⟨hq.two_le.lt_of_ne (hoq.ne_two_of_dvd_nat dvd_rfl).symm⟩
  let ψ :=
    (NumberTheory.complexJacobiNumeratorCharacter p hop).changeLevel hpn *
      (NumberTheory.complexJacobiNumeratorCharacter q hoq).changeLevel hqn
  have hcond : ψ.conductor = p * q :=
    PrimeTest.paired_quadraticCharacter_conductor hop hoq hpn hqn hpq
  have hψ : ψ ≠ 1 := by
    intro he
    rw [he, DirichletCharacter.conductor_one] at hcond
    exact (hp.one_lt.trans_le (Nat.le_mul_of_pos_right p hq.pos)).ne hcond
  have hpair (u : (ZMod n)ˣ) :
    ψ (u : ZMod n) =
      NumberTheory.complexJacobiNumeratorCharacter (p * q) (hop.mul hoq)
        ((u : ZMod n).val : ℕ) := by
    dsimp only [ψ]
    rw [MulChar.mul_apply, DirichletCharacter.changeLevel_eq_cast_of_dvd,
      DirichletCharacter.changeLevel_eq_cast_of_dvd, ZMod.cast_eq_val, ZMod.cast_eq_val]
    rw [← Int.cast_natCast (R := ZMod p), ← Int.cast_natCast (R := ZMod q), ←
      Int.cast_natCast (R := ZMod (p * q))]
    simp only [NumberTheory.complexJacobiNumeratorCharacter_apply_int, jacobiSym.mul_right,
      Int.cast_mul]
  have hreal (u : (ZMod n)ˣ) : ((ψ (u : ZMod n)).re : ℂ) = ψ (u : ZMod n) := by
    rw [hpair]
    rw [← Int.cast_natCast, NumberTheory.complexJacobiNumeratorCharacter_apply_int]
    exact Complex.ofReal_intCast _
  refine ⟨fun u ↦ 1 - (ψ (u : ZMod n)).re, ?_, ?_⟩
  · intro u hu
    have hd := ((Nat.coprime_primes hp hq).mpr hpq).mul_dvd_of_dvd_of_dvd hpn hqn
    have hu' : PrimeTest.StrongMillerRabinPass n ((u : ZMod n).val : ZMod n) := by
      simpa only [ZMod.natCast_zmod_val] using hu
    change 1 - (ψ (u : ZMod n)).re ≤ 0
    rw [hpair, pair_character_nat_eq_one hn ho hop hoq hpn hqn hd hpk hqk hv _ hu', Complex.one_re,
      sub_self]
  · have h := NumberTheory.unit_fourier_cost_real_char ψ hψ hreal (fun χ ↦ Real.log χ.conductor)
    rw [hcond] at h
    exact h

/-- An odd uniform Korselt triple admits a mean-one detector attaining the
Fourier conductor cost lower bound. Use the lifted quadratic character of
the product of the two smallest prime factors. -/
theorem ukt_fourier_cost_attained {n p q r : ℕ} [NeZero n] (h₁ : 1 < n) (ho : Odd n)
    (hu : UniformKorseltTriple n) (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hn : n = p * q * r) :
    letI : DecidableEq (DirichletCharacter ℂ n) := Classical.decEq _
    ∃ F : (ZMod n)ˣ → ℝ,
      (∀ u : (ZMod n)ˣ, PrimeTest.StrongMillerRabinPass n (u : ZMod n) → F u ≤ 0) ∧
        (∑ u : (ZMod n)ˣ, F u) / (Fintype.card (ZMod n)ˣ : ℝ) = 1 ∧
        (∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ n),
            ‖NumberTheory.unitFourierCoeff F χ‖ * Real.log χ.conductor) =
          Real.log (p * q : ℕ) := by
  have dp : p ∣ n := hn ▸ (dvd_mul_right p q).trans (dvd_mul_right (p * q) r)
  have dq : q ∣ n := hn ▸ (dvd_mul_left q p).trans (dvd_mul_right (p * q) r)
  exact
    pair_fourier_cost_attained h₁ ho hp hq hpq.ne (ho.of_dvd_nat dp) (ho.of_dvd_nat dq) dp dq
      (hu.2.2.1 p hp dp) (hu.2.2.1 q hq dq) (hu.2.2.2 q p hq hp dq dp)

end PseudoPrime.PrimeTestBounds.MillerRabin
