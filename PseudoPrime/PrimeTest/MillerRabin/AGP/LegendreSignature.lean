/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTest.MillerRabin.AGP.LocalLegendreCriterion
public import PseudoPrime.PrimeTest.MillerRabin.AGP.CarmichaelConstruction
public import PseudoPrime.PrimeTest.MillerRabin.AGP.UnitSubsetProduct
public import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Nat.Factorization.Root
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-! # Legendre sign classes for finite sets of bases

This file selects a large class of primes that have the same Legendre signs at
every base in a fixed finite set.
-/

@[expose] public section

namespace PseudoPrime.PrimeTest.MillerRabin.AGP

/-- Encode the Legendre signs of a prime on a finite set of bases. When
no base is divisible by the prime, the Boolean code distinguishes both signs. -/
noncomputable def legendreSignature (W : Finset ℕ) (p : ℕ) : { b // b ∈ W } → Bool := fun b =>
  if hp : p.Prime then if @legendreSym p ⟨hp⟩ (b.val : ℤ) = 1 then true else false else false

/-- Count only the Boolean Legendre signatures realized in the supplied set. -/
noncomputable def legendreSignatureCount (W P : Finset ℕ) : ℕ := by
  classical exact (P.image (legendreSignature W)).card

/-- The number of realized signatures is at most the number of Boolean
vectors on the base set. -/
theorem legendreSignatureCount_le (W P : Finset ℕ) : legendreSignatureCount W P ≤ 2 ^ W.card := by
  classical
  unfold legendreSignatureCount
  refine (Finset.card_le_univ _).trans_eq ?_
  rw [Fintype.card_fun, Fintype.card_coe]
  rfl

/-- If the realized signature count times `N` is below the prime count,
one realized class contains more than `N` primes. Nonvanishing recovers
equality of the Legendre signs from equality of the Boolean codes. -/
theorem exists_large_realized_signature_class {P : Finset ℕ} (W : Finset ℕ) (N : ℕ)
    (hprime : ∀ p ∈ P, Nat.Prime p) (hnotdiv : ∀ p ∈ P, ∀ b ∈ W, ¬p ∣ b)
    (hsize : legendreSignatureCount W P * N < P.card) :
    ∃ Q : Finset ℕ,
      Q ⊆ P ∧
        (∀ p ∈ Q, Nat.Prime p) ∧
        N < Q.card ∧
        ∀ p ∈ Q,
          ∀ q ∈ Q,
            ∀ b ∈ W,
              ∀ (hp : Nat.Prime p) (hq : Nat.Prime q),
                @legendreSym p ⟨hp⟩ (b : ℤ) = @legendreSym q ⟨hq⟩ (b : ℤ) := by
  classical
  let color := legendreSignature W
  let T := P.image color
  have hmap : ∀ p ∈ P, color p ∈ T := fun p hp => Finset.mem_image_of_mem color hp
  obtain ⟨c, _, hc⟩ :=
    Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to (s := P) (t := T) (f := color) (n := N)
      hmap hsize
  let Q := P.filter fun p => color p = c
  refine ⟨Q, ?_, ?_, ?_, ?_⟩
  · intro p hp
    exact (Finset.mem_filter.mp hp).1
  · intro p hp
    exact hprime p ((Finset.mem_filter.mp hp).1)
  · simpa only [Q, Finset.card_filter] using hc
  · intro p hp q hq b hb hpPrime hqPrime
    have hpP : p ∈ P := (Finset.mem_filter.mp hp).1
    have hqP : q ∈ P := (Finset.mem_filter.mp hq).1
    have hcP : color p = c := (Finset.mem_filter.mp hp).2
    have hcQ : color q = c := (Finset.mem_filter.mp hq).2
    have hcolor : color p = color q := hcP.trans hcQ.symm
    have hvalue : color p ⟨b, hb⟩ = color q ⟨b, hb⟩ := congrFun hcolor ⟨b, hb⟩
    have hpz : ((b : ℤ) : ZMod p) ≠ 0 := by
      intro hz
      have hZ : (p : ℤ) ∣ (b : ℤ) := (ZMod.intCast_zmod_eq_zero_iff_dvd (b : ℤ) p).mp hz
      exact hnotdiv p hpP b hb (Int.natCast_dvd_natCast.mp hZ)
    have hqz : ((b : ℤ) : ZMod q) ≠ 0 := by
      intro hz
      have hZ : (q : ℤ) ∣ (b : ℤ) := (ZMod.intCast_zmod_eq_zero_iff_dvd (b : ℤ) q).mp hz
      exact hnotdiv q hqP b hb (Int.natCast_dvd_natCast.mp hZ)
    rcases @legendreSym.eq_one_or_neg_one p ⟨hpPrime⟩ (b : ℤ) hpz with hpOne | hpNeg
    · have hcp : color p ⟨b, hb⟩ = true := by
        simp only [color, legendreSignature, dite_eq_left hpPrime, ite_eq_left hpOne]
      have hcq : color q ⟨b, hb⟩ = true := hvalue.symm.trans hcp
      have hqOne : @legendreSym q ⟨hqPrime⟩ (b : ℤ) = 1 := by
        rcases @legendreSym.eq_one_or_neg_one q ⟨hqPrime⟩ (b : ℤ) hqz with h | h
        · exact h
        · have hqcode : color q ⟨b, hb⟩ = false := by
            have hqnot : @legendreSym q ⟨hqPrime⟩ (b : ℤ) ≠ 1 := by
              rw [h]
              norm_num only
            simp only [color, legendreSignature, dite_eq_left hqPrime, ite_eq_right hqnot]
          rw [hqcode] at hcq
          cases hcq
      exact hpOne.trans hqOne.symm
    · have hpnot : @legendreSym p ⟨hpPrime⟩ (b : ℤ) ≠ 1 := by
        rw [hpNeg]
        norm_num only
      have hcp : color p ⟨b, hb⟩ = false := by
        simp only [color, legendreSignature, dite_eq_left hpPrime, ite_eq_right hpnot]
      have hcq : color q ⟨b, hb⟩ = false := hvalue.symm.trans hcp
      have hqNeg : @legendreSym q ⟨hqPrime⟩ (b : ℤ) = -1 := by
        rcases @legendreSym.eq_one_or_neg_one q ⟨hqPrime⟩ (b : ℤ) hqz with h | h
        · have hqcode : color q ⟨b, hb⟩ = true := by
            simp only [color, legendreSignature, dite_eq_left hqPrime, ite_eq_left h]
          rw [hqcode] at hcq
          cases hcq
        · exact h
      exact hpNeg.trans hqNeg.symm

/--
Inputs: `P` is a finite set of primes, none of which divides any base in `W`.
The number of primes exceeds `N` times the number `2 ^ W.card` of sign vectors.

Claim: some subset `Q` contains more than `N` primes and every pair in `Q` has
the same Legendre symbol at every base in `W`.

Content: nonzero Legendre symbols at prime moduli are either `1` or `-1`, so
there are at most two choices per base and at most `2 ^ W.card` sign vectors.

Proof: encode each prime by its Boolean sign vector, apply the finite
pigeonhole principle, and use nonvanishing to recover equality of symbols.

Role: this is the sign-class selection step in the AGP construction. A separate
subset-product theorem must still provide the required Carmichael congruence.
-/
theorem exists_large_common_legendre_signature_class {P : Finset ℕ} (W : Finset ℕ) (N : ℕ)
    (hprime : ∀ p ∈ P, Nat.Prime p) (hnotdiv : ∀ p ∈ P, ∀ b ∈ W, ¬p ∣ b)
    (hsize : 2 ^ W.card * N < P.card) :
    ∃ Q : Finset ℕ,
      Q ⊆ P ∧
        (∀ p ∈ Q, Nat.Prime p) ∧
        N < Q.card ∧
        ∀ p ∈ Q,
          ∀ q ∈ Q,
            ∀ b ∈ W,
              ∀ (hp : Nat.Prime p) (hq : Nat.Prime q),
                @legendreSym p ⟨hp⟩ (b : ℤ) = @legendreSym q ⟨hq⟩ (b : ℤ) := by
  exact
    exists_large_realized_signature_class W N hprime hnotdiv
      ((Nat.mul_le_mul_right N (legendreSignatureCount_le W P)).trans_lt hsize)

/--
Inputs: a sufficiently large set of primes coprime to `L`, each of the form
`d * k + 1` with `d ∣ L`, where `k` is coprime to `L`.

Claim: an exceptional-prime-free subset has at least two elements, its product
is Carmichael, and its product is one modulo `L`.

Content: the erased Fourier subset product supplies the unit congruence, while
the progression conditions supply the congruence modulo `k` and the Korselt
divisibilities.

Proof: obtain the subset with at least two elements, restrict the prime and
progression conditions to it, and apply the finite-product theorem.

Role: this is the P2 Carmichael construction before the Legendre-signature
selection step.
-/
theorem exists_carmichael_subset_of_progression_primes (L : ℕ) [NeZero L] (hL : 2 < L)
    (hlambda : 3 ≤ ArithmeticFunction.carmichael L) [NeZero (ArithmeticFunction.carmichael L)]
    (P : Finset ℕ) (k : ℕ) (hkL : Nat.Coprime k L) (hprime : ∀ p ∈ P, Nat.Prime p)
    (hcoprime : ∀ p ∈ P, Nat.Coprime p L) (hprogression : ∀ p ∈ P, ∃ d, d ∣ L ∧ p = d * k + 1)
    (hlarge : (ArithmeticFunction.carmichael L : ℝ) * Real.log L < P.card) :
    ∃ U : Finset ℕ,
      U ⊆ P.erase (k * L + 1) ∧
        2 ≤ U.card ∧
        Nat.IsCarmichael (∏ p ∈ U, p) ∧
        (∀ p ∈ U, p - 1 ∣ k * L) ∧ k * L ∣ (∏ p ∈ U, p) - 1 ∧ (∏ p ∈ U, (p : ZMod L)) = 1 := by
  obtain ⟨U, hUP, hcard, _, hmodL⟩ :=
    exists_two_or_more_unit_prod_one_of_progression L hL hlambda P k hkL hcoprime hprogression
      hlarge
  have hprimeU : ∀ p ∈ U, Nat.Prime p := by
    intro p hp
    exact hprime p ((Finset.mem_erase.mp (hUP hp)).2)
  have hprogressionU : ∀ p ∈ U, ∃ d, d ∣ L ∧ p = d * k + 1 := by
    intro p hp
    exact hprogression p ((Finset.mem_erase.mp (hUP hp)).2)
  obtain ⟨hcar, horder, hproductMod⟩ :=
    carmichael_primeProduct_of_progression L k hkL hprimeU hcard hprogressionU hmodL
  refine ⟨U, hUP, hcard, hcar, horder, hproductMod, hmodL⟩

/--
Inputs: `Q` is nonempty, no prime in `Q` divides a base in `W`, and each pair
of primes in `Q` has equal Legendre symbols at every such base.

Claim: for each base in `W`, all primes in `Q` have one common sign, either `1`
or `-1`.

Content: choose one prime in `Q` as the reference value; nonzero Legendre
symbols at prime moduli are signs.

Proof: use nondivisibility to rule out zero, apply the two-value Legendre
property, and transfer the reference value by pairwise equality.

Role: this converts the output of `exists_large_common_legendre_signature_class`
to the common-sign input of the P1 criterion.
-/
theorem common_legendre_sign_of_pairwise_signatures {Q : Finset ℕ} (W : Finset ℕ)
    (hprime : ∀ p ∈ Q, Nat.Prime p) (hnotdiv : ∀ p ∈ Q, ∀ b ∈ W, ¬p ∣ b)
    (hpair :
      ∀ p ∈ Q,
        ∀ q ∈ Q,
          ∀ b ∈ W,
            ∀ (hp : Nat.Prime p) (hq : Nat.Prime q),
              @legendreSym p ⟨hp⟩ (b : ℤ) = @legendreSym q ⟨hq⟩ (b : ℤ))
    (hQ : Q.Nonempty) :
    ∀ b ∈ W,
      ∃ σ : ℤ,
        (σ = 1 ∨ σ = -1) ∧ ∀ p ∈ Q, ∀ (hp : Nat.Prime p), @legendreSym p ⟨hp⟩ (b : ℤ) = σ := by
  intro b hb
  obtain ⟨p0, hp0⟩ := hQ
  have hp0Prime := hprime p0 hp0
  have hp0z : ((b : ℤ) : ZMod p0) ≠ 0 := by
    intro hz
    have hZ : (p0 : ℤ) ∣ (b : ℤ) := (ZMod.intCast_zmod_eq_zero_iff_dvd (b : ℤ) p0).mp hz
    exact hnotdiv p0 hp0 b hb (Int.natCast_dvd_natCast.mp hZ)
  rcases @legendreSym.eq_one_or_neg_one p0 ⟨hp0Prime⟩ (b : ℤ) hp0z with hOne | hNeg
  · refine ⟨1, Or.inl rfl, ?_⟩
    intro p hp hpp
    exact (hpair p hp p0 hp0 b hb hpp hp0Prime).trans hOne
  · refine ⟨-1, Or.inr rfl, ?_⟩
    intro p hp hpp
    exact (hpair p hp p0 hp0 b hb hpp hp0Prime).trans hNeg

/--
Inputs: a finite prime set `Q` whose members satisfy the common Korselt
divisibility condition, whose product is `1 mod K`, and whose Legendre
signatures agree at every base in `W`.

Claim: every base in `W` passes the strong Miller–Rabin test modulo the product
of `Q`.

Content: the common-sign lemma supplies P1's local condition, and the
Carmichael-product theorem supplies the modulus properties.

Proof: turn pairwise signature agreement into one sign per base, then apply the
finite-prime-product criterion.

Role: this assembles the sign-class and Carmichael-product parts of P2. The
finite-group subset-product theorem must still supply `Q` and its congruence.
-/
theorem strongMillerRabinPass_all_of_signature_class {Q : Finset ℕ} {K : ℕ} (W : Finset ℕ)
    (hprime : ∀ p ∈ Q, Nat.Prime p) (hcard : 2 ≤ Q.card) (horder : ∀ p ∈ Q, p - 1 ∣ K)
    (hproductMod : K ∣ (∏ p ∈ Q, p) - 1) (hpMod : ∀ p ∈ Q, p % 4 = 3) (hbase : ∀ b ∈ W, 0 < b)
    (hnotdiv : ∀ p ∈ Q, ∀ b ∈ W, ¬p ∣ b)
    (hpair :
      ∀ p ∈ Q,
        ∀ q ∈ Q,
          ∀ b ∈ W,
            ∀ (hp : Nat.Prime p) (hq : Nat.Prime q),
              @legendreSym p ⟨hp⟩ (b : ℤ) = @legendreSym q ⟨hq⟩ (b : ℤ)) :
    ∀ b ∈ W, PrimeTest.StrongMillerRabinPass (∏ p ∈ Q, p) (b : ZMod (∏ p ∈ Q, p)) := by
  have hQ : Q.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) hcard)
  have hcommon := common_legendre_sign_of_pairwise_signatures W hprime hnotdiv hpair hQ
  exact
    strongPass_all_of_finset_prime_product W hprime hcard horder hproductMod hpMod hbase
      (fun b hb p hp => hnotdiv p hp b hb) hcommon

/-- If two prime moduli have equal Legendre symbols at every prime base at
most `B`, they agree at every positive base at most `B`. Multiplicativity and
prime induction extend agreement to products, including repeated factors. -/
theorem legendre_eq_of_prime_bases {p q B b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h : ∀ a ∈ Nat.primesLE B, @legendreSym p ⟨hp⟩ (a : ℤ) = @legendreSym q ⟨hq⟩ (a : ℤ))
    (hb : 0 < b) (hbB : b ≤ B) : @legendreSym p ⟨hp⟩ (b : ℤ) = @legendreSym q ⟨hq⟩ (b : ℤ) := by
  revert hb hbB
  induction b using induction_on_primes with
  | zero => exact fun hzero _ => False.elim (Nat.lt_irrefl 0 hzero)
  | one =>
    intro _ _
    simp only [Nat.cast_one, legendreSym.at_one]
  | prime_mul a b ha ih =>
    intro hab habB
    have hb : 0 < b := Nat.pos_of_mul_pos_left hab
    have haB := (Nat.le_mul_of_pos_right a hb).trans habB
    have hbB := (Nat.le_mul_of_pos_left b ha.pos).trans habB
    rw [Nat.cast_mul, legendreSym.mul, legendreSym.mul, h a (Nat.mem_primesLE.mpr ⟨haB, ha⟩),
      ih hb hbB]

/-- A set of signature bases generates the square classes of the requested
bases if each requested base times a product of distinct generators is a square. -/
def GeneratesSquareClasses (V W : Finset ℕ) : Prop :=
  ∀ b ∈ W, ∃ U : Finset ℕ, U ⊆ V ∧ IsSquare (b * U.prod id)

/-- Record the parity of every prime exponent in a natural number. For
positive inputs, this vector represents its square class over `ZMod 2`. -/
def squareClassVector (n : ℕ) : ℕ → ZMod 2 := fun p ↦ n.factorization p

/-- The rank of the square classes of the given bases is the dimension of
the span of their prime-exponent parity vectors over `ZMod 2`. -/
noncomputable def squareClassRank (W : Finset ℕ) : ℕ :=
  Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range fun b : W ↦ squareClassVector b.val))

/-- A product of nonzero naturals adds their square-class vectors. -/
private theorem squareClassVector_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    squareClassVector (a * b) = squareClassVector a + squareClassVector b := by
  funext p
  simp only [squareClassVector, Nat.factorization_mul ha hb, Finsupp.add_apply, Nat.cast_add,
    Pi.add_apply]

/-- For nonzero inputs, a zero square-class vector gives a square. The
factorization of the floor square root has half of every prime exponent. -/
private theorem isSquare_of_vector_zero {n : ℕ} (hn : n ≠ 0) (h : squareClassVector n = 0) :
    IsSquare n := by
  let a := Nat.floorRoot 2 n
  have ha : a ≠ 0 := Nat.floorRoot_ne_zero.mpr ⟨by decide, hn⟩
  refine ⟨a, Nat.factorization_inj hn (mul_ne_zero ha ha) ?_⟩
  rw [← pow_two, Nat.factorization_pow, Nat.factorization_floorRoot]
  ext p
  have hp : (n.factorization p : ZMod 2) = 0 := congrFun h p
  have hd := (ZMod.natCast_eq_zero_iff _ _).mp hp
  change n.factorization p = 2 * (n.factorization p / 2)
  exact (Nat.mul_div_cancel' hd).symm

/-- The square-class vector of a finite product of positive factors is
the sum of the factor vectors. -/
private theorem squareClassVector_prod (U : Finset ℕ) (hU : ∀ u ∈ U, u ≠ 0) :
    squareClassVector (U.prod id) = ∑ u ∈ U, squareClassVector u := by
  funext p
  simp only [squareClassVector, Finset.sum_apply]
  rw [Nat.factorization_prod_apply (g := id) hU, Nat.cast_sum]
  rfl

/-- Choose a linearly independent subfamily of the parity vectors spanning
all the parity vectors. Its indices give a generating base subset whose size
is the square-class rank. The nonzero coefficients are exactly the selected factors. -/
theorem exists_square_class_basis (W : Finset ℕ) (hW : ∀ b ∈ W, 0 < b) :
    ∃ V ⊆ W, V.card = squareClassRank W ∧ GeneratesSquareClasses V W := by
  classical
  let f (b : W) := squareClassVector b.val
  obtain ⟨ι, i, hi, hspan, hlin⟩ := exists_linearIndependent' (ZMod 2) f
  let : Fintype ι := Fintype.ofInjective i hi
  let j (x : ι) : ℕ := (i x).val
  have hj : Function.Injective j := Subtype.val_injective.comp hi
  let V := Finset.univ.image j
  have hsub : V ⊆ W := by
    intro b hb
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hb
    exact (i x).property
  refine ⟨V, hsub, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hj, Finset.card_univ, squareClassRank, ← hspan,
      finrank_span_eq_card hlin]
  intro b hb
  have hmem : squareClassVector b ∈ Submodule.span (ZMod 2) (Set.range (f ∘ i)) :=
    hspan ▸ Submodule.subset_span (Set.mem_range_self (⟨b, hb⟩ : W))
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).mp hmem
  let I := Finset.univ.filter fun x : ι ↦ c x = 1
  let U := I.image j
  have hUV : U ⊆ V := Finset.image_subset_image (Finset.filter_subset _ _)
  have hsum : (∑ u ∈ U, squareClassVector u) = squareClassVector b := by
    rw [Finset.sum_image (fun x _ y _ h ↦ hj h), ← hc]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x _
    rcases (show ∀ x : ZMod 2, x = 0 ∨ x = 1 by decide) (c x) with h | h
    · rw [h, zero_smul, ite_eq_right (by decide : (0 : ZMod 2) ≠ 1)]
    · rw [h, one_smul, ite_eq_left rfl]
      rfl
  have hU (u : ℕ) (hu : u ∈ U) := (hW u (hsub (hUV hu))).ne'
  have hprod : U.prod id ≠ 0 := Finset.prod_ne_zero_iff.mpr hU
  refine ⟨U, hUV, isSquare_of_vector_zero (mul_ne_zero (hW b hb).ne' hprod) ?_⟩
  rw [squareClassVector_mul (hW b hb).ne' hprod, squareClassVector_prod U hU, hsum]
  funext p
  exact (show ∀ x : ZMod 2, x + x = 0 by decide) (squareClassVector b p)

/-- The square-class rank is at most the number of positive bases because
a basis can be selected from the original base set. -/
theorem squareClassRank_le_card (W : Finset ℕ) (hW : ∀ b ∈ W, 0 < b) :
    squareClassRank W ≤ W.card := by
  obtain ⟨V, hVW, hcard, _⟩ := exists_square_class_basis W hW
  exact hcard ▸ Finset.card_le_card hVW

/-- The bases six and ten also determine the square class of fifteen,
since the product of all three is the square of thirty. -/
theorem six_ten_generate_square_classes : GeneratesSquareClasses {6, 10} {6, 10, 15} := by
  intro b hb
  rcases Finset.mem_insert.mp hb with rfl | hb
  · exact ⟨{6}, by decide, ⟨6, by decide⟩⟩
  rcases Finset.mem_insert.mp hb with rfl | hb
  · exact ⟨{10}, by decide, ⟨10, by decide⟩⟩
  obtain rfl := Finset.mem_singleton.mp hb
  exact ⟨{6, 10}, by decide, ⟨30, by decide⟩⟩

/-- The Legendre symbol of a product is the product of the individual symbols. -/
private theorem legendre_finset_prod {p : ℕ} [Fact p.Prime] (U : Finset ℕ) :
    legendreSym p ((U.prod id : ℕ) : ℤ) = ∏ b ∈ U, legendreSym p (b : ℤ) := by
  classical
    induction U using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, Nat.cast_one, legendreSym.at_one]
  | insert b U hb ih =>
    rw [Finset.prod_insert hb, Finset.prod_insert hb, id_eq, Nat.cast_mul, legendreSym.mul, ih]

/-- When a base times a product of generators is a square, its Legendre
symbol is determined by the product of the generator symbols at any
prime avoiding all the factors. -/
private theorem legendre_mul_prod_eq_one {p b : ℕ} (hp : p.Prime) (U : Finset ℕ) (hb : ¬p ∣ b)
    (hU : ∀ a ∈ U, ¬p ∣ a) (hs : IsSquare (b * U.prod id)) :
    @legendreSym p ⟨hp⟩ (b : ℤ) * (∏ a ∈ U, @legendreSym p ⟨hp⟩ (a : ℤ)) = 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have hprod : ¬p ∣ U.prod id := fun hd ↦
    let ⟨a, ha, hpa⟩ := (hp.prime.dvd_finsetProd_iff id).mp hd
    hU a ha hpa
  have hnonzero : ¬p ∣ b * U.prod id := fun hd ↦ (hp.dvd_mul.mp hd).elim hb hprod
  obtain ⟨c, hc⟩ := hs
  have hcn : (c : ZMod p) ≠ 0 := by
    intro he
    have hd := (ZMod.natCast_eq_zero_iff c p).mp he
    exact hnonzero (hc ▸ dvd_mul_of_dvd_left hd c)
  rw [← legendre_finset_prod, ← legendreSym.mul, ← Nat.cast_mul, hc, Nat.cast_mul, ← pow_two]
  exact legendreSym.sq_one' p (a := (c : ℤ)) (by simpa only [Int.cast_natCast] using hcn)

/-- Agreement on square-class generators extends to every requested base,
provided both primes avoid the requested bases and the generators. -/
theorem legendre_eq_of_square_classes {p q : ℕ} (hp : p.Prime) (hq : q.Prime) {V W : Finset ℕ}
    (hVW : V ⊆ W) (hgen : GeneratesSquareClasses V W) (hpW : ∀ b ∈ W, ¬p ∣ b)
    (hqW : ∀ b ∈ W, ¬q ∣ b)
    (hsign : ∀ a ∈ V, @legendreSym p ⟨hp⟩ (a : ℤ) = @legendreSym q ⟨hq⟩ (a : ℤ)) :
    ∀ b ∈ W, @legendreSym p ⟨hp⟩ (b : ℤ) = @legendreSym q ⟨hq⟩ (b : ℤ) := by
  intro b hb
  obtain ⟨U, hUV, hs⟩ := hgen b hb
  have hep := legendre_mul_prod_eq_one hp U (hpW b hb) (fun a ha ↦ hpW a (hVW (hUV ha))) hs
  have heq := legendre_mul_prod_eq_one hq U (hqW b hb) (fun a ha ↦ hqW a (hVW (hUV ha))) hs
  rw [Finset.prod_congr rfl (fun a ha ↦ hsign a (hUV ha))] at hep
  exact mul_right_cancel₀ (right_ne_zero_of_mul_eq_one heq) (hep.trans heq.symm)

/-- Under the progression and signature-class size hypotheses for `V`, construct a Carmichael
subset passing every base in `W`. First trim the common signature class to one more
than the floor of the subset-product threshold, then extend the common symbols to `W`. -/
private theorem bounded_subset_of_signature (L : ℕ) [NeZero L] (hL : 2 < L)
    (hlambda : 3 ≤ ArithmeticFunction.carmichael L) [NeZero (ArithmeticFunction.carmichael L)]
    (V W P : Finset ℕ) (k : ℕ) (hkL : Nat.Coprime k L) (hprime : ∀ p ∈ P, Nat.Prime p)
    (hcoprime : ∀ p ∈ P, Nat.Coprime p L) (hprogression : ∀ p ∈ P, ∃ d, d ∣ L ∧ p = d * k + 1)
    (hpMod : ∀ p ∈ P, p % 4 = 3) (hbase : ∀ b ∈ W, 0 < b) (hnotdiv : ∀ p ∈ P, ∀ b ∈ W, ¬p ∣ b)
    (hVW : V ⊆ W)
    (hext :
      ∀ p q,
        ∀ (hp : p.Prime) (hq : q.Prime),
          (∀ b ∈ V, @legendreSym p ⟨hp⟩ (b : ℤ) = @legendreSym q ⟨hq⟩ (b : ℤ)) →
            ∀ b ∈ W, @legendreSym p ⟨hp⟩ (b : ℤ) = @legendreSym q ⟨hq⟩ (b : ℤ))
    (hsize : 2 ^ V.card * Nat.floor ((ArithmeticFunction.carmichael L : ℝ) * Real.log L) < P.card) :
    ∃ U : Finset ℕ,
      U ⊆ P ∧
        2 ≤ U.card ∧
        U.card ≤ Nat.floor ((ArithmeticFunction.carmichael L : ℝ) * Real.log L) + 1 ∧
        Nat.IsCarmichael (∏ p ∈ U, p) ∧
        ∀ b ∈ W, PrimeTest.StrongMillerRabinPass (∏ p ∈ U, p) (b : ZMod (∏ p ∈ U, p)) := by
  let N := Nat.floor ((ArithmeticFunction.carmichael L : ℝ) * Real.log L)
  obtain ⟨Qbig, hBigP, _, hBigN, hBigPair⟩ :=
    exists_large_common_legendre_signature_class V N hprime
      (fun p hp b hb => hnotdiv p hp b (hVW hb)) hsize
  obtain ⟨Q, hQbig, hQcard⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hBigN)
  have hQP := hQbig.trans hBigP
  have hQprime := fun p hp => hprime p (hQP hp)
  have hQN : N < Q.card := hQcard ▸ Nat.lt_succ_self N
  have hlargeQ : (ArithmeticFunction.carmichael L : ℝ) * Real.log L < Q.card := by
    apply (Nat.floor_lt (by positivity)).1
    simpa only [N] using hQN
  obtain ⟨U, hUQ, hUcard, hUcar, hUorder, hUproductMod, hUmodL⟩ :=
    exists_carmichael_subset_of_progression_primes L hL hlambda Q k hkL hQprime
      (fun p hp => hcoprime p (hQP hp)) (fun p hp => hprogression p (hQP hp)) hlargeQ
  have hprimeU : ∀ p ∈ U, Nat.Prime p := by
    intro p hp
    exact hQprime p ((Finset.mem_erase.mp (hUQ hp)).2)
  have hmod4U : ∀ p ∈ U, p % 4 = 3 := by
    intro p hp
    exact hpMod p (hQP ((Finset.mem_erase.mp (hUQ hp)).2))
  have hnotdivU : ∀ p ∈ U, ∀ b ∈ W, ¬p ∣ b := by
    intro p hp b hb
    exact hnotdiv p (hQP ((Finset.mem_erase.mp (hUQ hp)).2)) b hb
  have hpairU :
    ∀ p ∈ U,
      ∀ q ∈ U,
        ∀ b ∈ W,
          ∀ (hp : Nat.Prime p) (hq : Nat.Prime q),
            @legendreSym p ⟨hp⟩ (b : ℤ) = @legendreSym q ⟨hq⟩ (b : ℤ) := by
    intro p hp q hq b hb hpP hqP
    exact
      hext p q hpP hqP
        (fun a ha =>
          hBigPair p (hQbig (Finset.mem_erase.mp (hUQ hp)).2) q
            (hQbig (Finset.mem_erase.mp (hUQ hq)).2) a ha hpP hqP)
        b hb
  have hpass :=
    strongMillerRabinPass_all_of_signature_class (Q := U) (K := k * L) W hprimeU hUcard hUorder
      hUproductMod hmod4U hbase hnotdivU hpairU
  have hUsubQ : U ⊆ Q := fun _ hp => (Finset.mem_erase.mp (hUQ hp)).2
  have hbound := Finset.card_le_card hUsubQ
  rw [hQcard] at hbound
  exact ⟨U, hUsubQ.trans hQP, hUcard, hbound, hUcar, hpass⟩

/-- Under the progression and signature-class size hypotheses, construct a Carmichael
subset passing every base in `W`. First trim the common signature class to one more
than the floor of the subset-product threshold, which bounds the output cardinality. -/
theorem exists_bounded_carmichael_subset (L : ℕ) [NeZero L] (hL : 2 < L)
    (hlambda : 3 ≤ ArithmeticFunction.carmichael L) [NeZero (ArithmeticFunction.carmichael L)]
    (W P : Finset ℕ) (k : ℕ) (hkL : Nat.Coprime k L) (hprime : ∀ p ∈ P, Nat.Prime p)
    (hcoprime : ∀ p ∈ P, Nat.Coprime p L) (hprogression : ∀ p ∈ P, ∃ d, d ∣ L ∧ p = d * k + 1)
    (hpMod : ∀ p ∈ P, p % 4 = 3) (hbase : ∀ b ∈ W, 0 < b) (hnotdiv : ∀ p ∈ P, ∀ b ∈ W, ¬p ∣ b)
    (hsize : 2 ^ W.card * Nat.floor ((ArithmeticFunction.carmichael L : ℝ) * Real.log L) < P.card) :
    ∃ U : Finset ℕ,
      U ⊆ P ∧
        2 ≤ U.card ∧
        U.card ≤ Nat.floor ((ArithmeticFunction.carmichael L : ℝ) * Real.log L) + 1 ∧
        Nat.IsCarmichael (∏ p ∈ U, p) ∧
        ∀ b ∈ W, PrimeTest.StrongMillerRabinPass (∏ p ∈ U, p) (b : ZMod (∏ p ∈ U, p)) := by
  exact
    bounded_subset_of_signature L hL hlambda W W P k hkL hprime hcoprime hprogression hpMod hbase
      hnotdiv (fun _ h => h) (fun _ _ _ _ h => h) hsize

/-- If the supplied primes exceed `B`, count signature classes using only the
prime bases at most `B`. Extend the common signs multiplicatively to every
positive base up to `B` before applying the strong Miller–Rabin criterion. -/
theorem exists_bounded_subset_of_prime_bases (L : ℕ) [NeZero L] (hL : 2 < L)
    (hlambda : 3 ≤ ArithmeticFunction.carmichael L) [NeZero (ArithmeticFunction.carmichael L)]
    (B : ℕ) (P : Finset ℕ) (k : ℕ) (hkL : Nat.Coprime k L) (hprime : ∀ p ∈ P, Nat.Prime p)
    (hcoprime : ∀ p ∈ P, Nat.Coprime p L) (hprogression : ∀ p ∈ P, ∃ d, d ∣ L ∧ p = d * k + 1)
    (hpMod : ∀ p ∈ P, p % 4 = 3) (hlarge : ∀ p ∈ P, B < p)
    (hsize :
      2 ^ Nat.primeCounting B * Nat.floor ((ArithmeticFunction.carmichael L : ℝ) * Real.log L) <
        P.card) :
    ∃ U : Finset ℕ,
      U ⊆ P ∧
        2 ≤ U.card ∧
        U.card ≤ Nat.floor ((ArithmeticFunction.carmichael L : ℝ) * Real.log L) + 1 ∧
        Nat.IsCarmichael (∏ p ∈ U, p) ∧
        ∀ b ∈ Finset.Icc 1 B,
          PrimeTest.StrongMillerRabinPass (∏ p ∈ U, p) (b : ZMod (∏ p ∈ U, p)) := by
  have hbase : ∀ b ∈ Finset.Icc 1 B, 0 < b := fun _ hb =>
    Nat.zero_lt_one.trans_le (Finset.mem_Icc.mp hb).1
  have havoid : ∀ p ∈ P, ∀ b ∈ Finset.Icc 1 B, ¬p ∣ b := by
    intro p hp b hb hdvd
    exact
      (Nat.not_le_of_gt (hlarge p hp))
        ((Nat.le_of_dvd (hbase b hb) hdvd).trans (Finset.mem_Icc.mp hb).2)
  have hsub : Nat.primesLE B ⊆ Finset.Icc 1 B := by
    intro a ha
    exact Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primesLE ha).pos, Nat.le_of_mem_primesLE ha⟩
  apply
    bounded_subset_of_signature L hL hlambda (Nat.primesLE B) (Finset.Icc 1 B) P k hkL hprime
      hcoprime hprogression hpMod hbase havoid hsub
  · intro p q hp hq h b hb
    exact legendre_eq_of_prime_bases hp hq h (hbase b hb) (Finset.mem_Icc.mp hb).2
  · simpa only [Nat.primesLE_card_eq_primeCounting] using hsize

/--
Inputs: a sufficiently large finite prime set with the AGP progression,
coprimality, residue, and base-nondivisibility conditions.

Claim: a Carmichael product passes every strong Miller-Rabin test in `W`.

Content: partition the primes by their Legendre-sign vectors, then use the
exception-free subset product and Korselt conditions in one class.

Proof: choose a signature class larger than the floor of the subset-product
threshold, construct its Carmichael subset, and apply the P1 signature test.

Role: this assembles the finite combinatorial P2 construction from a supplied
prime set; producing such a set remains the P3 task.
-/
theorem exists_carmichael_strongPass_all_of_progression (L : ℕ) [NeZero L] (hL : 2 < L)
    (hlambda : 3 ≤ ArithmeticFunction.carmichael L) [NeZero (ArithmeticFunction.carmichael L)]
    (W P : Finset ℕ) (k : ℕ) (hkL : Nat.Coprime k L) (hprime : ∀ p ∈ P, Nat.Prime p)
    (hcoprime : ∀ p ∈ P, Nat.Coprime p L) (hprogression : ∀ p ∈ P, ∃ d, d ∣ L ∧ p = d * k + 1)
    (hpMod : ∀ p ∈ P, p % 4 = 3) (hbase : ∀ b ∈ W, 0 < b) (hnotdiv : ∀ p ∈ P, ∀ b ∈ W, ¬p ∣ b)
    (hsize : 2 ^ W.card * Nat.floor ((ArithmeticFunction.carmichael L : ℝ) * Real.log L) < P.card) :
    ∃ U : Finset ℕ,
      U ⊆ P ∧
        2 ≤ U.card ∧
        Nat.IsCarmichael (∏ p ∈ U, p) ∧
        ∀ b ∈ W, PrimeTest.StrongMillerRabinPass (∏ p ∈ U, p) (b : ZMod (∏ p ∈ U, p)) := by
  obtain ⟨U, hUP, hUcard, _, hcar, hpass⟩ :=
    exists_bounded_carmichael_subset L hL hlambda W P k hkL hprime hcoprime hprogression hpMod hbase
      hnotdiv hsize
  exact ⟨U, hUP, hUcard, hcar, hpass⟩

/-- A progression class with enough labels after the exceptional prime is erased
contains a Carmichael product with at most the totient segment length many factors. -/
theorem carmichael_subset_totient (L : ℕ) [NeZero L] (hlambda : 3 ≤ ArithmeticFunction.carmichael L)
    [NeZero (ArithmeticFunction.carmichael L)] (P : Finset ℕ) (k : ℕ) (hkL : Nat.Coprime k L)
    (hprime : ∀ p ∈ P, p.Prime) (hcoprime : ∀ p ∈ P, Nat.Coprime p L)
    (hprogression : ∀ p ∈ P, ∃ d, d ∣ L ∧ p = d * k + 1)
    (hlarge : totientProductCap L ≤ (P.erase (k * L + 1)).card) :
    ∃ U : Finset ℕ,
      U ⊆ P.erase (k * L + 1) ∧
        2 ≤ U.card ∧
        U.card ≤ totientProductCap L ∧
        Nat.IsCarmichael (∏ p ∈ U, p) ∧ (∀ p ∈ U, p - 1 ∣ k * L) ∧ k * L ∣ (∏ p ∈ U, p) - 1 := by
  obtain ⟨U, hU, hcard, hcap, hres⟩ :=
    progression_unitProd_totient L hlambda P k hkL hcoprime hprogression hlarge
  have hsub : U ⊆ P := fun _ hp => (Finset.mem_erase.mp (hU hp)).2
  obtain ⟨hcar, hdiv, hprod⟩ :=
    carmichael_primeProduct_of_progression L k hkL (fun p hp => hprime p (hsub hp)) hcard
      (fun p hp => hprogression p (hsub hp)) hres
  exact ⟨U, hU, hcard, hcap, hcar, hdiv, hprod⟩

/-- Select a common signature class, erase the exceptional label, and retain
the exact totient cap through the Korselt and strong Miller–Rabin criteria. -/
private theorem totient_subset_of_signature (L : ℕ) [NeZero L]
    (hlambda : 3 ≤ ArithmeticFunction.carmichael L) [NeZero (ArithmeticFunction.carmichael L)]
    (V W P : Finset ℕ) (k : ℕ) (hkL : Nat.Coprime k L) (hprime : ∀ p ∈ P, Nat.Prime p)
    (hcoprime : ∀ p ∈ P, Nat.Coprime p L) (hprogression : ∀ p ∈ P, ∃ d, d ∣ L ∧ p = d * k + 1)
    (hpMod : ∀ p ∈ P, p % 4 = 3) (hbase : ∀ b ∈ W, 0 < b) (hnotdiv : ∀ p ∈ P, ∀ b ∈ W, ¬p ∣ b)
    (hVW : V ⊆ W)
    (hext :
      ∀ p q,
        ∀ (hp : p.Prime) (hq : q.Prime),
          (∀ b ∈ V, @legendreSym p ⟨hp⟩ (b : ℤ) = @legendreSym q ⟨hq⟩ (b : ℤ)) →
            ∀ b ∈ W, @legendreSym p ⟨hp⟩ (b : ℤ) = @legendreSym q ⟨hq⟩ (b : ℤ))
    (hsize : 2 ^ V.card * totientProductCap L < P.card) :
    ∃ U : Finset ℕ,
      U ⊆ P ∧
        2 ≤ U.card ∧
        U.card ≤ totientProductCap L ∧
        Nat.IsCarmichael (∏ p ∈ U, p) ∧
        ∀ b ∈ W, PrimeTest.StrongMillerRabinPass (∏ p ∈ U, p) (b : ZMod (∏ p ∈ U, p)) := by
  let N := totientProductCap L
  obtain ⟨Qbig, hBigP, _, hBigN, hBigPair⟩ :=
    exists_large_common_legendre_signature_class V N hprime
      (fun p hp b hb => hnotdiv p hp b (hVW hb)) hsize
  have hlargeQ : totientProductCap L ≤ (Qbig.erase (k * L + 1)).card := by
    by_cases hx : k * L + 1 ∈ Qbig
    · rw [Finset.card_erase_of_mem hx]
      exact Nat.le_sub_one_of_lt hBigN
    · rw [Finset.erase_eq_of_notMem hx]
      exact hBigN.le
  obtain ⟨U, hUQ, hUcard, hcap, hUcar, hUorder, hUproductMod⟩ :=
    carmichael_subset_totient L hlambda Qbig k hkL (fun p hp => hprime p (hBigP hp))
      (fun p hp => hcoprime p (hBigP hp)) (fun p hp => hprogression p (hBigP hp)) hlargeQ
  have hprimeU : ∀ p ∈ U, Nat.Prime p := by
    intro p hp
    exact hprime p (hBigP ((Finset.mem_erase.mp (hUQ hp)).2))
  have hmod4U : ∀ p ∈ U, p % 4 = 3 := by
    intro p hp
    exact hpMod p (hBigP ((Finset.mem_erase.mp (hUQ hp)).2))
  have hnotdivU : ∀ p ∈ U, ∀ b ∈ W, ¬p ∣ b := by
    intro p hp b hb
    exact hnotdiv p (hBigP ((Finset.mem_erase.mp (hUQ hp)).2)) b hb
  have hpairU :
    ∀ p ∈ U,
      ∀ q ∈ U,
        ∀ b ∈ W,
          ∀ (hp : Nat.Prime p) (hq : Nat.Prime q),
            @legendreSym p ⟨hp⟩ (b : ℤ) = @legendreSym q ⟨hq⟩ (b : ℤ) := by
    intro p hp q hq b hb hpP hqP
    exact
      hext p q hpP hqP
        (fun a ha =>
          hBigPair p ((Finset.mem_erase.mp (hUQ hp)).2) q ((Finset.mem_erase.mp (hUQ hq)).2) a ha
            hpP hqP)
        b hb
  have hpass :=
    strongMillerRabinPass_all_of_signature_class (Q := U) (K := k * L) W hprimeU hUcard hUorder
      hUproductMod hmod4U hbase hnotdivU hpairU
  exact ⟨U, fun _ hp => hBigP (Finset.mem_erase.mp (hUQ hp)).2, hUcard, hcap, hUcar, hpass⟩

/-- A prime-base signature class of sufficient size gives a witness subset with at most
`totientProductCap L` factors, passing all positive bases at most `B`. -/
theorem totient_subset_of_prime_bases (L : ℕ) [NeZero L]
    (hlambda : 3 ≤ ArithmeticFunction.carmichael L) [NeZero (ArithmeticFunction.carmichael L)]
    (B : ℕ) (P : Finset ℕ) (k : ℕ) (hkL : Nat.Coprime k L) (hprime : ∀ p ∈ P, Nat.Prime p)
    (hcoprime : ∀ p ∈ P, Nat.Coprime p L) (hprogression : ∀ p ∈ P, ∃ d, d ∣ L ∧ p = d * k + 1)
    (hpMod : ∀ p ∈ P, p % 4 = 3) (hlarge : ∀ p ∈ P, B < p)
    (hsize : 2 ^ Nat.primeCounting B * totientProductCap L < P.card) :
    ∃ U : Finset ℕ,
      U ⊆ P ∧
        2 ≤ U.card ∧
        U.card ≤ totientProductCap L ∧
        Nat.IsCarmichael (∏ p ∈ U, p) ∧
        ∀ b ∈ Finset.Icc 1 B,
          PrimeTest.StrongMillerRabinPass (∏ p ∈ U, p) (b : ZMod (∏ p ∈ U, p)) := by
  have hbase : ∀ b ∈ Finset.Icc 1 B, 0 < b := fun _ hb =>
    Nat.zero_lt_one.trans_le (Finset.mem_Icc.mp hb).1
  have havoid : ∀ p ∈ P, ∀ b ∈ Finset.Icc 1 B, ¬p ∣ b := by
    intro p hp b hb hdvd
    exact
      (Nat.not_le_of_gt (hlarge p hp))
        ((Nat.le_of_dvd (hbase b hb) hdvd).trans (Finset.mem_Icc.mp hb).2)
  have hsub : Nat.primesLE B ⊆ Finset.Icc 1 B := by
    intro a ha
    exact Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primesLE ha).pos, Nat.le_of_mem_primesLE ha⟩
  apply
    totient_subset_of_signature L hlambda (Nat.primesLE B) (Finset.Icc 1 B) P k hkL hprime hcoprime
      hprogression hpMod hbase havoid hsub
  · intro p q hp hq h b hb
    exact legendre_eq_of_prime_bases hp hq h (hbase b hb) (Finset.mem_Icc.mp hb).2
  · simpa only [Nat.primesLE_card_eq_primeCounting] using hsize

/-- Erase the singleton exception before counting realized signatures.
A class with at least the totient segment length yields a Carmichael
subset whose size is between two and that length. -/
theorem totient_subset_of_signature_bases (L : ℕ) [NeZero L]
    (hlam : 3 ≤ ArithmeticFunction.carmichael L) [NeZero (ArithmeticFunction.carmichael L)]
    (V W P : Finset ℕ) (k : ℕ) (hkL : k.Coprime L) (hprime : ∀ p ∈ P, p.Prime)
    (hcop : ∀ p ∈ P, p.Coprime L) (hform : ∀ p ∈ P, ∃ d, d ∣ L ∧ p = d * k + 1)
    (hmod : ∀ p ∈ P, p % 4 = 3) (hW : ∀ b ∈ W, 0 < b) (havoid : ∀ p ∈ P, ∀ b ∈ W, ¬p ∣ b)
    (hVW : V ⊆ W)
    (hext :
      ∀ p ∈ P,
        ∀ q ∈ P,
          ∀ (hp : p.Prime) (hq : q.Prime),
            (∀ b ∈ V, @legendreSym p ⟨hp⟩ (b : ℤ) = @legendreSym q ⟨hq⟩ (b : ℤ)) →
              ∀ b ∈ W, @legendreSym p ⟨hp⟩ (b : ℤ) = @legendreSym q ⟨hq⟩ (b : ℤ)) :
    let P' := P.erase (k * L + 1)
    legendreSignatureCount V P' * (totientProductCap L - 1) < P'.card →
      ∃ U V : Finset ℕ,
        U ⊆ V ∧
          V ⊆ P' ∧
          V.card = totientProductCap L ∧
          2 ≤ U.card ∧
          Nat.IsCarmichael (∏ p ∈ U, p) ∧
          ∀ b ∈ W, PrimeTest.StrongMillerRabinPass (∏ p ∈ U, p) (b : ZMod (∏ p ∈ U, p)) := by
  dsimp only
  intro hsize
  let P' := P.erase (k * L + 1)
  have hP' : P' ⊆ P := Finset.erase_subset _ _
  obtain ⟨Q, hQ, hprimeQ, hcard, hsign⟩ :=
    exists_large_realized_signature_class V (totientProductCap L - 1)
      (fun p hp => hprime p (hP' hp)) (fun p hp b hb => havoid p (hP' hp) b (hVW hb)) hsize
  have hQerase : Q.erase (k * L + 1) = Q :=
    Finset.erase_eq_of_notMem (fun h => Finset.notMem_erase _ _ (hQ h))
  have hcap : totientProductCap L ≤ (Q.erase (k * L + 1)).card := by
    rw [hQerase]
    omega
  have hQP := hQ.trans hP'
  obtain ⟨U, hU, hU₂, hUcap, hcar, hUorder, hUprod⟩ :=
    carmichael_subset_totient L hlam Q k hkL hprimeQ (fun p hp => hcop p (hQP hp))
      (fun p hp => hform p (hQP hp)) hcap
  rw [hQerase] at hU
  have hUP := hU.trans hQP
  have hpass :=
    strongMillerRabinPass_all_of_signature_class (Q := U) (K := k * L) W
      (fun p hp => hprime p (hUP hp)) hU₂ hUorder hUprod (fun p hp => hmod p (hUP hp)) hW
      (fun p hp => havoid p (hUP hp))
      (fun p hp q hq b hb hpP hqP =>
        hext p (hUP hp) q (hUP hq) hpP hqP (fun a ha => hsign p (hU hp) q (hU hq) a ha hpP hqP) b
          hb)
  have hQcap : totientProductCap L ≤ Q.card := by rwa [hQerase] at hcap
  obtain ⟨V, hUV, hVQ, hVcap⟩ := Finset.exists_subsuperset_card_eq hU hUcap hQcap
  exact ⟨U, V, hUV, hVQ.trans hQ, hVcap, hU₂, hcar, hpass⟩

/-- A square-class generating subset suffices for the signature
pigeonhole step. Its realized signature count determines how many
candidate primes suffice to construct a witness for all requested bases. -/
theorem totient_subset_of_square_classes (L : ℕ) [NeZero L]
    (hlam : 3 ≤ ArithmeticFunction.carmichael L) [NeZero (ArithmeticFunction.carmichael L)]
    (V W P : Finset ℕ) (k : ℕ) (hkL : k.Coprime L) (hprime : ∀ p ∈ P, p.Prime)
    (hcop : ∀ p ∈ P, p.Coprime L) (hform : ∀ p ∈ P, ∃ d, d ∣ L ∧ p = d * k + 1)
    (hmod : ∀ p ∈ P, p % 4 = 3) (hW : ∀ b ∈ W, 0 < b) (havoid : ∀ p ∈ P, ∀ b ∈ W, ¬p ∣ b)
    (hVW : V ⊆ W) (hgen : GeneratesSquareClasses V W) :
    let P' := P.erase (k * L + 1)
    legendreSignatureCount V P' * (totientProductCap L - 1) < P'.card →
      ∃ U V : Finset ℕ,
        U ⊆ V ∧
          V ⊆ P' ∧
          V.card = totientProductCap L ∧
          2 ≤ U.card ∧
          Nat.IsCarmichael (∏ p ∈ U, p) ∧
          ∀ b ∈ W, PrimeTest.StrongMillerRabinPass (∏ p ∈ U, p) (b : ZMod (∏ p ∈ U, p)) := by
  exact
    totient_subset_of_signature_bases L hlam V W P k hkL hprime hcop hform hmod hW havoid hVW
      (fun p hp q hq hpp hqp ↦
        legendre_eq_of_square_classes hpp hqp hVW hgen (havoid p hp) (havoid q hq))

/-- For positive bases, the number of signature classes needed in the
Carmichael construction is at most two to the square-class rank. Choose a
basis subset and apply the realized-signature bound on its coordinates. -/
theorem totient_subset_of_square_rank (L : ℕ) [NeZero L]
    (hlam : 3 ≤ ArithmeticFunction.carmichael L) [NeZero (ArithmeticFunction.carmichael L)]
    (W P : Finset ℕ) (k : ℕ) (hkL : k.Coprime L) (hprime : ∀ p ∈ P, p.Prime)
    (hcop : ∀ p ∈ P, p.Coprime L) (hform : ∀ p ∈ P, ∃ d, d ∣ L ∧ p = d * k + 1)
    (hmod : ∀ p ∈ P, p % 4 = 3) (hW : ∀ b ∈ W, 0 < b) (havoid : ∀ p ∈ P, ∀ b ∈ W, ¬p ∣ b) :
    let P' := P.erase (k * L + 1)
    2 ^ squareClassRank W * (totientProductCap L - 1) < P'.card →
      ∃ U V : Finset ℕ,
        U ⊆ V ∧
          V ⊆ P' ∧
          V.card = totientProductCap L ∧
          2 ≤ U.card ∧
          Nat.IsCarmichael (∏ p ∈ U, p) ∧
          ∀ b ∈ W, PrimeTest.StrongMillerRabinPass (∏ p ∈ U, p) (b : ZMod (∏ p ∈ U, p)) := by
  dsimp only
  intro hlarge
  obtain ⟨V, hVW, hcard, hgen⟩ := exists_square_class_basis W hW
  apply
    totient_subset_of_square_classes L hlam V W P k hkL hprime hcop hform hmod hW havoid hVW hgen
  exact
    (Nat.mul_le_mul_right _
          ((legendreSignatureCount_le V _).trans_eq (congrArg (fun r : ℕ ↦ 2 ^ r) hcard))).trans_lt
      hlarge

/-- Use every requested base as a signature coordinate. -/
theorem totient_subset_of_realized_signatures (L : ℕ) [NeZero L]
    (hlam : 3 ≤ ArithmeticFunction.carmichael L) [NeZero (ArithmeticFunction.carmichael L)]
    (W P : Finset ℕ) (k : ℕ) (hkL : k.Coprime L) (hprime : ∀ p ∈ P, p.Prime)
    (hcop : ∀ p ∈ P, p.Coprime L) (hform : ∀ p ∈ P, ∃ d, d ∣ L ∧ p = d * k + 1)
    (hmod : ∀ p ∈ P, p % 4 = 3) (hW : ∀ b ∈ W, 0 < b) (havoid : ∀ p ∈ P, ∀ b ∈ W, ¬p ∣ b) :
    let P' := P.erase (k * L + 1)
    legendreSignatureCount W P' * (totientProductCap L - 1) < P'.card →
      ∃ U V : Finset ℕ,
        U ⊆ V ∧
          V ⊆ P' ∧
          V.card = totientProductCap L ∧
          2 ≤ U.card ∧
          Nat.IsCarmichael (∏ p ∈ U, p) ∧
          ∀ b ∈ W, PrimeTest.StrongMillerRabinPass (∏ p ∈ U, p) (b : ZMod (∏ p ∈ U, p)) := by
  exact
    totient_subset_of_signature_bases L hlam W W P k hkL hprime hcop hform hmod hW havoid
      (fun _ h => h) (fun _ _ _ _ _ _ h => h)

/-- An odd prime base dividing the common quotient has a fixed Legendre
sign for every candidate prime congruent to three modulo four. -/
theorem legendre_fixed_of_dvd_quotient {p ℓ d k : ℕ} (hp : p.Prime) (hℓ : ℓ.Prime) (hℓ₂ : ℓ ≠ 2)
    (hmod : p % 4 = 3) (hdiv : ℓ ∣ k) (hform : p = d * k + 1) :
    @legendreSym p ⟨hp⟩ (ℓ : ℤ) = (-1 : ℤ) ^ (ℓ / 2) := by
  have hp₂ : p ≠ 2 := by omega
  have hmodℓ : p % ℓ = 1 := by
    have hm : ℓ ∣ d * k := dvd_mul_of_dvd_right hdiv d
    rw [hform, Nat.add_mod, Nat.mod_eq_zero_of_dvd hm, zero_add, Nat.mod_mod,
      Nat.mod_eq_of_lt hℓ.one_lt]
  have hmodInt : (p : ℤ) % (ℓ : ℤ) = 1 := by exact_mod_cast hmodℓ
  have hrec := @legendreSym.quadratic_reciprocity' ℓ p ⟨hℓ⟩ ⟨hp⟩ hℓ₂ hp₂
  have hone : @legendreSym ℓ ⟨hℓ⟩ (p : ℤ) = 1 := by
    rw [legendreSym.mod, hmodInt, legendreSym.at_one]
  rw [hone, mul_one, Nat.mul_comm, pow_mul, ZMod.neg_one_pow_div_two_of_three_mod_four hmod] at hrec
  exact hrec

/-- Keep only the prime-base signature coordinates whose signs are not
forced by divisibility of the common quotient. Base two is always kept. -/
def variablePrimeSignatureBases (B k : ℕ) : Finset ℕ :=
  (Nat.primesLE B).filter (fun ℓ => ¬(ℓ ≠ 2 ∧ ℓ ∣ k))

/-- The number of varying coordinates is `π(B)` minus the number of odd
prime bases that divide the common quotient. -/
theorem variablePrimeSignatureBases_card (B k : ℕ) :
    (variablePrimeSignatureBases B k).card =
      Nat.primeCounting B - ((Nat.primesLE B).filter (fun ℓ => ℓ ≠ 2 ∧ ℓ ∣ k)).card := by
  have h := Finset.card_filter_add_card_filter_not (s := Nat.primesLE B) (fun ℓ => ℓ ≠ 2 ∧ ℓ ∣ k)
  rw [Nat.primesLE_card_eq_primeCounting] at h
  unfold variablePrimeSignatureBases
  omega

/-- On the variable prime coordinates, agreement extends to all initial
bases. Restore the omitted fixed signs by quadratic reciprocity, then
use the multiplicativity of the Legendre symbol. -/
theorem totient_subset_of_variable_bases (L : ℕ) [NeZero L]
    (hlam : 3 ≤ ArithmeticFunction.carmichael L) [NeZero (ArithmeticFunction.carmichael L)] (B : ℕ)
    (P : Finset ℕ) (k : ℕ) (hkL : k.Coprime L) (hprime : ∀ p ∈ P, p.Prime)
    (hcop : ∀ p ∈ P, p.Coprime L) (hform : ∀ p ∈ P, ∃ d, d ∣ L ∧ p = d * k + 1)
    (hmod : ∀ p ∈ P, p % 4 = 3) (havoid : ∀ p ∈ P, ∀ b ∈ Finset.Icc 1 B, ¬p ∣ b)
    (hsize :
      2 ^ (variablePrimeSignatureBases B k).card * (totientProductCap L - 1) <
        (P.erase (k * L + 1)).card) :
    ∃ U V : Finset ℕ,
      U ⊆ V ∧
        V ⊆ P.erase (k * L + 1) ∧
        V.card = totientProductCap L ∧
        2 ≤ U.card ∧
        Nat.IsCarmichael (∏ p ∈ U, p) ∧
        ∀ b ∈ Finset.Icc 1 B,
          PrimeTest.StrongMillerRabinPass (∏ p ∈ U, p) (b : ZMod (∏ p ∈ U, p)) := by
  let S := variablePrimeSignatureBases B k
  have hsub : S ⊆ Finset.Icc 1 B := by
    intro p hp
    have hpB := (Finset.mem_filter.mp hp).1
    exact Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primesLE hpB).pos, Nat.le_of_mem_primesLE hpB⟩
  apply
    totient_subset_of_signature_bases L hlam S (Finset.Icc 1 B) P k hkL hprime hcop hform hmod
      (fun b hb => (Finset.mem_Icc.mp hb).1) havoid hsub
  · intro p hp q hq hpP hqP hsign b hb
    apply legendre_eq_of_prime_bases hpP hqP _ (Finset.mem_Icc.mp hb).1 (Finset.mem_Icc.mp hb).2
    intro ℓ hℓ
    by_cases hf : ℓ ≠ 2 ∧ ℓ ∣ k
    · obtain ⟨d, _, hd⟩ := hform p hp
      obtain ⟨e, _, he⟩ := hform q hq
      have hℓP := Nat.prime_of_mem_primesLE hℓ
      exact
        (legendre_fixed_of_dvd_quotient hpP hℓP hf.1 (hmod p hp) hf.2 hd).trans
          (legendre_fixed_of_dvd_quotient hqP hℓP hf.1 (hmod q hq) hf.2 he).symm
    · exact hsign ℓ (Finset.mem_filter.mpr ⟨hℓ, hf⟩)
  · exact (Nat.mul_le_mul_right _ (legendreSignatureCount_le S _)).trans_lt hsize

end PseudoPrime.PrimeTest.MillerRabin.AGP
