/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.AGP.TupleSieveCoefficients
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! # The smooth sieve profile for primitive affine forms -/

namespace PseudoPrime.AnalyticNumberTheory.AGP

/-- A primitive affine form has at most one root among the residues from
zero through `p - 1`. Cancel the slope in the congruence of two root values. -/
public theorem affine_root_unique {A B p u v : ℕ} (hp : p.Prime) (hAB : A.Coprime B) (hu : u < p)
    (hv : v < p) (hru : p ∣ A * u + B) (hrv : p ∣ A * v + B) : u = v := by
  have h := (Nat.modEq_zero_iff_dvd.mpr hru).trans (Nat.modEq_zero_iff_dvd.mpr hrv).symm
  exact
    (Nat.ModEq.cancel_left_of_coprime (affine_root_coprime_slope hp hAB hru)
          (h.add_right_cancel' B)).eq_of_lt_of_lt
      hu hv

/-- The selector is constant on each residue class for affine forms. Their
root predicates coincide by congruence, so they make the same choice. -/
public theorem affine_sieve_root_index_modEq {ι : Type*} (I : Finset ι) (A B : ι → ℕ) {p u v : ℕ}
    (h : u ≡ v [MOD p]) :
    sieveRootIndex I (fun i t ↦ A i * t + B i) p u =
      sieveRootIndex I (fun i t ↦ A i * t + B i) p v := by
  classical
  have heq : (fun i ↦ i ∈ I ∧ p ∣ A i * u + B i) = (fun i ↦ i ∈ I ∧ p ∣ A i * v + B i) := by
    funext i
    have hi := (h.mul_left (A i)).add_right (B i)
    refine propext (and_congr_right fun _ ↦ ⟨fun hu ↦ ?_, fun hv ↦ ?_⟩)
    · exact Nat.modEq_zero_iff_dvd.mp (hi.symm.trans (Nat.modEq_zero_iff_dvd.mpr hu))
    · exact Nat.modEq_zero_iff_dvd.mp (hi.trans (Nat.modEq_zero_iff_dvd.mpr hv))
  let select (P : ι → Prop) : Option ι := if hp : ∃ i, P i then some hp.choose else none
  have hs (t : ℕ) :
    sieveRootIndex I (fun i t ↦ A i * t + B i) p t =
      select (fun i ↦ i ∈ I ∧ p ∣ A i * t + B i) := by
    unfold sieveRootIndex select
    congr 1
  exact (hs u).trans ((congrArg select heq).trans (hs v).symm)

/-- Count the distinct residue classes modulo `p` on which at least one
affine form indexed by `I` vanishes. This is the local root count in (7.9). -/
@[expose]
public noncomputable def affineSieveRootCount {ι : Type*} (I : Finset ι) (A B : ι → ℕ) (p : ℕ) :
    ℕ := by classical exact ((Finset.range p).filter fun u ↦ ∃ i ∈ I, p ∣ A i * u + B i).card

/-- There are at most as many forbidden residues as primitive affine forms.
Assign each root to its selected index and use the uniqueness of each
form's root to show that the assignment is injective. -/
public theorem affine_sieve_root_count_le {ι : Type*} (I : Finset ι) (A B : ι → ℕ) {p : ℕ}
    (hp : p.Prime) (hAB : ∀ i ∈ I, (A i).Coprime (B i)) :
    affineSieveRootCount I A B p ≤ I.card := by
  classical
  let U := (Finset.range p).filter fun u ↦ ∃ i ∈ I, p ∣ A i * u + B i
  change U.card ≤ I.card
  have chosen (u : ℕ) (hu : u ∈ (↑U : Set ℕ)) := (Finset.mem_filter.mp hu).2
  let f : ℕ → Option ι := sieveRootIndex I (fun i t ↦ A i * t + B i) p
  have hf (u : ℕ) (hu : u ∈ (↑U : Set ℕ)) : ∃ i ∈ I, p ∣ A i * u + B i ∧ f u = some i :=
    sieve_root_index_exists (I := I) (L := fun i t ↦ A i * t + B i) (chosen u hu)
  have hsome : Function.Injective (Option.some : ι → Option ι) := fun _ _ h ↦ Option.some.inj h
  rw [← Finset.card_image_of_injective I hsome]
  refine Finset.card_le_card_of_injOn f (fun u hu ↦ ?_) (fun u hu v hv huv ↦ ?_)
  · obtain ⟨i, hi, _, h⟩ := hf u hu
    exact Finset.mem_image.mpr ⟨i, hi, h.symm⟩
  · obtain ⟨i, hi, hru, hui⟩ := hf u hu
    obtain ⟨j, _, hrv, hvj⟩ := hf v hv
    have hij := hsome (hui.symm.trans (huv.trans hvj))
    exact
      affine_root_unique hp (hAB i hi) (Finset.mem_range.mp (Finset.mem_filter.mp hu).1)
        (Finset.mem_range.mp (Finset.mem_filter.mp hv).1) hru (hij.symm ▸ hrv)

/-- A local restriction checked on the residues of a prime enforces the
existing support condition for all natural parameters. -/
public theorem affine_uses_sieve_roots {ι : Type*} (I : Finset ι) (A B d : ι → ℕ)
    (h :
      ∀ i ∈ I,
        ∀ p : ℕ,
          p.Prime →
            p ∣ d i →
            ∀ u < p, p ∣ A i * u + B i → sieveRootIndex I (fun j t ↦ A j * t + B j) p u = some i) :
    UsesSieveRoots I (fun j t ↦ A j * t + B j) d := by
  intro i hi p hp hpd t ht
  have hmod : t % p ≡ t [MOD p] := Nat.mod_modEq t p
  rw [← affine_sieve_root_index_modEq I A B hmod]
  exact
    h i hi p hp hpd _ (Nat.mod_lt t hp.pos)
      (Nat.modEq_zero_iff_dvd.mp
        (((hmod.mul_left (A i)).add_right (B i)).trans (Nat.modEq_zero_iff_dvd.mpr ht)))

/-- The cutoff in Maynard's profile is one through nine tenths and zero
from one onwards. The smooth transition also makes it nonincreasing. -/
@[expose]
public noncomputable def maynardCutoff (x : ℝ) : ℝ :=
  Real.smoothTransition (10 * (1 - x))

/-- The cutoff takes values in the closed unit interval. -/
public theorem maynard_cutoff_unit (x : ℝ) : maynardCutoff x ∈ Set.Icc 0 1 := by
  exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- The cutoff vanishes at and beyond the boundary of the simplex. -/
public theorem maynard_cutoff_zero {x : ℝ} (h : 1 ≤ x) : maynardCutoff x = 0 := by
  exact
    Real.smoothTransition.zero_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (by norm_num only) (sub_nonpos.mpr h))

/-- On the inner interval the cutoff is exactly one, as required when
lower-bounding the profile integrals. -/
public theorem maynard_cutoff_one {x : ℝ} (h : x ≤ 9 / 10) : maynardCutoff x = 1 := by
  exact Real.smoothTransition.one_of_one_le (by linarith only [h])

/-- The concrete cutoff is smooth, so it can be used in the integral
estimates that require a smooth profile. -/
public theorem maynard_cutoff_smooth : ContDiff ℝ (⊤ : ENat) maynardCutoff := by
  exact Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_const.sub contDiff_id))

/-- The unscaled profile of (7.10). The cardinality `k` supplies the
denominator parameter `k log k`, and the coordinate cutoff acts at
`1 / sqrt k`. The outer factor cuts off the simplex. -/
@[expose]
public noncomputable def maynardProfile {ι : Type*} [Fintype ι] (t : ι → ℝ) : ℝ :=
  let k := (Fintype.card ι : ℝ)
  maynardCutoff (∑ i, t i) * ∏ i, maynardCutoff (t i * Real.sqrt k) / (1 + k * Real.log k * t i)

/-- On the nonnegative orthant the unscaled profile has absolute value at
most one. Each denominator is at least one; the cutoff factors lie in
the unit interval. This bounds the input of the coefficient transform. -/
public theorem maynard_profile_abs_le {ι : Type*} [Fintype ι] {t : ι → ℝ} (ht : ∀ i, 0 ≤ t i) :
    |maynardProfile t| ≤ 1 := by
  have hk : 0 ≤ (Fintype.card ι : ℝ) * Real.log (Fintype.card ι) := by
    rcases Nat.eq_zero_or_pos (Fintype.card ι) with h | h
    · rw [h, Nat.cast_zero, zero_mul]
    · exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (Nat.one_le_cast.mpr h))
  have hd i : (1 : ℝ) ≤ 1 + (Fintype.card ι : ℝ) * Real.log (Fintype.card ι) * t i :=
    le_add_of_nonneg_right (mul_nonneg hk (ht i))
  have hp i := maynard_cutoff_unit (t i * Real.sqrt (Fintype.card ι))
  have H :=
    Finset.prod_nonneg (s := (Finset.univ : Finset ι)) fun i _ ↦
      div_nonneg (hp i).1 (zero_le_one.trans (hd i))
  have H' :
    (∏ i,
        maynardCutoff (t i * Real.sqrt (Fintype.card ι)) /
          (1 + (Fintype.card ι : ℝ) * Real.log (Fintype.card ι) * t i)) ≤
      1 :=
    Finset.prod_le_one₀ (fun i _ ↦ div_nonneg (hp i).1 (zero_le_one.trans (hd i))) fun i _ ↦
      (div_le_one (zero_lt_one.trans_le (hd i))).mpr ((hp i).2.trans (hd i))
  have hcut := maynard_cutoff_unit (∑ i, t i)
  rw [maynardProfile, abs_of_nonneg (mul_nonneg hcut.1 H)]
  exact (mul_le_mul_of_nonneg_right hcut.2 H).trans (by rwa [one_mul])

/-- Product cutoff for the logarithmic sampling of the smooth profile. -/
public theorem maynard_profile_eq_zero_of_prod {ι : Type*} [Fintype ι] {R : ℕ} {r : ι → ℕ}
    (hR : 1 < R) (hr : ∀ i, 0 < r i) (hprod : R ≤ ∏ i, r i) :
    maynardProfile (fun i ↦ Real.log (r i) / Real.log R) = 0 := by
  have hlog : 0 < Real.log (R : ℝ) := Real.log_pos (Nat.one_lt_cast.mpr hR)
  have hsum : 1 ≤ ∑ i, Real.log (r i) / Real.log R := by
    rw [← Finset.sum_div, ← Real.log_prod (fun i _ ↦ (Nat.cast_pos.mpr (hr i) : (0 : ℝ) < r i).ne'),
      ← Nat.cast_prod, le_div_iff₀ hlog, one_mul]
    exact Real.log_le_log (Nat.cast_pos.mpr (zero_lt_one.trans hR)) (Nat.cast_le.mpr hprod)
  rw [maynardProfile, maynard_cutoff_zero hsum, zero_mul]

/-- The affine input consists of positive tuples of product at most `R`.
A prime used in a coordinate is larger than twice the tuple length,
avoids the initial modulus and slope, and selects that coordinate at its root. -/
@[expose]
public noncomputable def maynardAffineInput {ι : Type*} [Fintype ι] (A B : ι → ℕ) (W R : ℕ) :
    Finset (ι → ℕ) := by
  classical
    exact
    (Fintype.piFinset fun _ : ι ↦ Finset.Icc 1 R).filter fun r ↦
      Squarefree (∏ i, r i) ∧
        (∏ i, r i) ≤ R ∧
        (∀ p ∈ (∏ i, r i).primeFactors, 2 * Fintype.card ι < p) ∧
        ∀ i,
          W.Coprime (r i) ∧
            (r i).Coprime (A i) ∧
            ∀ p ∈ (r i).primeFactors,
              ∀ u ∈ Finset.range p,
                p ∣ A i * u + B i →
                  sieveRootIndex Finset.univ (fun j t ↦ A j * t + B j) p u = some i

/-- The input conditions imply the existing support predicate. A prime
divisor of a positive entry belongs to its set of prime factors, and the
finite check transfers from the least residue to every parameter. -/
private theorem maynard_affine_input_roots {ι : Type*} [Fintype ι] {A B r : ι → ℕ} {W R : ℕ}
    (hr : r ∈ maynardAffineInput A B W R) :
    UsesSieveRoots Finset.univ (fun i t ↦ A i * t + B i) r := by
  classical
  obtain ⟨hbox, _, _, _, h⟩ := Finset.mem_filter.mp hr
  refine affine_uses_sieve_roots Finset.univ A B r fun i _ p hp hd u hu ↦ ?_
  have hpos := (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hbox i)).1
  exact
    (h i).2.2 p (Nat.mem_primeFactors.mpr ⟨hp, hd, Nat.ne_of_gt hpos⟩) u (Finset.mem_range.mpr hu)

/-- The concrete coefficients obtained by sampling the smooth profile at the
logarithmic coordinates of the affine input and applying the transform (7.9).
They use the unscaled profile, which fixes an overall scalar for the weight. -/
@[expose]
public noncomputable def maynardAffineCoeff {ι : Type*} [Fintype ι] (A B : ι → ℕ) (W R : ℕ)
    (d : ι → ℕ) : ℝ :=
  maynardTupleCoeff (maynardAffineInput A B W R) (affineSieveRootCount Finset.univ A B)
    (fun r ↦ maynardProfile (fun i ↦ Real.log (r i) / Real.log R)) d

/-- The support for the affine coefficient gives the cutoff and all local
support conditions needed by the existing sieve moments. -/
public theorem maynard_affine_divisor_spec {ι : Type*} [Fintype ι] {A B d : ι → ℕ} {W R : ℕ}
    (hd : d ∈ maynardDivisorTuples (maynardAffineInput A B W R) R) :
    (∏ i, d i) ≤ R ∧
      UsesSieveRoots Finset.univ (fun i t ↦ A i * t + B i) d ∧
      ∀ i, Squarefree (d i) ∧ W.Coprime (d i) ∧ (d i).Coprime (A i) := by
  classical
  refine
    maynard_divisor_tuple_spec (fun r hr ↦ ?_) (fun _ ↦ maynard_affine_input_roots)
      (fun r hr i ↦ ((Finset.mem_filter.mp hr).2.2.2.2 i).1)
      (fun r hr i ↦ ((Finset.mem_filter.mp hr).2.2.2.2 i).2.1) hd
  exact ⟨(Finset.mem_filter.mp hr).2.1, (Finset.mem_filter.mp hr).2.2.1⟩

/-- The coefficient bound for the concrete profile on primitive forms.
The logarithmic scale absorbs the fixed factor `2^(3*k)` from replacing
`1 + log R` by `2 log Y`. The exponent is independent of the forms. -/
public theorem maynard_affine_coeff_le {ι : Type*} [Fintype ι] (A B : ι → ℕ) (W R : ℕ) (d : ι → ℕ)
    (hAB : ∀ i, (A i).Coprime (B i)) {Y : ℝ} (hR : 1 ≤ R) (hRY : (R : ℝ) ≤ Y) (hY : 1 ≤ Real.log Y)
    (hscale : (2 : ℝ) ^ (2 * Fintype.card ι + Fintype.card ι) ≤ Real.log Y) :
    |maynardAffineCoeff A B W R d| ≤ (Real.log Y) ^ (2 * Fintype.card ι + Fintype.card ι + 1) := by
  classical
  refine
    maynard_tuple_coeff_le_log_pow _ _ _ _ hR hRY zero_le_one (fun r hr ↦ ?_) (fun r hr ↦ ?_)
      (fun r hr p hp ↦ ?_) hY
      (by
        rw [one_mul]; exact hscale)
  · refine
      maynard_profile_abs_le fun i ↦
        div_nonneg (Real.log_nonneg ?_) (Real.log_nonneg (Nat.one_le_cast.mpr hR))
    exact
      Nat.one_le_cast.mpr
        (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hr).1 i)).1
  · exact ⟨(Finset.mem_filter.mp hr).2.1, (Finset.mem_filter.mp hr).2.2.1⟩
  · have hcount :=
      affine_sieve_root_count_le Finset.univ A B (Nat.mem_primeFactors.mp hp).1 (fun i _ ↦ hAB i)
    exact ⟨by simpa only [Finset.card_univ] using hcount, (Finset.mem_filter.mp hr).2.2.2.1 p hp⟩

/-- Replacing the coordinates of an affine seed by divisors preserves
its cutoff, squarefreeness and local root choices. In particular the
complementary seed of a coefficient remains in the same input family. -/
public theorem maynard_affine_input_of_dvd {ι : Type*} [Fintype ι] {A B q r : ι → ℕ} {W R : ℕ}
    (hr : r ∈ maynardAffineInput A B W R) (h : ∀ i, q i ∣ r i) :
    q ∈ maynardAffineInput A B W R := by
  classical
  obtain ⟨hbox, hsq, hR, hlarge, hlocal⟩ := Finset.mem_filter.mp hr
  have hpos (i : ι) : 0 < r i := (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hbox i)).1
  have hq (i : ι) : 0 < q i := Nat.pos_of_dvd_of_pos (h i) (hpos i)
  have hprod : (∏ i, q i) ∣ ∏ i, r i := Finset.prod_dvd_prod_of_dvd _ _ fun i _ ↦ h i
  have hmono := Nat.primeFactors_mono hprod hsq.ne_zero
  refine
    Finset.mem_filter.mpr
      ⟨Fintype.mem_piFinset.mpr ?_, hsq.squarefree_of_dvd hprod,
        (Nat.le_of_dvd (Nat.pos_of_ne_zero hsq.ne_zero) hprod).trans hR, ?_, ?_⟩
  · exact fun i ↦
      Finset.mem_Icc.mpr
        ⟨hq i,
          (Nat.le_of_dvd (hpos i) (h i)).trans
            (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hbox i)).2⟩
  · exact fun p hp ↦ hlarge p (hmono hp)
  · intro i
    obtain ⟨hW, hA, hroot⟩ := hlocal i
    exact
      ⟨hW.of_dvd_right (h i), hA.of_dvd_left (h i), fun p hp ↦
        hroot p (Nat.primeFactors_mono (h i) (hpos i).ne' hp)⟩

/-- The concrete affine sieve weight at a rough parameter is controlled
by one reciprocal seed mass, independent of the parameter and divisor.
The prime factor bound on the product of the values controls the
fixed-divisor ratio in each contributing coefficient. -/
public theorem maynard_affine_rough_weight_le {ι : Type*} [Fintype ι] (A B : ι → ℕ) (W R : ℕ)
    (hAB : ∀ i, (A i).Coprime (B i)) {t b c : ℕ} {z : ℝ} (hR : 1 ≤ R) (hz : 1 < z)
    (hL : ∀ i, 0 < A i * t + B i ∧ ((A i * t + B i : ℕ) : ℝ) ≤ z ^ b)
    (hrough : ∀ i, ∀ p ∈ (A i * t + B i).primeFactors, z ≤ (p : ℝ))
    (hc : (∏ i, (A i * t + B i) : ℕ).primeFactors.card ≤ c) :
    let S := maynardAffineInput A B W R
    let H := ∑ r ∈ S, (1 : ℝ) / sieveLocalDenom (affineSieveRootCount Finset.univ A B) (∏ i, r i)
    tupleSieveWeight Finset.univ (maynardDivisorTuples S R) (fun i n ↦ A i * n + B i)
        (maynardAffineCoeff A B W R) t ≤
      ((2 : ℝ) ^ (b * Fintype.card ι) * (2 ^ c * H)) ^ 2 := by
  classical
  intro S H
  let ω := affineSieveRootCount Finset.univ A B
  have hS (r : ι → ℕ) (hr : r ∈ S) := Finset.mem_filter.mp hr
  have hpos (r : ι → ℕ) (hr : r ∈ S) (i : ι) :=
    (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp (hS r hr).1 i)).1
  have hY (r : ι → ℕ) (hr : r ∈ S) : |maynardProfile (fun i ↦ Real.log (r i) / Real.log R)| ≤ 1 :=
    maynard_profile_abs_le fun i ↦
      div_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr (hpos r hr i)))
        (Real.log_nonneg (Nat.one_le_cast.mpr hR))
  have hH : 0 ≤ H := Finset.sum_nonneg fun _ _ ↦ div_nonneg zero_le_one (Nat.cast_nonneg _)
  suffices h :
    ∀ d ∈ maynardDivisorTuples S R,
      (∀ i, d i ∣ A i * t + B i) →
        Squarefree (∏ i, d i) ∧
          (∏ i, d i : ℕ).primeFactors.card ≤ c ∧
          (∀ p ∈ (∏ i, d i : ℕ).primeFactors, 2 * ω p < p) ∧
          (∑ r ∈ S with ∀ i, d i ∣ r i, (1 : ℝ) / sieveLocalDenom ω ((∏ i, r i) / (∏ i, d i))) ≤ H
    by
    have hcoeff :
      maynardAffineCoeff A B W R =
        maynardTupleCoeff S ω (fun r ↦ maynardProfile (fun i ↦ Real.log (r i) / Real.log R)) := by
      funext d
      rw [maynardAffineCoeff]
    rw [hcoeff]
    simpa only [one_mul] using
      maynard_rough_weight_le S (maynardDivisorTuples S R) ω _ (fun i n ↦ A i * n + B i) hz
        zero_le_one hH hY (fun r hr ↦ (hS r hr).2.1) hL hrough h
  intro d hd hdL
  obtain ⟨r, hr, hrd⟩ :=
    (mem_maynard_divisor_tuples (fun r hr ↦ Nat.pos_of_ne_zero (hS r hr).2.1.ne_zero)
          (fun r hr ↦ (hS r hr).2.2.1)).mp
      hd
  have hdS : d ∈ S := maynard_affine_input_of_dvd hr hrd
  refine ⟨(hS d hdS).2.1, ?_, ?_, ?_⟩
  · exact
      (Finset.card_le_card
            (Nat.primeFactors_mono (Finset.prod_dvd_prod_of_dvd _ _ fun i _ ↦ hdL i)
              (Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hL i).1.ne'))).trans
        hc
  · intro p hp
    have hcount :=
      affine_sieve_root_count_le Finset.univ A B (Nat.mem_primeFactors.mp hp).1 (fun i _ ↦ hAB i)
    exact
      (Nat.mul_le_mul_left 2 (hcount.trans_eq Finset.card_univ)).trans_lt ((hS d hdS).2.2.2.1 p hp)
  · exact
      maynard_quotient_mass_le S ω d (hpos d hdS) fun r hr hrd ↦
        maynard_affine_input_of_dvd hr fun i ↦ ⟨d i, (Nat.div_mul_cancel (hrd i)).symm⟩

end PseudoPrime.AnalyticNumberTheory.AGP
