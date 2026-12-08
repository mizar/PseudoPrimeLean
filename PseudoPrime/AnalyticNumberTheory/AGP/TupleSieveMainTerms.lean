/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.AGP.TupleSieveProfile
public import PseudoPrime.AnalyticNumberTheory.AGP.TupleSieveSmallFactors
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.ZMod.Basic

/-! # Arithmetic main terms for the multidimensional Selberg sieve -/

namespace PseudoPrime.AnalyticNumberTheory.AGP

/-- An affine congruence has a natural root when its slope is coprime to
the positive modulus. Use the inverse in the residue ring. -/
public theorem affine_root_exists {A B q : ℕ} (hq : q ≠ 0) (hA : A.Coprime q) :
    ∃ t : ℕ, q ∣ A * t + B := by
  let _ : NeZero q := ⟨hq⟩
  let x : ZMod q := (A : ZMod q)⁻¹ * -(B : ZMod q)
  refine ⟨x.val, (ZMod.natCast_eq_zero_iff _ _).mp ?_⟩
  rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val]
  change (A : ZMod q) * ((A : ZMod q)⁻¹ * -(B : ZMod q)) + B = 0
  rw [← mul_assoc, ZMod.coe_mul_inv_eq_one _ hA, one_mul, neg_add_cancel]

/-- Form a common root from pairwise coprime coordinate moduli and a
coprime initial modulus. The finite CRT first combines the affine
conditions, then the two-modulus CRT attaches the prescribed residue. -/
public theorem affine_tuple_crt {ι : Type*} (I : Finset ι) (A B q : ι → ℕ) {W v : ℕ}
    (hq : ∀ i ∈ I, q i ≠ 0) (hA : ∀ i ∈ I, (A i).Coprime (q i)) (hW : ∀ i ∈ I, W.Coprime (q i))
    (hp : Set.Pairwise (↑I : Set ι) (Nat.Coprime.onFun q)) :
    ∃ t : ℕ, t ≡ v [MOD W] ∧ ∀ i ∈ I, q i ∣ A i * t + B i := by
  classical
  have roots (i : ι) (hi : i ∈ I) := affine_root_exists (B := B i) (hq i hi) (hA i hi)
  let a (i : ι) : ℕ := if h : i ∈ I then (roots i h).choose else 0
  let z := Nat.chineseRemainderOfFinset a q I hq hp
  let t := Nat.chineseRemainder (Nat.coprime_prod_right_iff.mpr hW) v z.val
  refine ⟨t.val, t.prop.1, fun i hi ↦ ?_⟩
  have ht := (t.prop.2.of_dvd (Finset.dvd_prod_of_mem q hi)).trans (z.prop i hi)
  have ha : q i ∣ A i * a i + B i := by
    change q i ∣ A i * (if h : i ∈ I then (roots i h).choose else 0) + B i
    rw [dite_eq_left hi]
    exact (roots i hi).choose_spec
  exact
    Nat.modEq_zero_iff_dvd.mp
      (((ht.mul_left (A i)).add_right (B i)).trans (Nat.modEq_zero_iff_dvd.mpr ha))

/-- Pairwise coprimality of the component moduli is sufficient to realize
a pair of supported tuples in the initial residue class. -/
public theorem tuple_pair_root_exists {ι : Type*} (I : Finset ι) (A B d e : ι → ℕ) {W v : ℕ}
    (hd : ∀ i ∈ I, 0 < d i) (he : ∀ i ∈ I, 0 < e i)
    (hA : ∀ i ∈ I, (A i).Coprime (d i) ∧ (A i).Coprime (e i))
    (hW : ∀ i ∈ I, W.Coprime (d i) ∧ W.Coprime (e i))
    (hp : Set.Pairwise (↑I : Set ι) (Nat.Coprime.onFun fun i ↦ Nat.lcm (d i) (e i))) :
    ∃ t : ℕ, t ≡ v [MOD W] ∧ (∀ i ∈ I, d i ∣ A i * t + B i) ∧ (∀ i ∈ I, e i ∣ A i * t + B i) := by
  have cop {a b c : ℕ} (hab : a.Coprime b) (hac : a.Coprime c) : a.Coprime (Nat.lcm b c) :=
    (hab.mul_right hac).of_dvd_right (Nat.lcm_dvd (dvd_mul_right b c) (dvd_mul_left c b))
  obtain ⟨t, ht, h⟩ :=
    affine_tuple_crt I A B (fun i ↦ Nat.lcm (d i) (e i))
      (fun i hi ↦ Nat.lcm_ne_zero (hd i hi).ne' (he i hi).ne')
      (fun i hi ↦ cop (hA i hi).1 (hA i hi).2) (fun i hi ↦ cop (hW i hi).1 (hW i hi).2) hp
  exact
    ⟨t, ht, fun i hi ↦ (Nat.dvd_lcm_left _ _).trans (h i hi), fun i hi ↦
      (Nat.dvd_lcm_right _ _).trans (h i hi)⟩

/-- The parameter main term on a residue class with initial modulus `W`.
It depends on the pair of divisor tuples through pairwise coprimality and
the product of their componentwise least common multiples. -/
@[expose]
public noncomputable def tuplePairCountMain {ι : Type*} (I : Finset ι) (W Y : ℕ) (d e : ι → ℕ) :
    ℝ := by
  classical
    exact
    if Set.Pairwise (↑I : Set ι) (Nat.Coprime.onFun fun i ↦ Nat.lcm (d i) (e i)) then
      (Y : ℝ) / (W * ∏ i ∈ I, Nat.lcm (d i) (e i) : ℕ)
    else 0

/-- On the supported pairs the CRT makes the option-valued class main term
equal to the arithmetic kernel. The initial residue representative and the
actual roots disappear from the expression. -/
public theorem tuple_pair_count_main_eq {ι : Type*} (I : Finset ι) (A B d e : ι → ℕ) (W v Y : ℕ)
    (hd : UsesSieveRoots I (fun i t ↦ A i * t + B i) d)
    (he : UsesSieveRoots I (fun i t ↦ A i * t + B i) e) (hpos : ∀ i ∈ I, 0 < d i ∧ 0 < e i)
    (hA : ∀ i ∈ I, (A i).Coprime (d i) ∧ (A i).Coprime (e i))
    (hW : ∀ i ∈ I, W.Coprime (d i) ∧ W.Coprime (e i)) :
    (tuplePairRoot I A B d e W v).elim 0 (fun _ ↦ (Y : ℝ) / tuplePairModulus I W d e) =
      tuplePairCountMain I W Y d e := by
  classical
  by_cases hp : Set.Pairwise (↑I : Set ι) (Nat.Coprime.onFun fun i ↦ Nat.lcm (d i) (e i))
  · have h :=
      tuple_pair_root_exists I A B d e (v := v) (W := W) (fun i hi ↦ (hpos i hi).1)
        (fun i hi ↦ (hpos i hi).2) hA hW hp
    have cop (i : ι) (hi : i ∈ I) : W.Coprime (Nat.lcm (d i) (e i)) :=
      ((hW i hi).1.mul_right (hW i hi).2).of_dvd_right
        (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))
    rw [tuplePairRoot, dite_eq_left h, Option.elim_some, tuplePairCountMain, ite_eq_left hp]
    exact
      congrArg (fun m : ℕ ↦ (Y : ℝ) / m)
        (tuple_pair_modulus_of_roots hd he h.choose_spec.2.1 h.choose_spec.2.2 cop)
  · have h :
      ¬∃ t : ℕ, t ≡ v [MOD W] ∧ (∀ i ∈ I, d i ∣ A i * t + B i) ∧ (∀ i ∈ I, e i ∣ A i * t + B i) :=
      fun ⟨_, _, hdr, her⟩ ↦ hp (tuple_lcms_pairwise hd he hdr her)
    rw [tuplePairRoot, dite_eq_right h, Option.elim_none, tuplePairCountMain, ite_eq_right hp]

/-- Substitute the coefficient transform into both sides of a quadratic
moment. Each pair of input tuples now multiplies a kernel summed over
their componentwise divisors. This identity applies to all three moments. -/
public theorem sum_maynard_coeff_pair {ι : Type*} [Fintype ι] (D S : Finset (ι → ℕ)) (ω : ℕ → ℕ)
    (y : (ι → ℕ) → ℝ) (K : (ι → ℕ) → (ι → ℕ) → ℝ) :
    (∑ d ∈ D, ∑ e ∈ D, maynardTupleCoeff S ω y d * maynardTupleCoeff S ω y e * K d e) =
      ∑ r ∈ S,
        (y r / sieveLocalDenom ω (∏ i, r i)) *
          ∑ s ∈ S,
            (y s / sieveLocalDenom ω (∏ i, s i)) *
              ∑ d ∈ D with ∀ i, d i ∣ r i,
                ∑ e ∈ D with ∀ i, e i ∣ s i,
                  (((ArithmeticFunction.moebius (∏ i, d i) : ℤ) : ℝ) * (∏ i, d i : ℕ)) *
                    (((ArithmeticFunction.moebius (∏ i, e i) : ℤ) : ℝ) * (∏ i, e i : ℕ)) *
                    K d e := by
  classical
  let m (d : ι → ℕ) := ((ArithmeticFunction.moebius (∏ i, d i) : ℤ) : ℝ) * (∏ i, d i : ℕ)
  let b (r : ι → ℕ) := y r / sieveLocalDenom ω (∏ i, r i)
  let l (d : ι → ℕ) := maynardTupleCoeff S ω y d
  change
    (∑ d ∈ D, ∑ e ∈ D, l d * l e * K d e) =
      ∑ r ∈ S,
        b r *
          ∑ s ∈ S, b s * ∑ d ∈ D with ∀ i, d i ∣ r i, ∑ e ∈ D with ∀ i, e i ∣ s i, m d * m e * K d e
  calc
    _ = ∑ d ∈ D, l d * ∑ e ∈ D, l e * K d e := by simp only [Finset.mul_sum, mul_assoc]
    _ = ∑ r ∈ S, b r * ∑ d ∈ D with ∀ i, d i ∣ r i, m d * ∑ e ∈ D, l e * K d e :=
      sum_maynard_tuple_coeff D S ω y (fun d ↦ ∑ e ∈ D, l e * K d e)
    _ = _ := by
      refine Finset.sum_congr rfl fun r _ ↦ congrArg (b r * ·) ?_
      have ht (d : ι → ℕ) :
        (∑ e ∈ D, l e * K d e) = ∑ s ∈ S, b s * ∑ e ∈ D with ∀ i, e i ∣ s i, m e * K d e :=
        sum_maynard_tuple_coeff D S ω y (K d)
      simp only [ht, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine
        Finset.sum_congr rfl fun s _ ↦
          Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun e _ ↦ ?_
      ac_rfl

/-- The factor for one prime in the divisor-pair expansion. An included
prime has Möbius sign minus and contributes its modulus to the density.
When both sides include the prime, only an equal coordinate is compatible. -/
@[expose]
public noncomputable def maynardLocalPair {ι : Type*} (p : ℕ) (d e : Option ι) : ℝ := by
  classical
    exact
    match d, e with
    | none, none => 1
    | none, some _ | some _, none => -1
    | some i, some j => if i = j then p else 0

/-- Maynard's local sum (9.5). The options record the coordinates in which
the prime occurs in the two input tuples. Summing over the two choices of
keeping a prime or removing it cancels when it occurs in exactly one input. -/
public theorem maynard_local_pair_sum {ι : Type*} [DecidableEq ι] (p : ℕ) (r s : Option ι) :
    (∑ d ∈ ({none, r} : Finset (Option ι)),
        ∑ e ∈ ({none, s} : Finset (Option ι)), maynardLocalPair p d e) =
      match r, s with
      | none, none => 1
      | none, some _ | some _, none => 0
      | some i, some j => if i = j then (p : ℝ) - 1 else -1 := by
  have hnone (i : ι) : (none : Option ι) ≠ some i := (Option.some_ne_none i).symm
  cases r <;> cases s
  all_goals
    simp only [Finset.pair_eq_singleton, Finset.sum_singleton, Finset.sum_insert,
      Finset.mem_singleton, hnone, not_false_eq_true, maynardLocalPair, add_neg_cancel]
  split
  · rw [zero_add, sub_eq_add_neg]
    exact add_comm _ _
  · simp only [zero_add, add_zero]

/-- Independent prime-by-prime choices factor the finite sum of a product.
After this exchange the single-prime factors can be simplified by
`maynard_local_pair_sum`. -/
public theorem sum_maynard_local_pairs {ι κ : Type*} [Fintype κ] [DecidableEq κ] [DecidableEq ι]
    (p : κ → ℕ) (r s : κ → Option ι) :
    (∑ d ∈ Fintype.piFinset (fun k ↦ ({none, r k} : Finset (Option ι))),
        ∑ e ∈ Fintype.piFinset (fun k ↦ ({none, s k} : Finset (Option ι))),
          ∏ k, maynardLocalPair (p k) (d k) (e k)) =
      ∏ k,
        ∑ d ∈ ({none, r k} : Finset (Option ι)),
          ∑ e ∈ ({none, s k} : Finset (Option ι)), maynardLocalPair (p k) d e := by
  calc
    _ =
        ∑ d ∈ Fintype.piFinset (fun k ↦ ({none, r k} : Finset (Option ι))),
          ∏ k, ∑ e ∈ ({none, s k} : Finset (Option ι)), maynardLocalPair (p k) (d k) e :=
      by
      exact
        Finset.sum_congr rfl fun d _ ↦
          (Finset.prod_univ_sum (fun k ↦ ({none, s k} : Finset (Option ι)))
              (fun k e ↦ maynardLocalPair (p k) (d k) e)).symm
    _ = _ :=
      (Finset.prod_univ_sum (fun k ↦ ({none, r k} : Finset (Option ι)))
          (fun k d ↦ ∑ e ∈ ({none, s k} : Finset (Option ι)), maynardLocalPair (p k) d e)).symm

/-- The full local product vanishes when one input has a prime which the
other input lacks. Thus equal total prime support is required for a nonzero
divisor-pair sum, even when the prime is assigned to different coordinates. -/
public theorem maynard_local_pairs_zero {ι κ : Type*} [Fintype κ] [DecidableEq κ] [DecidableEq ι]
    (p : κ → ℕ) (r s : κ → Option ι) {j : κ} (h : (r j).isSome ≠ (s j).isSome) :
    (∑ d ∈ Fintype.piFinset (fun k ↦ ({none, r k} : Finset (Option ι))),
        ∑ e ∈ Fintype.piFinset (fun k ↦ ({none, s k} : Finset (Option ι))),
          ∏ k, maynardLocalPair (p k) (d k) (e k)) =
      0 := by
  rw [sum_maynard_local_pairs]
  refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
  rw [maynard_local_pair_sum]
  cases hr : r j <;> cases hs : s j
  · exact (h (hr ▸ hs ▸ rfl)).elim
  · rfl
  · rfl
  · exact (h (hr ▸ hs ▸ rfl)).elim

/-- Reduce the progression main term to the arithmetic kernel for any affine
seed profile. Admissibility of the divisor support supplies the CRT. -/
public theorem maynard_param_main_eq_of_profile {ι : Type*} [Fintype ι] (A B : ι → ℕ) (W v R Y : ℕ)
    (y : (ι → ℕ) → ℝ) :
    let D := maynardDivisorTuples (maynardAffineInput A B W R) R
    let coeff :=
      maynardTupleCoeff (maynardAffineInput A B W R) (affineSieveRootCount Finset.univ A B) y
    (∑ d ∈ D,
        ∑ e ∈ D,
          coeff d * coeff e *
            ((tuplePairRoot Finset.univ A B d e W v).elim 0
              (fun _ ↦ (Y : ℝ) / tuplePairModulus Finset.univ W d e))) =
      ∑ d ∈ D, ∑ e ∈ D, coeff d * coeff e * tuplePairCountMain Finset.univ W Y d e := by
  intro D coeff
  refine Finset.sum_congr rfl fun d hd ↦ Finset.sum_congr rfl fun e he ↦ ?_
  obtain ⟨_, hdr, hds⟩ := maynard_affine_divisor_spec (d := d) hd
  obtain ⟨_, her, hes⟩ := maynard_affine_divisor_spec (d := e) he
  rw [tuple_pair_count_main_eq _ A B d e W v Y hdr her
      (fun i _ ↦ ⟨Nat.pos_of_ne_zero (hds i).1.ne_zero, Nat.pos_of_ne_zero (hes i).1.ne_zero⟩)
      (fun i _ ↦ ⟨(hds i).2.2.symm, (hes i).2.2.symm⟩) (fun i _ ↦ ⟨(hds i).2.1, (hes i).2.1⟩)]

/-- Apply the arithmetic kernel identity to the concrete Maynard profile. -/
public theorem maynard_param_main_eq {ι : Type*} [Fintype ι] (A B : ι → ℕ) (W v R Y : ℕ) :
    let D := maynardDivisorTuples (maynardAffineInput A B W R) R
    let coeff := maynardAffineCoeff A B W R
    (∑ d ∈ D,
        ∑ e ∈ D,
          coeff d * coeff e *
            ((tuplePairRoot Finset.univ A B d e W v).elim 0
              (fun _ ↦ (Y : ℝ) / tuplePairModulus Finset.univ W d e))) =
      ∑ d ∈ D, ∑ e ∈ D, coeff d * coeff e * tuplePairCountMain Finset.univ W Y d e := by
  simpa only [maynardAffineCoeff] using
    maynard_param_main_eq_of_profile A B W v R Y
      (fun r ↦ maynardProfile (fun i ↦ Real.log (r i) / Real.log R))

/-- The dyadic parameter moment of the concrete weights with its arithmetic
main term. A cutoff `W R² ≤ N` puts every combined modulus in the integer
counting range; the coefficient bound then controls the total error. -/
public theorem maynard_param_moment_error {ι : Type*} [Fintype ι] (A B : ι → ℕ) (W v R Y : ℕ)
    {N : ℕ} {C : ℝ} (hW : 0 < W) (hR : 0 < R) (hN : W * R ^ 2 ≤ N) (hC : 0 ≤ C)
    (hc : ∀ d, |maynardAffineCoeff A B W R d| ≤ C) :
    let D := maynardDivisorTuples (maynardAffineInput A B W R) R
    let coeff := maynardAffineCoeff A B W R
    |(∑ t ∈ Finset.Ico Y (2 * Y) with t ≡ v [MOD W],
            tupleSieveWeight Finset.univ D (fun i n ↦ A i * n + B i) coeff t) -
          ∑ d ∈ D, ∑ e ∈ D, coeff d * coeff e * tuplePairCountMain Finset.univ W Y d e| ≤
      C ^ 2 * ((N : ℝ) * (1 + Real.log N) ^ (2 ^ (2 * Fintype.card ι) : ℕ)) := by
  intro D coeff
  rw [← maynard_param_main_eq A B W v R Y]
  have hpos : 1 ≤ N := (Nat.mul_pos hW (pow_pos hR _)).trans_le hN
  apply
    dyadic_tuple_count_error D A B coeff W v Y (Finset.Icc 1 N) hpos (fun _ h ↦ h) hC
      (fun d _ ↦ hc d)
  · exact fun d hd i ↦ ((maynard_affine_divisor_spec hd).2.2 i).1
  · exact fun d hd i ↦ ((maynard_affine_divisor_spec hd).2.2 i).2.2
  · intro d hd e he
    obtain ⟨hdR, _, hds⟩ := maynard_affine_divisor_spec (d := d) hd
    obtain ⟨heR, _, hes⟩ := maynard_affine_divisor_spec (d := e) he
    obtain ⟨hpos', hcut⟩ :=
      tuple_pair_modulus_bounds Finset.univ W d e hW
        (fun i _ ↦ Nat.pos_of_ne_zero (hds i).1.ne_zero)
        (fun i _ ↦ Nat.pos_of_ne_zero (hes i).1.ne_zero)
    exact
      Finset.mem_Icc.mpr
        ⟨hpos',
          hcut.trans
            ((Nat.mul_le_mul (Nat.mul_le_mul_left W hdR) heR).trans
              (by simpa only [pow_two, mul_assoc] using hN))⟩

end PseudoPrime.AnalyticNumberTheory.AGP
