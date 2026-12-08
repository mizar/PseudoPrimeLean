/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.AGP.TupleSieveHitHarmonic
import PseudoPrime.AnalyticNumberTheory.AGP.TupleSieveRemainder
import Mathlib.Analysis.PSeries

/-! # Absolute Euler correction bounds for the Maynard prime-hit integral -/

namespace PseudoPrime.AnalyticNumberTheory.AGP

/-- A finite box over one coordinate sums the same terms as the
underlying scalar exponent range. -/
private theorem hit_unit_sum (f : ℕ → ℝ) :
    (∑ e ∈ Fintype.piFinset (fun _ : Unit ↦ Finset.range 3), f (e ())) =
      ∑ n ∈ Finset.range 3, f n := by
  apply Finset.sum_bij (fun e _ ↦ e ())
  · exact fun e h ↦ Fintype.mem_piFinset.mp h ()
  · intro e _ e' _ h
    funext i
    cases i
    exact h
  · exact fun n hn ↦ ⟨fun _ ↦ n, Fintype.mem_piFinset.mpr (fun _ ↦ hn), rfl⟩
  · exact fun _ _ ↦ rfl

/-- At one prime the absolute mass and exponent moment are obtained
from the three coefficients of the scalar correction polynomial. -/
private theorem hit_local_mass_moment (x a : ℝ) :
    let D := Fintype.piFinset (fun _ : Unit ↦ Finset.range 3)
    let c := squarefreeEulerCorrection x (fun _ : Unit ↦ a)
    (∑ e ∈ D, |c e|) = 1 + |a - x| + |a * x| ∧
      (∑ e ∈ D, |c e| * (e () : ℝ)) = |a - x| + 2 * |a * x| := by
  intro D c
  let C (n : ℕ) := harmonicEulerInv x n + a * harmonicEulerInvShift x n
  have hc (e : Unit → ℕ) : c e = C (e ()) := by
    have he : e default = e () := congrArg e (Subsingleton.elim _ _)
    simp only [c, C, squarefreeEulerCorrection, Fintype.prod_unique, Fintype.sum_unique, ite_true,
      he]
  have h0 : C 0 = 1 := by simp only [C, harmonicEulerInv, harmonicEulerInvShift, mul_zero, add_zero]
  have h1 : C 1 = a - x := by
    simp only [C, harmonicEulerInv, harmonicEulerInvShift, mul_one, sub_eq_add_neg, add_comm]
  have h2 : C 2 = -(a * x) := by
    simp only [C, harmonicEulerInv, harmonicEulerInvShift, zero_add, mul_neg]
  constructor
  · simp only [D, hc]
    rw [hit_unit_sum (fun n ↦ |C n|)]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, h0, h1, h2, abs_one,
      abs_neg, zero_add]
  · simp only [D, hc]
    rw [hit_unit_sum (fun n ↦ |C n| * (n : ℝ))]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, h0, h1, h2,
      Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, mul_zero, mul_one, abs_neg, zero_add]
    exact congrArg (|a - x| + ·) (mul_comm _ _)

/-- For a permitted prime the local absolute-mass excess and exponent
moment have square-reciprocal bounds. At an excluded prime they have
the exact reciprocal bound. -/
private theorem hit_local_correction_bounds {p : ℕ} (hp : p.Prime) (eligible : Prop)
    [Decidable eligible] :
    let x := 1 / (p : ℝ)
    let a := if eligible then 1 / ((p : ℝ) - 1) else 0
    let c := squarefreeEulerCorrection x (fun _ : Unit ↦ a)
    let D := Fintype.piFinset (fun _ : Unit ↦ Finset.range 3)
    (∑ e ∈ D, |c e|) ≤ 1 + (if eligible then 4 / (p : ℝ) ^ 2 else 1 / (p : ℝ)) ∧
      (∑ e ∈ D, |c e| * (e () : ℝ)) ≤ if eligible then 6 / (p : ℝ) ^ 2 else 1 / (p : ℝ) := by
  intro x a c D
  obtain ⟨hm, hk⟩ := hit_local_mass_moment x a
  rw [hm, hk]
  have hp₀ : 0 < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hp₁ : 0 < (p : ℝ) - 1 := sub_pos.mpr (Nat.one_lt_cast.mpr hp.one_lt)
  have hx : 0 ≤ x := div_nonneg zero_le_one hp₀.le
  by_cases h : eligible
  · have ha : a = 1 / ((p : ℝ) - 1) := ite_eq_left h
    have he : a - x = a * x := by
      rw [ha]
      dsimp only [x]
      rw [div_sub_div 1 1 hp₁.ne' hp₀.ne', div_mul_div_comm]
      congr 1
      ring
    have hab : a * x = 1 / (((p : ℝ) - 1) * p) := by
      rw [ha]
      dsimp only [x]
      rw [div_mul_div_comm, mul_one]
    have hmul : 0 ≤ a * x := mul_nonneg (ha.symm ▸ div_nonneg zero_le_one hp₁.le) hx
    have hp₂ : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    have hb : a * x ≤ 2 / (p : ℝ) ^ 2 := by
      rw [hab, div_le_div_iff₀ (mul_pos hp₁ hp₀) (pow_pos hp₀ _)]
      nlinarith only [mul_nonneg hp₀.le (sub_nonneg.mpr hp₂)]
    rw [he, abs_of_nonneg hmul, ite_eq_left h, ite_eq_left h]
    have h4 : (4 : ℝ) / (p : ℝ) ^ 2 = 2 * (2 / (p : ℝ) ^ 2) := by ring
    have h6 : (6 : ℝ) / (p : ℝ) ^ 2 = 3 * (2 / (p : ℝ) ^ 2) := by ring
    rw [h4, h6]
    constructor <;> linarith only [hb]
  · have ha : a = 0 := ite_eq_right h
    simp only [ha, zero_sub, zero_mul, abs_neg, abs_zero, add_zero, mul_zero, abs_of_nonneg hx,
      ite_eq_right h, x, le_rfl, and_self]

/-- At allowed primes use a summable majorant over all integers. The
excluded-prime charge remains a finite sum over those primes alone. -/
private theorem hit_excess_sum_le (P : Finset ℕ) (ok : ℕ → Prop) [DecidablePred ok] (f g : ℕ → ℝ)
    (hf : ∀ p, 0 ≤ f p) (hs : Summable f) :
    (∑ p ∈ P, if ok p then f p else g p) ≤ (∑' p, f p) + ∑ p ∈ P with ¬ok p, g p := by
  rw [Finset.sum_filter]
  calc
    _ ≤ ∑ p ∈ P, (f p + if ¬ok p then g p else 0) := by
      refine Finset.sum_le_sum fun p _ ↦ ?_
      by_cases h : ok p
      · simp only [ite_eq_left h, ite_eq_right (not_not_intro h), add_zero, le_rfl]
      · simp only [ite_eq_right h, ite_eq_left h]
        exact le_add_of_nonneg_left (hf p)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib]
      exact add_le_add (hs.sum_le_tsum _ (fun p _ ↦ hf p)) le_rfl

/-- The absolute mass and first logarithmic moment in the prime-hit
integral error are bounded by universal constants and the reciprocal
and logarithmic reciprocal sums of the excluded primes. -/
public theorem maynard_hit_correction_error_le :
    ∃ C M : ℝ,
      0 ≤ C ∧
        0 ≤ M ∧
          ∀ (P Q : Finset ℕ) (A : ℕ),
            (∀ p ∈ P, p.Prime) →
              ∀ H : ℝ,
                0 ≤ H →
                  let D :=
                    Fintype.piFinset (fun _ : ↥P ↦ Fintype.piFinset (fun _ : Unit ↦ Finset.range 3))
                  let s (e : ↥P → Unit → ℕ) := ∏ p : ↥P, p.val ^ e p ()
                  let w (p : ℕ) : ℝ := if p ∣ A then 0 else 1 / ((p : ℝ) - 1)
                  let c (e : ↥P → Unit → ℕ) :=
                    ∏ p : ↥P,
                      squarefreeEulerCorrection (1 / (p.val : ℝ))
                        (fun _ : Unit ↦ if p.val ∈ Q then w p.val else 0) (e p)
                  let E := P.filter fun p ↦ ¬(p ∈ Q ∧ ¬p ∣ A)
                  (∑ e ∈ D, |c e| * (H + Real.log (s e))) ≤
                    C * Real.exp (∑ p ∈ E, 1 / (p : ℝ)) *
                      (H + M + ∑ p ∈ E, Real.log p / (p : ℝ)) := by
  let f (p : ℕ) := 4 * (1 / (p : ℝ) ^ 2)
  let g (p : ℕ) := 6 * (Real.log p / (p : ℝ) ^ 2)
  have hf (p : ℕ) : 0 ≤ f p := mul_nonneg (by norm_num only) (div_nonneg zero_le_one (sq_nonneg _))
  have hg (p : ℕ) : 0 ≤ g p :=
    mul_nonneg (by norm_num only) (div_nonneg (Real.log_natCast_nonneg _) (sq_nonneg _))
  have hfs : Summable f := (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left _
  have hgs : Summable g := log_div_sq_summable.mul_left _
  refine ⟨Real.exp (∑' p, f p), ∑' p, g p, Real.exp_nonneg _, tsum_nonneg hg, ?_⟩
  intro P Q A hP H hH D s w c E
  let ok (p : ℕ) := p ∈ Q ∧ ¬p ∣ A
  let D₀ := Fintype.piFinset (fun _ : Unit ↦ Finset.range 3)
  let a (p : ↥P) (e : Unit → ℕ) :=
    |squarefreeEulerCorrection (1 / (p.val : ℝ)) (fun _ : Unit ↦ if p.val ∈ Q then w p.val else 0)
        e|
  let b (p : ↥P) (e : Unit → ℕ) := (e () : ℝ) * Real.log p.val
  let δ (p : ℕ) := if ok p then f p else 1 / (p : ℝ)
  let m (p : ℕ) := if ok p then g p else Real.log p / (p : ℝ)
  have hδ (p : ℕ) : 0 ≤ δ p := by
    dsimp only [δ]
    split
    · exact hf p
    · exact div_nonneg zero_le_one (Nat.cast_nonneg _)
  have hb (p : ↥P) (e : Unit → ℕ) : 0 ≤ b p e :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
  have hlocal (p : ↥P) : (∑ e ∈ D₀, a p e) ≤ 1 + δ p.val ∧ (∑ e ∈ D₀, a p e * b p e) ≤ m p.val := by
    have he :
      (if p.val ∈ Q then w p.val else 0) = if ok p.val then 1 / ((p.val : ℝ) - 1) else 0 := by
      by_cases hQ : p.val ∈ Q <;> by_cases hA : p.val ∣ A <;>
        simp only [w, ok, hQ, hA, ite_true, ite_false, true_and, false_and, not_true_eq_false,
          not_false_eq_true]
    obtain ⟨hm, hk⟩ := hit_local_correction_bounds (hP p.val p.property) (ok p.val)
    have hd : (if ok p.val then 4 / (p.val : ℝ) ^ 2 else 1 / (p.val : ℝ)) = δ p.val := by
      dsimp only [δ, f]
      rw [div_eq_mul_one_div (4 : ℝ)]
    have hlog :
      (if ok p.val then 6 / (p.val : ℝ) ^ 2 else 1 / (p.val : ℝ)) * Real.log p.val = m p.val := by
      dsimp only [m, g]
      split
      · ring
      · rw [div_mul_eq_mul_div, one_mul]
    constructor
    · dsimp only [a]
      rw [he, ← hd]
      exact hm
    · dsimp only [a, b]
      rw [he]
      simp only [← mul_assoc, ← Finset.sum_mul]
      rw [← hlog]
      exact mul_le_mul_of_nonneg_right hk (Real.log_natCast_nonneg _)
  have hc (e : ↥P → Unit → ℕ) : |c e| = ∏ p, a p (e p) := Finset.abs_prod _ _
  have hlog (e : ↥P → Unit → ℕ) : Real.log (s e) = ∑ p, b p (e p) := by
    rw [show s e = ∏ p : ↥P, p.val ^ e p () from rfl, Nat.cast_prod,
      Real.log_prod
        (fun p _ ↦ by exact_mod_cast pow_ne_zero (e p ()) (hP p.val p.property).ne_zero)]
    simp only [Nat.cast_pow, Real.log_pow, b]
  let U := Real.exp (∑ p : ↥P, δ p.val)
  have hmass : (∑ e ∈ D, |c e|) ≤ U := by
    simp only [hc, D, U, ← Finset.prod_univ_sum]
    calc
      _ ≤ ∏ p : ↥P, Real.exp (δ p.val) := by
        refine
          Finset.prod_le_prod₀ (fun p _ ↦ Finset.sum_nonneg (fun e _ ↦ abs_nonneg _)) fun p _ ↦
            (hlocal p).1.trans ?_
        rw [add_comm]
        exact Real.add_one_le_exp _
      _ = _ := (Real.exp_sum _ _).symm
  have hmoment : (∑ e ∈ D, |c e| * Real.log (s e)) ≤ U * ∑ p : ↥P, m p.val := by
    simp only [hc, hlog]
    exact
      euler_product_moment_le (fun _ ↦ D₀) a b (fun p ↦ δ p.val) (fun p ↦ m p.val)
        (fun _ _ ↦ abs_nonneg _) hb (fun p ↦ hδ p.val) (fun p ↦ (hlocal p).1) (fun p ↦ (hlocal p).2)
  have hU : U ≤ Real.exp (∑' p, f p) * Real.exp (∑ p ∈ E, 1 / (p : ℝ)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    rw [Finset.sum_coe_sort P δ]
    exact hit_excess_sum_le P ok f (fun p ↦ 1 / (p : ℝ)) hf hfs
  have hM : (∑ p : ↥P, m p.val) ≤ (∑' p, g p) + ∑ p ∈ E, Real.log p / (p : ℝ) := by
    rw [Finset.sum_coe_sort P m]
    exact hit_excess_sum_le P ok g (fun p ↦ Real.log p / (p : ℝ)) hg hgs
  have hm₀ (p : ℕ) : 0 ≤ m p := by
    dsimp only [m]
    split
    · exact hg p
    · exact div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)
  calc
    _ = (∑ e ∈ D, |c e|) * H + ∑ e ∈ D, |c e| * Real.log (s e) := by
      simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul]
    _ ≤ U * (H + ∑ p : ↥P, m p.val) := by
      rw [mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right hmass hH) hmoment
    _ ≤
        (Real.exp (∑' p, f p) * Real.exp (∑ p ∈ E, 1 / (p : ℝ))) *
          (H + ((∑' p, g p) + ∑ p ∈ E, Real.log p / (p : ℝ))) :=
      mul_le_mul hU (add_le_add le_rfl hM) (add_nonneg hH (Finset.sum_nonneg (fun p _ ↦ hm₀ p.val)))
        (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))
    _ = _ := by rw [add_assoc]

/-- Regroup the transformed profile coefficient by the prime sets of
the omitted products. Coverage of the input prime factors ensures that
every tuple occurs in the corresponding fibre of the cutoff sum. -/
public theorem maynard_hit_profile_fibres {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : ι → ℕ)
    (m : ι) {W R : ℕ} {P V : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (hV : V ⊆ P)
    (hcover : ∀ r ∈ maynardAffineInput A B W R, (∏ i, r i).primeFactors ⊆ P) {a : ↥V → Option ι}
    (ha : a ∈ maynardHitAssignments A B m V) :
    let L := R / (∏ p ∈ V, p)
    let U := (P \ V).powerset.filter fun U ↦ (∏ p ∈ U, p) ≤ L
    let n (U : Finset ℕ) := ∏ p ∈ V ∪ U, p
    let S (U : Finset ℕ) :=
      (maynardAffineInput A B W R).filter fun r ↦
        (∏ i, r i) = n U ∧ maynardHitRestriction A B m V r = a
    let ω := affineSieveRootCount Finset.univ A B
    maynardHitProfileCoeff A B W R m P V a =
      ∑ U₀ ∈ U,
        ∑ r ∈ S U₀,
          (maynardHitSeedWeight A B m P V r / (sieveLocalDenom ω (n U₀) : ℝ)) *
            maynardLogSample R r := by
  intro L U n S ω
  let T := (maynardAffineInput A B W R).filter fun r ↦ maynardHitRestriction A B m V r = a
  let u (r : ι → ℕ) := (∏ i, r i).primeFactors \ V
  let f (r : ι → ℕ) :=
    (maynardLogSample R r / (sieveLocalDenom ω (∏ i, r i) : ℝ)) * maynardHitSeedWeight A B m P V r
  have hVS (r : ι → ℕ) (hr : r ∈ T) : V ⊆ (∏ i, r i).primeFactors := by
    obtain ⟨hr, he⟩ := Finset.mem_filter.mp hr
    intro p hp
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Fintype.mem_piFinset.mp ha (⟨p, hp⟩ : ↥V))
    have hd : tuplePrimeCoordinate r p ≠ none := by
      intro hn
      have hf := congrFun he (⟨p, hp⟩ : ↥V)
      change primeHitCoordinate A B m p (tuplePrimeCoordinate r p) = a ⟨p, hp⟩ at hf
      rw [hn, primeHitCoordinate, ← hi] at hf
      exact Option.some_ne_none _ hf.symm
    by_contra hn
    have hnone : ¬∃ j, p ∈ (r j).primeFactors := fun ⟨j, hj⟩ ↦
      hn
        (Nat.primeFactors_mono (Finset.dvd_prod_of_mem r (Finset.mem_univ j))
          (hit_input_support hr).1.ne_zero hj)
    apply hd
    rw [tuplePrimeCoordinate, dite_eq_right hnone]
  have hn (r : ι → ℕ) (hr : r ∈ T) : n (u r) = ∏ i, r i := by
    dsimp only [n, u]
    rw [Finset.union_sdiff_of_subset (hVS r hr),
      Nat.prod_primeFactors_of_squarefree (hit_input_support (Finset.mem_filter.mp hr).1).1]
  have hu (r : ι → ℕ) (hr : r ∈ T) : u r ∈ U := by
    have hr₀ := (Finset.mem_filter.mp hr).1
    have hs : u r ⊆ P \ V := fun p hp ↦
      Finset.mem_sdiff.mpr ⟨hcover r hr₀ (Finset.mem_sdiff.mp hp).1, (Finset.mem_sdiff.mp hp).2⟩
    have hd : Disjoint V (u r) := Finset.disjoint_sdiff
    have hv₀ : 0 < ∏ p ∈ V, p := Finset.prod_pos fun p hp ↦ (hP p (hV hp)).pos
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hs, ?_⟩
    apply (Nat.le_div_iff_mul_le hv₀).mpr
    rw [mul_comm, ← Finset.prod_union hd]
    exact (hn r hr).trans_le (hit_input_support hr₀).2
  change ∑ r ∈ T, f r = _
  calc
    _ = ∑ U₀ ∈ U, ∑ r ∈ T with u r = U₀, f r := by
      rw [Finset.sum_fiberwise_eq_sum_filter]
      exact (Finset.sum_filter_of_ne fun r hr _ ↦ hu r hr).symm
    _ = _ := by
      refine Finset.sum_congr rfl fun U₀ hU ↦ ?_
      have hUs := Finset.mem_powerset.mp (Finset.mem_filter.mp hU).1
      have hd : Disjoint V U₀ := Finset.disjoint_sdiff.mono_right hUs
      have hp : (n U₀).primeFactors = V ∪ U₀ :=
        Nat.primeFactors_prod
          (fun p hp ↦ hP p ((Finset.union_subset hV (hUs.trans Finset.sdiff_subset)) hp))
      have he : T.filter (fun r ↦ u r = U₀) = S U₀ := by
        ext r
        constructor
        · intro hr
          obtain ⟨hr', hu'⟩ := Finset.mem_filter.mp hr
          obtain ⟨hr₀, ha'⟩ := Finset.mem_filter.mp hr'
          exact Finset.mem_filter.mpr ⟨hr₀, (hu' ▸ hn r hr').symm, ha'⟩
        · intro hr
          obtain ⟨hr, hnr, ha'⟩ := Finset.mem_filter.mp hr
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hr, ha'⟩, ?_⟩
          dsimp only [u]
          rw [hnr, hp, Finset.union_sdiff_cancel_left hd]
      rw [he]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      dsimp only [f]
      rw [(Finset.mem_filter.mp hr).2.1, div_mul_eq_mul_div, div_mul_eq_mul_div, mul_comm]

/-- The genuine prime-hit coefficient sum for one retained assignment
has the hit-slice integral as main term, multiplied by its retained
mass and the omitted Euler factor. The error separates profile
movement from harmonic quadrature; the latter is bounded by two
reciprocal sums on excluded primes. -/
public theorem maynard_hit_integral_error_le {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ∃ C K M : ℝ,
      0 ≤ C ∧
        0 ≤ K ∧
          0 ≤ M ∧
            ∀ (A B : ι → ℕ) (m : ι),
              (∀ i, (A i).Coprime (B i)) →
                ∀ {W R : ℕ} {P V T : Finset ℕ},
                  1 < R →
                    (∀ p ∈ P, p.Prime ∧ W.Coprime p ∧ 2 * Fintype.card ι < p) →
                      V ⊆ P →
                        (∏ p ∈ V, p) ≤ R →
                          P ⊆ T →
                            (∀ p ∈ T, p.Prime) →
                              (∀ p, p.Prime → p ≤ R / (∏ q ∈ V, q) → p ∈ T) →
                                (∀ r ∈ maynardAffineInput A B W R, (∏ i, r i).primeFactors ⊆ P) →
                                  ∀ {a : ↥V → Option ι},
                                    a ∈ maynardHitAssignments A B m V →
                                      let Q := P \ V
                                      let ω := affineSieveRootCount Finset.univ A B
                                      let D := affineRootBadProduct Finset.univ A B
                                      let L := R / (∏ p ∈ V, p)
                                      let ρ :=
                                        ∏ p ∈ V,
                                          ((p : ℝ) / affinePrimeFactor (A m) p) / ((p : ℝ) - ω p)
                                      let E := T.filter fun p ↦ ¬(p ∈ Q ∧ ¬p ∣ A m)
                                      let J :=
                                        ∏ p ∈ T,
                                          if p ∈ Q ∧ ¬p ∣ A m then (1 : ℝ) else 1 - 1 / (p : ℝ)
                                      let r₀ := primeAssignmentTuple (fun p : ↥V ↦ (a p).getD m)
                                      |maynardHitProfileCoeff A B W R m P V a -
                                            ρ * J *
                                              ∫ t in 0..Real.log L, maynardHitLogSlice R m r₀ t| ≤
                                        ρ *
                                          (C / Real.log R *
                                              (1 + ∑ p ∈ Q with p ∣ D, Real.log p / (p : ℝ)) *
                                              (1 + Real.log L) +
                                            K * Real.exp (∑ p ∈ E, 1 / (p : ℝ)) *
                                              (M + ∑ p ∈ E, Real.log p / (p : ℝ))) := by
  obtain ⟨C, hC, hmove⟩ := maynard_hit_freeze_sum_le (ι := ι)
  obtain ⟨K₀, hquad⟩ := maynard_hit_frozen_integral (ι := ι)
  obtain ⟨K, M₀, hK, hM₀, hcorr⟩ := maynard_hit_correction_error_le
  let M := 2 + (K₀ : ℝ) * (1 + 1 / Real.log 2) + M₀
  have h2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num only)
  refine
    ⟨C, K, M, hC, hK,
      add_nonneg
        (add_nonneg (by norm_num only)
          (mul_nonneg K₀.coe_nonneg (add_nonneg zero_le_one (div_nonneg zero_le_one h2.le))))
        hM₀,
      ?_⟩
  intro A B m hAB W R P V T hR hP hV hVR hPT hT hcover hinput a ha Q ω D L ρ E J r₀
  let U := Q.powerset.filter fun U ↦ (∏ p ∈ U, p) ≤ L
  let n (U : Finset ℕ) := ∏ p ∈ V ∪ U, p
  let S (U : Finset ℕ) :=
    (maynardAffineInput A B W R).filter fun r ↦
      (∏ i, r i) = n U ∧ maynardHitRestriction A B m V r = a
  let g (U : Finset ℕ) (r : ι → ℕ) :=
    maynardHitSeedWeight A B m P V r / (sieveLocalDenom ω (n U) : ℝ)
  let F (n : ℕ) := maynardLogSample R (fun i ↦ r₀ i * if m = i then n else 1)
  let w (p : ℕ) : ℝ := if p ∣ A m then 0 else 1 / ((p : ℝ) - 1)
  let G := ∑ U₀ ∈ U, (∏ p ∈ U₀, w p) * F (∏ p ∈ U₀, p)
  let I := ∫ t in 0..Real.log L, maynardHitLogSlice R m r₀ t
  let Y := ∑ U₀ ∈ U, ∑ r ∈ S U₀, g U₀ r * maynardLogSample R r
  let H := 2 + (K₀ : ℝ) / Real.log R * (1 + Real.log L)
  have hlog : 0 < Real.log (R : ℝ) := Real.log_pos (Nat.one_lt_cast.mpr hR)
  have hL' : 1 ≤ L :=
    (Nat.le_div_iff_mul_le (Finset.prod_pos (fun p hp ↦ (hP p (hV hp)).1.pos))).mpr
      (by rwa [one_mul])
  have hL : 0 < L := hL'
  have hρ : 0 ≤ ρ := by
    refine Finset.prod_nonneg fun p hp ↦ ?_
    obtain ⟨hp', _, hlarge⟩ := hP p (hV hp)
    have hω := affine_sieve_root_count_le Finset.univ A B hp' (fun i _ ↦ hAB i)
    have hk : Fintype.card ι ≤ 2 * Fintype.card ι := by
      rw [two_mul]; exact Nat.le_add_right _ _
    have hlt : ω p < p := (hω.trans (Finset.card_univ.trans_le hk)).trans_lt hlarge
    exact
      div_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        (sub_nonneg.mpr (Nat.cast_le.mpr hlt.le))
  have hmain :
    |Y - ρ * G| ≤
      C / Real.log R * ρ * (1 + ∑ p ∈ Q with p ∣ D, Real.log p / (p : ℝ)) * (1 + Real.log L) := by
    dsimp only [Y, G]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simp only [← mul_assoc]
    exact hmove A B m hAB hR hP hV hVR ha
  have hH : 0 ≤ H :=
    add_nonneg (by norm_num only)
      (mul_nonneg (div_nonneg K₀.coe_nonneg hlog.le)
        (add_nonneg zero_le_one (Real.log_natCast_nonneg _)))
  have hHM : H + M₀ ≤ M := by
    have h₂R : Real.log (2 : ℝ) ≤ Real.log R :=
      Real.log_le_log (by norm_num only) (Nat.cast_le.mpr (Nat.succ_le_of_lt hR))
    have hLR : Real.log (L : ℝ) ≤ Real.log R :=
      Real.log_le_log (Nat.cast_pos.mpr hL) (Nat.cast_le.mpr (Nat.div_le_self _ _))
    have hdiv : (1 + Real.log L) / Real.log R ≤ 1 + 1 / Real.log 2 := by
      rw [add_div, add_comm 1]
      exact add_le_add (div_le_div_of_nonneg_left zero_le_one h2 h₂R) ((div_le_one hlog).mpr hLR)
    dsimp only [H, M]
    rw [div_mul_eq_mul_div, mul_div_assoc]
    exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hdiv K₀.coe_nonneg)) le_rfl
  have hquadrature :
    |G - J * I| ≤ K * Real.exp (∑ p ∈ E, 1 / (p : ℝ)) * (M + ∑ p ∈ E, Real.log p / (p : ℝ)) := by
    have hQT : Q ⊆ T := Finset.sdiff_subset.trans hPT
    have hq := hquad hQT hT (fun p hp ↦ (hP p (hV hp)).1) hL hcover hR (A m) m a
    refine hq.trans (?_ : _ ≤ _)
    have hcb := hcorr T Q (A m) hT H hH
    refine (le_trans ?_ hcb).trans ?_
    · refine Finset.sum_le_sum fun e _ ↦ ?_
      exact
        le_of_eq
          (congrArg
            (|∏ p : ↥T,
                  squarefreeEulerCorrection (1 / (p.val : ℝ))
                    (fun _ : Unit ↦ if p.val ∈ Q then w p.val else 0) (e p)| *
              ·)
            (by
              dsimp only [H]; ring))
    · exact mul_le_mul_of_nonneg_left (add_le_add hHM le_rfl) (mul_nonneg hK (Real.exp_nonneg _))
  have hY : maynardHitProfileCoeff A B W R m P V a = Y :=
    maynard_hit_profile_fibres A B m (fun p hp ↦ (hP p hp).1) hV hinput ha
  rw [hY]
  change |Y - ρ * J * I| ≤ _
  rw [mul_assoc]
  calc
    _ ≤ |Y - ρ * G| + |ρ * G - ρ * (J * I)| := abs_sub_le _ _ _
    _ ≤
        (C / Real.log R * ρ * (1 + ∑ p ∈ Q with p ∣ D, Real.log p / (p : ℝ)) * (1 + Real.log L)) +
          ρ * (K * Real.exp (∑ p ∈ E, 1 / (p : ℝ)) * (M + ∑ p ∈ E, Real.log p / (p : ℝ))) :=
      by
      rw [← mul_sub, abs_mul, abs_of_nonneg hρ]
      exact add_le_add hmain (mul_le_mul_of_nonneg_left hquadrature hρ)
    _ = _ := by ring

end PseudoPrime.AnalyticNumberTheory.AGP
