/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module
public import PseudoPrime.AnalyticNumberTheory.JointChebyshev.SieveBounds
import Mathlib.Algebra.Ring.Divisibility.Basic
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.Zify
import Mathlib.Tactic.Linarith
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Ring

/-! # Exact packed composite mask for Joint -/

namespace PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal

/-- Set bits at successive multiples of p by doubling the length of a progression. -/
private def positions (p n : ℕ) : ℕ :=
  Nat.rec 1 (fun i v => v.lor (v.shiftLeft (p.shiftLeft i))) n

private theorem positions_bit (p n k : ℕ) (hk : k < 2 ^ n) :
    (positions p n).testBit (p * k) = true := by
  induction n generalizing k with
  | zero =>
    have h : k = 0 := Nat.le_zero.mp (Nat.lt_succ_iff.mp hk)
    subst k
    simp only [Nat.mul_zero, positions]
    change (1 : ℕ).testBit 0 = true
    decide +kernel
  | succ n
    ih =>
    change ((positions p n) ||| ((positions p n) <<< (p <<< n))).testBit (p * k) = true
    rw [Nat.testBit_or, Bool.or_eq_true]
    by_cases h : k < 2 ^ n
    · exact Or.inl (ih k h)
    · right
      have hle := Nat.le_of_not_lt h
      have hsmall : k - 2 ^ n < 2 ^ n := by
        rw [pow_succ, Nat.mul_two] at hk
        exact (Nat.sub_lt_iff_lt_add hle).2 hk
      have hpos := Nat.mul_le_mul_left p hle
      rw [Nat.testBit_shiftLeft, Nat.shiftLeft_eq]
      simpa only [decide_eq_true hpos, Bool.true_and, ← Nat.mul_sub] using ih (k - 2 ^ n) hsmall

/-- Mark the positions i for which v + i is a multiple of p, starting at its first residue. -/
private def residueMask (width p v : ℕ) : ℕ :=
  let j := (p.sub v).mod p
  (Nat.ble j (width.sub 1)).rec 0
    ((positions p (((width.sub 1).sub j).div p).log2.succ).shiftLeft j)

/-- The first marked index is congruent to every index divisible after translation by v. -/
private theorem first_congr {p v i : ℕ} (hv : v < p) (hz : p ∣ v + i) :
    Nat.ModEq p ((p - v) % p) i := by
  let j := (p - v) % p
  have hj : p ∣ v + j := by
    apply Nat.dvd_of_mod_eq_zero
    change (v + ((p - v) % p)) % p = 0
    rw [Nat.add_mod_mod, Nat.add_sub_of_le hv.le, Nat.mod_self]
  exact
    Nat.ModEq.add_left_cancel' v
      ((Nat.modEq_zero_iff_dvd.mpr hj).trans (Nat.modEq_zero_iff_dvd.mpr hz).symm)

private theorem marked_residue {width p i v : ℕ} (hp : 0 < p) (hv : v < p) (hi : i < width)
    (hz : p ∣ v + i) : (residueMask width p v).testBit i = true := by
  let j := (p - v) % p
  have eqv := first_congr hv hz
  have hij : j ≤ i :=
    ((Nat.mod_eq_of_lt (Nat.mod_lt (p - v) hp)).symm.trans eqv).le.trans (Nat.mod_le i p)
  obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' hij).mp eqv
  have hi' : i ≤ width - 1 := Nat.le_pred_of_lt hi
  have hle : k ≤ (width - 1 - j) / p := by
    apply (Nat.le_div_iff_mul_le hp).2
    rw [Nat.mul_comm, ← hk]
    exact Nat.sub_le_sub_right hi' j
  have hjw := Nat.ble_eq_true_of_le (hij.trans hi')
  change
    (Bool.rec (motive := fun _ => ℕ) 0 ((positions p (((width - 1 - j) / p).log2 + 1)).shiftLeft j)
            (Nat.ble j (width - 1))).testBit
        i =
      true
  rw [hjw]
  change ((positions p _) <<< j).testBit i = true
  rw [Nat.testBit_shiftLeft]
  simp only [decide_eq_true hij, Bool.true_and, hk]
  exact positions_bit p _ k (hle.trans_lt Nat.lt_log2_self)

/-- Mark multiples of p among the entries a + 1 + 2i of the sampled interval. -/
private def multipleMask (a width p : ℕ) : ℕ :=
  (Nat.beq p 2).rec (residueMask width p ((a.succ.mul (p.succ.div 2)).mod p))
    ((Nat.beq (a % 2) 0).rec (positions 1 (width.log2 + 1)) 0)

private theorem marks_divisor {a width p i : ℕ} (hp : p.Prime) (hi : i < width)
    (hd : p ∣ a + 1 + 2 * i) : (multipleMask a width p).testBit i = true := by
  rcases hp.eq_two_or_odd with htwo | hodd
  · subst p
    by_cases ha : a % 2 = 0
    · have hz := Nat.mod_eq_zero_of_dvd hd
      rw [Nat.add_mul_mod_self_left, Nat.add_mod, ha] at hz
      exact False.elim (Nat.one_ne_zero hz)
    · have he := Bool.eq_false_iff.mpr (ha ∘ Nat.eq_of_beq_eq_true)
      rw [multipleMask, Nat.beq_refl, he]
      simpa only [one_mul] using positions_bit 1 _ i (hi.trans (Nat.lt_log2_self))
  have hne : p ≠ 2 := by
    intro he
    subst p
    exact Nat.zero_ne_one hodd
  let k := (p + 1) / 2
  have hk : k * 2 = p + 1 := by
    apply Nat.div_mul_cancel
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod, hodd]
  have hb := dvd_mul_of_dvd_left hd k
  have he : (a + 1 + 2 * i) * k = (a + 1) * k + i + p * i := by
    calc
      _ = (a + 1) * k + (k * 2) * i := by ring
      _ = _ := by
        rw [hk]; ring
  rw [he] at hb
  have hr := (Nat.dvd_add_iff_left (Nat.dvd_mul_right p i)).2 hb
  rw [multipleMask, Bool.eq_false_iff.mpr (hne ∘ Nat.eq_of_beq_eq_true)]
  apply marked_residue hp.pos (Nat.mod_lt _ hp.pos) hi
  exact
    Nat.dvd_of_mod_eq_zero
      (by
        rw [Nat.mod_add_mod]
        exact Nat.mod_eq_zero_of_dvd hr)

/-- Sieve only by trial divisors whose square does not exceed the right endpoint. -/
private def boundMask (a w p : ℕ) : ℕ :=
  (Nat.ble (p * p) (a + 2 * w)).rec 0 (multipleMask a w p)

private def unionMarks (a w : ℕ) : List ℕ → ℕ
  | [] => 0
  | p :: ps => boundMask a w p ||| unionMarks a w ps

private theorem marked_in_list {a w i p : ℕ} (hsq : p * p ≤ a + 2 * w) (hi : i < w) (hp : p.Prime)
    (hd : p ∣ a + 1 + 2 * i) (ps : List ℕ) (hm : p ∈ ps) :
    (unionMarks a w ps).testBit i = true := by
  induction ps with
  | nil => exact False.elim (List.not_mem_nil hm)
  | cons q qs ih =>
    rw [unionMarks, Nat.testBit_lor, Bool.or_eq_true]
    rcases List.mem_cons.mp hm with h | h
    · subst q
      exact
        Or.inl (by simpa only [boundMask, Nat.ble_eq_true_of_le hsq] using marks_divisor hp hi hd)
    · exact Or.inr (ih h)

/-- Every bit set by the doubling construction is at a multiple of the stride. -/
private theorem positions_dvd (p n i : ℕ) (h : (positions p n).testBit i = true) : p ∣ i := by
  induction n generalizing i with
  | zero =>
    change (1 : ℕ).testBit i = true at h
    cases i with
    | zero => exact dvd_zero p
    | succ i =>
      simp only [Nat.testBit_succ, Nat.div_eq_of_lt (by decide : 1 < 2), Nat.zero_testBit,
        Bool.false_eq_true] at h
  | succ n
    ih =>
    change ((positions p n) ||| ((positions p n) <<< (p <<< n))).testBit i = true at h
    rw [Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ih _ h
    · rw [Nat.testBit_shiftLeft, Nat.shiftLeft_eq, Bool.and_eq_true] at h
      have hle : p * 2 ^ n ≤ i := of_decide_eq_true h.1
      have hd := ih _ h.2
      rw [← Nat.sub_add_cancel hle]
      exact dvd_add hd (dvd_mul_right _ _)

/-- A bit set in a residue mask certifies the corresponding divisibility. -/
private theorem residue_bit_dvd {width p v i : ℕ} (hv : v < p)
    (h : (residueMask width p v).testBit i = true) : p ∣ v + i := by
  let j := (p - v) % p
  change
    (Bool.rec (motive := fun _ ↦ ℕ) 0 ((positions p (((width - 1 - j) / p).log2 + 1)).shiftLeft j)
            (Nat.ble j (width - 1))).testBit
        i =
      true at h
  cases hj : Nat.ble j (width - 1) with
  | false =>
    rw [hj] at h
    change (0 : ℕ).testBit i = true at h
    simp only [Nat.zero_testBit, Bool.false_eq_true] at h
  | true =>
    rw [hj] at h
    change ((positions p _) <<< j).testBit i = true at h
    rw [Nat.testBit_shiftLeft, Bool.and_eq_true] at h
    have hle : j ≤ i := of_decide_eq_true h.1
    have hd := positions_dvd _ _ _ h.2
    have hjd : p ∣ v + j := by
      apply Nat.dvd_of_mod_eq_zero
      change (v + ((p - v) % p)) % p = 0
      rw [Nat.add_mod_mod, Nat.add_sub_of_le hv.le, Nat.mod_self]
    have he : v + j + (i - j) = v + i := by
      rw [Nat.add_assoc, Nat.add_comm j, Nat.sub_add_cancel hle]
    rw [← he]
    exact dvd_add hjd hd

/-- At an even entrance, every marked odd sample is divisible by its basis prime. -/
private theorem multiple_bit_dvd {a width p i : ℕ} (ha : a % 2 = 0) (hp : p.Prime)
    (h : (multipleMask a width p).testBit i = true) : p ∣ a + 1 + 2 * i := by
  rcases hp.eq_two_or_odd with htwo | hodd
  · subst p
    rw [multipleMask, Nat.beq_refl, ha, Nat.beq_refl] at h
    change (0 : ℕ).testBit i = true at h
    simp only [Nat.zero_testBit, Bool.false_eq_true] at h
  have hne : p ≠ 2 := by
    intro he
    subst p
    exact Nat.zero_ne_one hodd
  let k := (p + 1) / 2
  have hk : k * 2 = p + 1 := by
    apply Nat.div_mul_cancel
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod, hodd]
  rw [multipleMask, Bool.eq_false_iff.mpr (hne ∘ Nat.eq_of_beq_eq_true)] at h
  have hr := residue_bit_dvd (Nat.mod_lt (a.succ * k) hp.pos) h
  have hi : p ∣ (a + 1) * k + i := by
    apply Nat.dvd_of_mod_eq_zero
    rw [← Nat.mod_add_mod]
    exact Nat.mod_eq_zero_of_dvd hr
  have he : (a + 1 + 2 * i) * k = (a + 1) * k + i + p * i := by
    calc
      _ = (a + 1) * k + (k * 2) * i := by ring
      _ = _ := by
        rw [hk]; ring
  have hd : p ∣ (a + 1 + 2 * i) * k := he.symm ▸ dvd_add hi (Nat.dvd_mul_right p i)
  rcases hp.dvd_mul.mp hd with hmain | hsmall
  · exact hmain
  · have hall : p ∣ p + 1 := hk ▸ dvd_mul_of_dvd_left hsmall 2
    have hone : p ∣ 1 := (Nat.dvd_add_iff_right (dvd_refl p)).mpr hall
    exact False.elim (hp.ne_one (Nat.dvd_one.mp hone))

/-- A bit in the union certifies a basis prime dividing the sampled integer. -/
private theorem union_bit_dvd {a w i : ℕ} (ha : a % 2 = 0) (ps : List ℕ)
    (hprime : ∀ p ∈ ps, p.Prime) (h : (unionMarks a w ps).testBit i = true) :
    ∃ p ∈ ps, p ∣ a + 1 + 2 * i := by
  induction ps with
  | nil => simp only [unionMarks, Nat.zero_testBit, Bool.false_eq_true] at h
  | cons p ps ih =>
    rw [unionMarks, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with ht | ht
    · unfold boundMask at ht
      cases hv : Nat.ble (p * p) (a + 2 * w) with
      | false =>
        rw [hv] at ht
        change (0 : ℕ).testBit i = true at ht
        simp only [Nat.zero_testBit, Bool.false_eq_true] at ht
      | true =>
        rw [hv] at ht
        exact ⟨p, List.mem_cons_self, multiple_bit_dvd ha (hprime p List.mem_cons_self) ht⟩
    · obtain ⟨q, hq, hdiv⟩ := ih (fun q hq ↦ hprime q (List.mem_cons_of_mem _ hq)) ht
      exact ⟨q, List.mem_cons_of_mem _ hq, hdiv⟩

/-- Mark the composite candidates among the odd samples using the Joint basis. -/
public def jointCompositeMask (a w : ℕ) : ℕ :=
  unionMarks a w JointChebyshev.basePrimes.toList

/-- Membership of the stored Joint basis is checked by its scalar predicate. -/
private theorem joint_base_mem (p : ℕ) :
    p ∈ JointChebyshev.basePrimes.toList ↔ JointChebyshev.baseHas p = true := by
  rw [JointChebyshev.baseHas, Array.contains_iff_mem, Array.mem_toList_iff]

/-- In the Joint range, the packed exclusion bits characterize composite odd samples. -/
public theorem joint_composite_mask_iff {a w i : ℕ} (ha : a % 2 = 0) (hi : i < w)
    (hl : 1000 < a + 1 + 2 * i) (hu : a + 1 + 2 * i ≤ 1000000) :
    (jointCompositeMask a w).testBit i = true ↔ ¬(a + 1 + 2 * i).Prime := by
  constructor
  · intro ht hn
    obtain ⟨p, hp, hd⟩ :=
      union_bit_dvd ha _
        (fun p hp ↦ ((JointChebyshev.baseHas_iff p).mp ((joint_base_mem p).mp hp)).2) ht
    have hb := (JointChebyshev.baseHas_iff p).mp ((joint_base_mem p).mp hp)
    rcases (Nat.dvd_prime hn).mp hd with he | he
    · exact hb.2.ne_one he
    · exact (Nat.not_lt_of_ge (Nat.succ_le_of_lt hl)) (he ▸ hb.1)
  · intro hn
    obtain ⟨p, hp, hs, hd⟩ :=
      JointChebyshev.composite_has_base ((by decide : 2 ≤ 1000).trans hl.le) hu hn
    have hbound : p * p ≤ a + 2 * w := by
      rw [← pow_two]
      refine hs.trans ?_
      have hi' := Nat.mul_le_mul_left 2 (Nat.succ_le_of_lt hi)
      linarith only [hi']
    exact
      marked_in_list hbound hi ((JointChebyshev.baseHas_iff p).mp hp).2 hd _
        ((joint_base_mem p).mpr hp)

end PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal
