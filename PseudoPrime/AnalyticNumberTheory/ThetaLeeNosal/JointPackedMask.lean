/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module
public import PseudoPrime.AnalyticNumberTheory.JointChebyshev.SieveBounds
import all PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaPackedBasis4096

/-! # Exact packed composite mask for Joint -/

namespace PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal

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
