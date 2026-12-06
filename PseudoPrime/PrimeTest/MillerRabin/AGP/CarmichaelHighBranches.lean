/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTest.MillerRabin.AGP.LeastPassingCarmichael

/-! # Arithmetic exclusions for the largest first-prime branches -/

namespace PseudoPrime.PrimeTest.MillerRabin.AGP

/-- Scan final factors satisfying the three Korselt divisibility tests. -/
private def highThirdCandidates (p q : ℕ) : List ℕ :=
  (List.range' (q + 2) ((3215031751 / (p * q) - q) / 2) 2).filter fun s ↦
    let n := p * q * s
    (n - 1) % (p - 1) == 0 && (n - 1) % (q - 1) == 0 && (n - 1) % (s - 1) == 0

/-- Enumerate prime second factors whose square can fit in the product. -/
private def highCandidates (p : ℕ) : List ℕ :=
  ((List.range' (p + 2) (((3215031751 / p).sqrt - p) / 2) 2).filter
    (fun q ↦ q.minFac == q)).flatMap (highThirdCandidates p)

/-- Retain the odd first factors with no smaller prime factor in the given interval. -/
private def firstCandidates (start length : ℕ) : List ℕ :=
  (List.range' start length).filter fun p ↦ p % 2 == 1 && p.minFac == p

/-- Scan all possible triples in the given first-factor interval. -/
private def highScan (start length : ℕ) : List ℕ :=
  (firstCandidates start length).flatMap highCandidates

/-- Adjacent first-factor intervals concatenate their candidate lists. -/
private theorem highScan_append (start m n : ℕ) :
    highScan start (m + n) = highScan start m ++ highScan (start + m) n := by
  simp only [highScan, firstCandidates, ← List.range'_append_1, List.filter_append,
    List.flatMap_append]

/-- No candidate has first factor in [1201, 1226). -/
private theorem scan1201 : highScan 1201 25 = [] := by
  decide +kernel

/-- No candidate has first factor in [1226, 1251). -/
private theorem scan1226 : highScan 1226 25 = [] := by
  decide +kernel

/-- No candidate has first factor in [1251, 1276). -/
private theorem scan1251 : highScan 1251 25 = [] := by
  decide +kernel

/-- No candidate has first factor in [1276, 1301). -/
private theorem scan1276 : highScan 1276 25 = [] := by
  decide +kernel

/-- No candidate has first factor in [1301, 1326). -/
private theorem scan1301 : highScan 1301 25 = [] := by
  decide +kernel

/-- No candidate has first factor in [1326, 1351). -/
private theorem scan1326 : highScan 1326 25 = [] := by
  decide +kernel

/-- No candidate has first factor in [1351, 1376). -/
private theorem scan1351 : highScan 1351 25 = [] := by
  decide +kernel

/-- No candidate has first factor in [1376, 1401). -/
private theorem scan1376 : highScan 1376 25 = [] := by
  decide +kernel

/-- No candidate has first factor in [1401, 1426). -/
private theorem scan1401 : highScan 1401 25 = [] := by
  decide +kernel

/-- No candidate has first factor in [1426, 1451). -/
private theorem scan1426 : highScan 1426 25 = [] := by
  decide +kernel

/-- No candidate has first factor in [1451, 1476). -/
private theorem scan1451 : highScan 1451 25 = [] := by
  decide +kernel

/-- Combine the checks from 1201 through the largest possible first factor. -/
private theorem highCandidates_empty : highScan 1201 275 = [] := by
  rw [highScan_append 1201 25 250, scan1201, List.nil_append]
  rw [highScan_append 1226 25 225, scan1226, List.nil_append]
  rw [highScan_append 1251 25 200, scan1251, List.nil_append]
  rw [highScan_append 1276 25 175, scan1276, List.nil_append]
  rw [highScan_append 1301 25 150, scan1301, List.nil_append]
  rw [highScan_append 1326 25 125, scan1326, List.nil_append]
  rw [highScan_append 1351 25 100, scan1351, List.nil_append]
  rw [highScan_append 1376 25 75, scan1376, List.nil_append]
  rw [highScan_append 1401 25 50, scan1401, List.nil_append]
  rw [highScan_append 1426 25 25, scan1426, List.nil_append]
  exact scan1451

/-- A larger odd factor in the bounded interval occurs in its step-two scan. -/
private theorem memOddRangeAbove {a b x : ℕ} (hax : a < x) (hxb : x ≤ b)
    (ha : a % 2 = 1) (hx : x % 2 = 1) :
    x ∈ List.range' (a + 2) ((b - a) / 2) 2 := by
  have hmod : a ≡ x [MOD 2] := ha.trans hx.symm
  obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' hax.le).mp hmod
  have hpos : 0 < k := by
    apply Nat.pos_of_ne_zero
    intro h
    rw [h, mul_zero] at hk
    exact Nat.sub_ne_zero_of_lt hax hk
  have hkb : k ≤ (b - a) / 2 := (Nat.le_div_iff_mul_le (by decide)).mpr (by
    rw [mul_comm, ← hk]
    exact Nat.sub_le_sub_right hxb a)
  apply List.mem_range'.mpr
  refine ⟨k - 1, (Nat.sub_lt hpos (by decide)).trans_le hkb, ?_⟩
  calc
    x = a + 2 * k := by rw [← hk, Nat.add_sub_of_le hax.le]
    _ = a + 2 + 2 * (k - 1) := by
      rw [Nat.add_assoc, add_comm 2, ← Nat.mul_succ, Nat.succ_eq_add_one,
        Nat.sub_add_cancel hpos]

/-- No bounded branch starting at a prime of at least 1201 can be completed.
The product bound forces three factors, and the Korselt scan is empty. -/
public theorem carmichael_high_branch_empty {p : ℕ}
    (hp0 : 1201 ≤ p) (hp : p ∈ Nat.primesLE (Nat.sqrt 3215031751)) :
    carmichaelSearchBranch 3215031751 p = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro n hn
  have hpp := Nat.prime_of_mem_primesLE hp
  obtain ⟨hc, hb⟩ := mem_carmichaelSearch_iff.mp
    ((mem_carmichaelSearch_iff_branch (by decide)).mpr ⟨p, hp, hn⟩)
  have hb4 : 3215031751 < p ^ 4 :=
    (by decide : 3215031751 < (1201 : ℕ) ^ 4).trans_le (Nat.pow_le_pow_left hp0 _)
  have hpcube := (carmichael_branch_dvd_cube hpp.pos hn).2
  have hpmax : p < 1476 := by
    apply lt_of_not_ge
    intro h
    exact (by decide : ¬ ((1476 : ℕ) ^ 3 ≤ 3215031751))
      ((Nat.pow_le_pow_left h 3).trans (hpcube.trans hb))
  obtain ⟨q, s, hpq, hqs, hqp, hsp, rfl⟩ := carmichael_branch_three_factors hpp hb4 hn
  have hpD : p ∣ p * q * s := (dvd_mul_right p q).trans (dvd_mul_right _ s)
  have hqD : q ∣ p * q * s := (dvd_mul_left q p).trans (dvd_mul_right _ s)
  have hsD : s ∣ p * q * s := dvd_mul_left s (p * q)
  have hpo := Nat.odd_iff.mp (Odd.of_dvd_nat hc.odd hpD)
  have hqo := Nat.odd_iff.mp (Odd.of_dvd_nat hc.odd hqD)
  have hso := Nat.odd_iff.mp (Odd.of_dvd_nat hc.odd hsD)
  have hqbound : q ≤ (3215031751 / p).sqrt := by
    apply Nat.le_sqrt'.mpr
    apply (Nat.le_div_iff_mul_le hpp.pos).mpr
    rw [mul_comm, pow_two, ← mul_assoc]
    exact (Nat.mul_le_mul_left (p * q) hqs.le).trans hb
  have hsbound : s ≤ 3215031751 / (p * q) :=
    (Nat.le_div_iff_mul_le (Nat.mul_pos hpp.pos hqp.pos)).mpr (by rwa [mul_comm])
  have hm : s ∈ highScan 1201 275 := by
    apply List.mem_flatMap.mpr
    refine ⟨p, List.mem_filter.mpr ⟨List.mem_range'_1.mpr ⟨hp0, hpmax⟩, ?_⟩, ?_⟩
    · simp only [hpo, hpp.minFac_eq, beq_self_eq_true, Bool.and_self]
    apply List.mem_flatMap.mpr
    have hq : q ∈ (List.range' (p + 2) (((3215031751 / p).sqrt - p) / 2) 2).filter
        (fun q ↦ q.minFac == q) :=
      List.mem_filter.mpr ⟨memOddRangeAbove hpq hqbound hpo hqo, beq_iff_eq.mpr hqp.minFac_eq⟩
    refine ⟨q, hq, List.mem_filter.mpr
      ⟨memOddRangeAbove hqs hsbound hqo hso, ?_⟩⟩
    simp only [Bool.and_eq_true, beq_iff_eq, Nat.mod_eq_zero_of_dvd (hc.prime_sub_one_dvd hpp hpD),
      Nat.mod_eq_zero_of_dvd (hc.prime_sub_one_dvd hqp hqD),
      Nat.mod_eq_zero_of_dvd (hc.prime_sub_one_dvd hsp hsD), and_self]
  exact List.not_mem_nil (highCandidates_empty ▸ hm)

/-- The large first-prime branches need no base tests in a minimality proof,
since their bounded search lists are empty. -/
public theorem check_carmichael_high_branch {W : Finset ℕ} {p : ℕ}
    (hp0 : 1201 ≤ p) (hp : p ∈ Nat.primesLE (Nat.sqrt 3215031751)) :
    checkCarmichaelBranch W 3215031751 p = true := by
  apply checkCarmichaelBranch_of_pass
  intro n hn _
  rw [restrictedBranch_eq _ (Nat.prime_of_mem_primesLE hp).pos,
    carmichael_high_branch_empty hp0 hp] at hn
  exact (List.not_mem_nil hn).elim

end PseudoPrime.PrimeTest.MillerRabin.AGP
