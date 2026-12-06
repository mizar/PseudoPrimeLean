/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTest.MillerRabin.AGP.LeastPassingCarmichael

/-! # Five-base checks for the middle first-prime branches -/

namespace PseudoPrime.PrimeTest.MillerRabin.AGP

/-- Reduce the extended-Euclidean coefficient to its least nonnegative residue. -/
private def inverseResidue (a m : ℕ) : ℕ := (a.gcdA m % (m : ℤ)).toNat

/-- A solution of the unit product congruence has the computed residue. -/
private theorem inverseResidue_eq {a m s : ℕ} (hm : 0 < m) (h : a * s ≡ 1 [MOD m]) :
    s % m = inverseResidue a m := by
  have hcop := Nat.coprime_of_mul_modEq_one s h
  have hmz : (m : ℤ) ≠ 0 := Int.ofNat_ne_zero.mpr hm.ne'
  have hz : ((inverseResidue a m : ℕ) : ℤ) = a.gcdA m % (m : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hmz)
  have hlt : inverseResidue a m < m := by
    apply Int.ofNat_lt.mp
    rw [hz]
    exact Int.emod_lt _ hmz
  have hi : a * inverseResidue a m ≡ 1 [MOD m] := by
    apply Int.natCast_modEq_iff.mp
    rw [Int.natCast_mul, hz]
    exact ((Int.mod_modEq (a.gcdA m) m).mul_left a).trans
      (by simpa only [hcop.gcd_eq_one, Nat.cast_one] using Int.gcd_a_modEq a m)
  have he := (h.trans hi.symm).cancel_left_of_coprime (by rw [Nat.gcd_comm, hcop.gcd_eq_one])
  exact (show s % m = inverseResidue a m % m from he).trans (Nat.mod_eq_of_lt hlt)

/-- Inspect the admissible residue class for third factors within the bound. -/
private def thirdResidueCandidates (p q B : ℕ) : List ℕ :=
  let A := p * q
  let M := (p - 1).lcm (q - 1)
  if A.Coprime M then
    let r := inverseResidue A M
    let lower := q / M
    let upper := B / A / M
    ((List.range' lower (upper + 1 - lower)).map fun i ↦ r + M * i).filter fun s ↦
      q < s && A * s ≤ B && decide (s - 1 ∣ A - 1)
  else []

/-- Collect possible pairs for prime second factors and the given first factor. -/
private def tripleResidueCandidates (p B : ℕ) : List (ℕ × ℕ) :=
  ((List.range' (p + 1) ((B / p).sqrt - p)).filter fun q ↦ q.minFac == q).flatMap fun q ↦
    (thirdResidueCandidates p q B).map (q, ·)

/-- The Korselt congruences place the final prime in its residue scan. -/
private theorem mem_thirdResidueCandidates {p q s B : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hs : s.Prime) (hqs : q < s) (hb : p * q * s ≤ B)
    (hc : Nat.IsCarmichael (p * q * s)) :
    s ∈ thirdResidueCandidates p q B := by
  let M := (p - 1).lcm (q - 1)
  have hM : 0 < M :=
    Nat.lcm_pos (Nat.sub_pos_of_lt hp.one_lt) (Nat.sub_pos_of_lt hq.one_lt)
  have hpd := hc.prime_sub_one_dvd hp
    ((dvd_mul_right p q).trans (dvd_mul_right _ s))
  have hqd := hc.prime_sub_one_dvd hq
    ((dvd_mul_left q p).trans (dvd_mul_right _ s))
  have hm : p * q * s ≡ 1 [MOD M] :=
    (Nat.modEq_of_dvd' (Nat.succ_le_of_lt (Nat.mul_pos (Nat.mul_pos hp.pos hq.pos) hs.pos))
      (Nat.lcm_dvd hpd hqd)).symm
  have hcM := Nat.coprime_of_mul_modEq_one s hm
  have hr := inverseResidue_eq hM hm
  have hi₀ : q / M ≤ s / M := Nat.div_le_div_right hqs.le
  have hsb : s ≤ B / (p * q) :=
    (Nat.le_div_iff_mul_le (Nat.mul_pos hp.pos hq.pos)).mpr (by rwa [mul_comm])
  have hi₁ : s / M ≤ B / (p * q) / M := Nat.div_le_div_right hsb
  have hieq : inverseResidue (p * q) M + M * (s / M) = s :=
    hr ▸ Nat.mod_add_div s M
  unfold thirdResidueCandidates
  rw [ite_eq_left hcM]
  apply List.mem_filter.mpr
  refine ⟨List.mem_map.mpr ⟨s / M, List.mem_range'_1.mpr ⟨hi₀, ?_⟩, hieq⟩, ?_⟩
  · rw [Nat.add_sub_of_le (hi₀.trans (hi₁.trans (Nat.le_succ _)))]
    exact Nat.lt_succ_of_le hi₁
  · simp only [hqs, hb, carmichael_last_prime_dvd hc hs, decide_true, Bool.and_self]

/-- An ordered bounded three-prime Carmichael product supplies a candidate pair. -/
private theorem mem_tripleResidueCandidates {p q s B : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hs : s.Prime)
    (hpq : p < q) (hqs : q < s) (hb : p * q * s ≤ B)
    (hc : Nat.IsCarmichael (p * q * s)) :
    (q, s) ∈ tripleResidueCandidates p B := by
  have hqb : q ≤ (B / p).sqrt := by
    apply Nat.le_sqrt'.mpr
    apply (Nat.le_div_iff_mul_le hp.pos).mpr
    rw [mul_comm, pow_two, ← mul_assoc]
    exact (Nat.mul_le_mul_left (p * q) hqs.le).trans hb
  apply List.mem_flatMap.mpr
  refine ⟨q, List.mem_filter.mpr ⟨List.mem_range'_1.mpr ⟨hpq, ?_⟩, beq_iff_eq.mpr hq.minFac_eq⟩,
    List.mem_map.mpr ⟨s, mem_thirdResidueCandidates hp hq hs hqs hb hc, rfl⟩⟩
  rw [Nat.add_right_comm, Nat.add_sub_of_le (hpq.le.trans hqb)]
  exact Nat.lt_succ_of_le hqb

/-- Return the pairs passing all five bases after discarding even and composite first factors. -/
private def passingResidueChunk (start len : ℕ) : List (ℕ × ℕ) :=
  ((List.range' start len).filter fun p ↦ p % 2 == 1 && p.minFac == p).flatMap fun p ↦
    (tripleResidueCandidates p 3215031751).filter fun (q, s) ↦
      [6, 10, 15, 47, 83].all (PrimeTest.strongMillerRabinWithBase (p * q * s))

/-- The checks over adjacent first-factor intervals concatenate. -/
private theorem passingResidueChunk_append (a m n : ℕ) :
    passingResidueChunk a (m + n) =
      passingResidueChunk a m ++ passingResidueChunk (a + m) n := by
  simp only [passingResidueChunk, ← List.range'_append_1, List.filter_append, List.flatMap_append]

/-- The scan of first factors in [239, 259) has no passing pair. -/
private theorem pass239 : passingResidueChunk 239 20 = [] := by
  decide +kernel

/-- The scan of first factors in [259, 279) has no passing pair. -/
private theorem pass259 : passingResidueChunk 259 20 = [] := by
  decide +kernel

/-- The scan of first factors in [279, 299) has no passing pair. -/
private theorem pass279 : passingResidueChunk 279 20 = [] := by
  decide +kernel

/-- The scan of first factors in [299, 319) has no passing pair. -/
private theorem pass299 : passingResidueChunk 299 20 = [] := by
  decide +kernel

/-- The scan of first factors in [319, 339) has no passing pair. -/
private theorem pass319 : passingResidueChunk 319 20 = [] := by
  decide +kernel

/-- The scan of first factors in [339, 359) has no passing pair. -/
private theorem pass339 : passingResidueChunk 339 20 = [] := by
  decide +kernel

/-- The scan of first factors in [359, 379) has no passing pair. -/
private theorem pass359 : passingResidueChunk 359 20 = [] := by
  decide +kernel

/-- The scan of first factors in [379, 399) has no passing pair. -/
private theorem pass379 : passingResidueChunk 379 20 = [] := by
  decide +kernel

/-- The scan of first factors in [399, 419) has no passing pair. -/
private theorem pass399 : passingResidueChunk 399 20 = [] := by
  decide +kernel

/-- The scan of first factors in [419, 439) has no passing pair. -/
private theorem pass419 : passingResidueChunk 419 20 = [] := by
  decide +kernel

/-- The scan of first factors in [439, 459) has no passing pair. -/
private theorem pass439 : passingResidueChunk 439 20 = [] := by
  decide +kernel

/-- The scan of first factors in [459, 479) has no passing pair. -/
private theorem pass459 : passingResidueChunk 459 20 = [] := by
  decide +kernel

/-- The scan of first factors in [479, 499) has no passing pair. -/
private theorem pass479 : passingResidueChunk 479 20 = [] := by
  decide +kernel

/-- The scan of first factors in [499, 519) has no passing pair. -/
private theorem pass499 : passingResidueChunk 499 20 = [] := by
  decide +kernel

/-- The scan of first factors in [519, 539) has no passing pair. -/
private theorem pass519 : passingResidueChunk 519 20 = [] := by
  decide +kernel

/-- The scan of first factors in [539, 559) has no passing pair. -/
private theorem pass539 : passingResidueChunk 539 20 = [] := by
  decide +kernel

/-- The scan of first factors in [559, 579) has no passing pair. -/
private theorem pass559 : passingResidueChunk 559 20 = [] := by
  decide +kernel

/-- The scan of first factors in [579, 599) has no passing pair. -/
private theorem pass579 : passingResidueChunk 579 20 = [] := by
  decide +kernel

/-- The scan of first factors in [599, 619) has no passing pair. -/
private theorem pass599 : passingResidueChunk 599 20 = [] := by
  decide +kernel

/-- The scan of first factors in [619, 639) has no passing pair. -/
private theorem pass619 : passingResidueChunk 619 20 = [] := by
  decide +kernel

/-- The scan of first factors in [639, 659) has no passing pair. -/
private theorem pass639 : passingResidueChunk 639 20 = [] := by
  decide +kernel

/-- The scan of first factors in [659, 679) has no passing pair. -/
private theorem pass659 : passingResidueChunk 659 20 = [] := by
  decide +kernel

/-- The scan of first factors in [679, 699) has no passing pair. -/
private theorem pass679 : passingResidueChunk 679 20 = [] := by
  decide +kernel

/-- The scan of first factors in [699, 719) has no passing pair. -/
private theorem pass699 : passingResidueChunk 699 20 = [] := by
  decide +kernel

/-- The scan of first factors in [719, 739) has no passing pair. -/
private theorem pass719 : passingResidueChunk 719 20 = [] := by
  decide +kernel

/-- The scan of first factors in [739, 759) has no passing pair. -/
private theorem pass739 : passingResidueChunk 739 20 = [] := by
  decide +kernel

/-- The scan of first factors in [759, 779) has no passing pair. -/
private theorem pass759 : passingResidueChunk 759 20 = [] := by
  decide +kernel

/-- The scan of first factors in [779, 799) has no passing pair. -/
private theorem pass779 : passingResidueChunk 779 20 = [] := by
  decide +kernel

/-- The scan of first factors in [799, 819) has no passing pair. -/
private theorem pass799 : passingResidueChunk 799 20 = [] := by
  decide +kernel

/-- The scan of first factors in [819, 839) has no passing pair. -/
private theorem pass819 : passingResidueChunk 819 20 = [] := by
  decide +kernel

/-- The scan of first factors in [839, 859) has no passing pair. -/
private theorem pass839 : passingResidueChunk 839 20 = [] := by
  decide +kernel

/-- The scan of first factors in [859, 879) has no passing pair. -/
private theorem pass859 : passingResidueChunk 859 20 = [] := by
  decide +kernel

/-- The scan of first factors in [879, 899) has no passing pair. -/
private theorem pass879 : passingResidueChunk 879 20 = [] := by
  decide +kernel

/-- The scan of first factors in [899, 919) has no passing pair. -/
private theorem pass899 : passingResidueChunk 899 20 = [] := by
  decide +kernel

/-- The scan of first factors in [919, 939) has no passing pair. -/
private theorem pass919 : passingResidueChunk 919 20 = [] := by
  decide +kernel

/-- The scan of first factors in [939, 959) has no passing pair. -/
private theorem pass939 : passingResidueChunk 939 20 = [] := by
  decide +kernel

/-- The scan of first factors in [959, 979) has no passing pair. -/
private theorem pass959 : passingResidueChunk 959 20 = [] := by
  decide +kernel

/-- The scan of first factors in [979, 999) has no passing pair. -/
private theorem pass979 : passingResidueChunk 979 20 = [] := by
  decide +kernel

/-- The scan of first factors in [999, 1019) has no passing pair. -/
private theorem pass999 : passingResidueChunk 999 20 = [] := by
  decide +kernel

/-- The scan of first factors in [1019, 1039) has no passing pair. -/
private theorem pass1019 : passingResidueChunk 1019 20 = [] := by
  decide +kernel

/-- The scan of first factors in [1039, 1059) has no passing pair. -/
private theorem pass1039 : passingResidueChunk 1039 20 = [] := by
  decide +kernel

/-- The scan of first factors in [1059, 1079) has no passing pair. -/
private theorem pass1059 : passingResidueChunk 1059 20 = [] := by
  decide +kernel

/-- The scan of first factors in [1079, 1099) has no passing pair. -/
private theorem pass1079 : passingResidueChunk 1079 20 = [] := by
  decide +kernel

/-- The scan of first factors in [1099, 1119) has no passing pair. -/
private theorem pass1099 : passingResidueChunk 1099 20 = [] := by
  decide +kernel

/-- The scan of first factors in [1119, 1139) has no passing pair. -/
private theorem pass1119 : passingResidueChunk 1119 20 = [] := by
  decide +kernel

/-- The scan of first factors in [1139, 1159) has no passing pair. -/
private theorem pass1139 : passingResidueChunk 1139 20 = [] := by
  decide +kernel

/-- The scan of first factors in [1159, 1179) has no passing pair. -/
private theorem pass1159 : passingResidueChunk 1159 20 = [] := by
  decide +kernel

/-- The scan of first factors in [1179, 1199) has no passing pair. -/
private theorem pass1179 : passingResidueChunk 1179 20 = [] := by
  decide +kernel

/-- The scan of first factors in [1199, 1201) has no passing pair. -/
private theorem pass1199 : passingResidueChunk 1199 2 = [] := by
  decide +kernel

/-- No candidate pair passes across the full middle range of first factors. -/
private theorem passingResidueChunk_empty : passingResidueChunk 239 962 = [] := by
  rw [passingResidueChunk_append 239 20 942, pass239, List.nil_append]
  rw [passingResidueChunk_append 259 20 922, pass259, List.nil_append]
  rw [passingResidueChunk_append 279 20 902, pass279, List.nil_append]
  rw [passingResidueChunk_append 299 20 882, pass299, List.nil_append]
  rw [passingResidueChunk_append 319 20 862, pass319, List.nil_append]
  rw [passingResidueChunk_append 339 20 842, pass339, List.nil_append]
  rw [passingResidueChunk_append 359 20 822, pass359, List.nil_append]
  rw [passingResidueChunk_append 379 20 802, pass379, List.nil_append]
  rw [passingResidueChunk_append 399 20 782, pass399, List.nil_append]
  rw [passingResidueChunk_append 419 20 762, pass419, List.nil_append]
  rw [passingResidueChunk_append 439 20 742, pass439, List.nil_append]
  rw [passingResidueChunk_append 459 20 722, pass459, List.nil_append]
  rw [passingResidueChunk_append 479 20 702, pass479, List.nil_append]
  rw [passingResidueChunk_append 499 20 682, pass499, List.nil_append]
  rw [passingResidueChunk_append 519 20 662, pass519, List.nil_append]
  rw [passingResidueChunk_append 539 20 642, pass539, List.nil_append]
  rw [passingResidueChunk_append 559 20 622, pass559, List.nil_append]
  rw [passingResidueChunk_append 579 20 602, pass579, List.nil_append]
  rw [passingResidueChunk_append 599 20 582, pass599, List.nil_append]
  rw [passingResidueChunk_append 619 20 562, pass619, List.nil_append]
  rw [passingResidueChunk_append 639 20 542, pass639, List.nil_append]
  rw [passingResidueChunk_append 659 20 522, pass659, List.nil_append]
  rw [passingResidueChunk_append 679 20 502, pass679, List.nil_append]
  rw [passingResidueChunk_append 699 20 482, pass699, List.nil_append]
  rw [passingResidueChunk_append 719 20 462, pass719, List.nil_append]
  rw [passingResidueChunk_append 739 20 442, pass739, List.nil_append]
  rw [passingResidueChunk_append 759 20 422, pass759, List.nil_append]
  rw [passingResidueChunk_append 779 20 402, pass779, List.nil_append]
  rw [passingResidueChunk_append 799 20 382, pass799, List.nil_append]
  rw [passingResidueChunk_append 819 20 362, pass819, List.nil_append]
  rw [passingResidueChunk_append 839 20 342, pass839, List.nil_append]
  rw [passingResidueChunk_append 859 20 322, pass859, List.nil_append]
  rw [passingResidueChunk_append 879 20 302, pass879, List.nil_append]
  rw [passingResidueChunk_append 899 20 282, pass899, List.nil_append]
  rw [passingResidueChunk_append 919 20 262, pass919, List.nil_append]
  rw [passingResidueChunk_append 939 20 242, pass939, List.nil_append]
  rw [passingResidueChunk_append 959 20 222, pass959, List.nil_append]
  rw [passingResidueChunk_append 979 20 202, pass979, List.nil_append]
  rw [passingResidueChunk_append 999 20 182, pass999, List.nil_append]
  rw [passingResidueChunk_append 1019 20 162, pass1019, List.nil_append]
  rw [passingResidueChunk_append 1039 20 142, pass1039, List.nil_append]
  rw [passingResidueChunk_append 1059 20 122, pass1059, List.nil_append]
  rw [passingResidueChunk_append 1079 20 102, pass1079, List.nil_append]
  rw [passingResidueChunk_append 1099 20 82, pass1099, List.nil_append]
  rw [passingResidueChunk_append 1119 20 62, pass1119, List.nil_append]
  rw [passingResidueChunk_append 1139 20 42, pass1139, List.nil_append]
  rw [passingResidueChunk_append 1159 20 22, pass1159, List.nil_append]
  rw [passingResidueChunk_append 1179 20 2, pass1179, List.nil_append]
  exact pass1199

/-- Every branch with first prime from 239 to 1200 passes the five-base check.
The product bound forces three factors and the certified scan has no passing pair. -/
public theorem check_carmichael_middle_branch
    {p : ℕ} (hp0 : 239 ≤ p) (hp1 : p < 1201)
    (hp : p ∈ Nat.primesLE (Nat.sqrt 3215031751)) :
    checkCarmichaelBranch {6, 10, 15, 47, 83} 3215031751 p = true := by
  apply checkCarmichaelBranch_of_pass
  intro n hn hpass
  have hpp := Nat.prime_of_mem_primesLE hp
  rw [restrictedBranch_eq _ hpp.pos] at hn
  obtain ⟨hc, hb⟩ := mem_carmichaelSearch_iff.mp
    ((mem_carmichaelSearch_iff_branch (by decide)).mpr ⟨p, hp, hn⟩)
  have hB : 3215031751 < p ^ 4 :=
    (by decide : 3215031751 < (239 : ℕ) ^ 4).trans_le (Nat.pow_le_pow_left hp0 4)
  obtain ⟨q, s, hpq, hqs, hqp, hsp, rfl⟩ := carmichael_branch_three_factors hpp hB hn
  have hpd := (dvd_mul_right p q).trans (dvd_mul_right (p * q) s)
  have hpo := Nat.odd_iff.mp (Odd.of_dvd_nat hc.odd hpd)
  have hlist : [6, 10, 15, 47, 83].all (PrimeTest.strongMillerRabinWithBase (p * q * s)) =
      true := by
    apply List.all_eq_true.mpr
    intro b hb
    apply List.all_eq_true.mp hpass b
    rw [Finset.mem_sort]
    simpa only [List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert, Finset.mem_singleton]
      using hb
  have hm : (q, s) ∈ passingResidueChunk 239 962 := by
    refine List.mem_flatMap.mpr ⟨p, List.mem_filter.mpr ⟨List.mem_range'_1.mpr ⟨hp0, hp1⟩, ?_⟩, ?_⟩
    · simp only [hpo, hpp.minFac_eq, beq_self_eq_true, Bool.and_self]
    · exact List.mem_filter.mpr ⟨mem_tripleResidueCandidates hpp hqp hsp hpq hqs hb hc, hlist⟩
  exact (List.not_mem_nil (passingResidueChunk_empty ▸ hm)).elim

end PseudoPrime.PrimeTest.MillerRabin.AGP
