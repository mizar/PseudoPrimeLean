/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.SquareDivisorCoverage
public import PseudoPrime.PrimeTestBounds.MillerRabin.IndexedCandidateWitness
public import PseudoPrime.PrimeTestBounds.MillerRabin.AnalyticCandidateWitness

/-! # Shared logarithmic coverage for prime-square divisors -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The first 38 steps use the explicit prime table through 1103. -/
private def early : List CountRow :=
  [⟨⟨19, 8, 2, 2944438979167 / 500000000000, 380666248977 / 100000000000⟩, 5, 6⟩,
    ⟨⟨11, 5, 3, 7193685818397 / 1000000000000, 805070338147 / 200000000000⟩, 4, 6⟩,
    ⟨⟨13, 6, 3, 3847424036193 / 500000000000, 4430816798843 / 1000000000000⟩, 4, 7⟩,
    ⟨⟨19, 8, 3, 8833316937501 / 1000000000000, 51059454739 / 10000000000⟩, 5, 8⟩,
    ⟨⟨29, 10, 3, 10101887489961 / 1000000000000, 5655991810819 / 1000000000000⟩, 5, 9⟩,
    ⟨⟨43, 14, 3, 5641800173541 / 500000000000, 652209279817 / 100000000000⟩, 6, 10⟩,
    ⟨⟨53, 16, 3, 11910875740659 / 1000000000000, 687626461189 / 100000000000⟩, 6, 10⟩,
    ⟨⟨67, 19, 3, 12614077858173 / 1000000000000, 7339537695407 / 1000000000000⟩, 7, 11⟩,
    ⟨⟨71, 20, 3, 6394019815563 / 500000000000, 3739649818891 / 500000000000⟩, 7, 11⟩,
    ⟨⟨83, 23, 3, 13256521823391 / 1000000000000, 7863266724007 / 1000000000000⟩, 7, 12⟩,
    ⟨⟨43, 14, 4, 1880600057847 / 125000000000, 7838056831 / 976562500⟩, 6, 12⟩,
    ⟨⟨53, 16, 4, 3970291913553 / 250000000000, 2121425631081 / 250000000000⟩, 6, 13⟩,
    ⟨⟨67, 19, 4, 4204692619391 / 250000000000, 1136092193777 / 125000000000⟩, 7, 14⟩,
    ⟨⟨89, 24, 4, 4488636369733 / 250000000000, 9926959908721 / 1000000000000⟩, 7, 15⟩,
    ⟨⟨139, 34, 4, 4934473933131 / 250000000000, 700582327623 / 62500000000⟩, 8, 17⟩,
    ⟨⟨83, 23, 5, 4418840607797 / 200000000000, 11495575826631 / 1000000000000⟩, 7, 17⟩,
    ⟨⟨191, 43, 4, 5252273428047 / 250000000000, 12091587291539 / 1000000000000⟩, 8, 18⟩,
    ⟨⟨109, 29, 5, 469134788223 / 20000000000, 3134074208061 / 250000000000⟩, 7, 19⟩,
    ⟨⟨139, 34, 5, 4934473933131 / 200000000000, 13263440975663 / 1000000000000⟩, 8, 20⟩,
    ⟨⟨199, 46, 5, 211732192989 / 8000000000, 14669525806099 / 1000000000000⟩, 8, 22⟩,
    ⟨⟨263, 56, 5, 2786077016089 / 100000000000, 1949844800737 / 125000000000⟩, 9, 23⟩,
    ⟨⟨353, 71, 5, 2933234028467 / 100000000000, 16731920364409 / 1000000000000⟩, 9, 25⟩,
    ⟨⟨263, 56, 6, 8358231048267 / 250000000000, 17934133321717 / 1000000000000⟩, 9, 26⟩,
    ⟨⟨389, 77, 6, 17890738030857 / 500000000000, 19748941111553 / 1000000000000⟩, 9, 29⟩,
    ⟨⟨541, 100, 6, 18880257836541 / 500000000000, 21257361449751 / 1000000000000⟩, 10, 31⟩,
    ⟨⟨401, 79, 7, 41957729991149 / 1000000000000, 11202344817461 / 500000000000⟩, 9, 33⟩,
    ⟨⟨577, 106, 7, 44504895865563 / 1000000000000, 12188521919931 / 500000000000⟩, 10, 36⟩,
    ⟨⟨709, 127, 7, 45946988685731 / 1000000000000, 3200050491453 / 125000000000⟩, 10, 37⟩,
    ⟨⟨577, 106, 8, 6357842266509 / 125000000000, 2703380074657 / 100000000000⟩, 10, 40⟩,
    ⟨⟨797, 139, 8, 6680854678791 / 125000000000, 1456252867429 / 50000000000⟩, 10, 43⟩,
    ⟨⟨919, 157, 8, 1705821530589 / 31250000000, 7517658237621 / 250000000000⟩, 10, 44⟩,
    ⟨⟨797, 139, 9, 60127692109119 / 1000000000000, 15962522522507 / 500000000000⟩, 10, 47⟩,
    ⟨⟨1103, 185, 9, 31526050586643 / 500000000000, 34420558008579 / 1000000000000⟩, 11, 50⟩,
    ⟨⟨967, 163, 10, 3437099247727 / 50000000000, 36163491688613 / 1000000000000⟩, 10, 53⟩,
    ⟨⟨1103, 185, 10, 3502894509627 / 50000000000, 9347743118537 / 250000000000⟩, 11, 54⟩,
    ⟨⟨863, 150, 11, 18591140400481 / 250000000000, 9510961845141 / 250000000000⟩, 10, 55⟩,
    ⟨⟨967, 163, 11, 37808091724997 / 500000000000, 19462325857509 / 500000000000⟩, 10, 57⟩,
    ⟨⟨1103, 185, 11, 38531839605897 / 500000000000, 5033898982571 / 125000000000⟩, 11, 59⟩]

-- Kernel reduction traverses the 64-term logarithm checks for the entire list.
set_option maxRecDepth 16384 in
/-- The first 38 candidates pass both the logarithm and indexed supply checks. -/
private theorem early_checked : early.all CountRow.indexedCheck = true := by decide +kernel

/-- The final 38 steps extend the shared chain to logarithm 350 using RH. -/
private def late : List CountRow :=
  [⟨⟨2401, 274, 10, 3891820298111 / 50000000000, 10306270567811 / 250000000000⟩, 12, 60⟩,
    ⟨⟨1764, 207, 11, 82228731602237 / 1000000000000, 518383668219 / 12500000000⟩, 11, 60⟩,
    ⟨⟨1849, 216, 11, 20686600636317 / 250000000000, 20963013586139 / 500000000000⟩, 11, 61⟩,
    ⟨⟨2025, 235, 11, 83746574774951 / 1000000000000, 21414755661989 / 500000000000⟩, 11, 62⟩,
    ⟨⟨2401, 274, 11, 42810023279221 / 500000000000, 44479676178723 / 1000000000000⟩, 12, 65⟩,
    ⟨⟨2916, 328, 11, 87757649024419 / 1000000000000, 46419750011597 / 1000000000000⟩, 12, 67⟩,
    ⟨⟨2209, 254, 12, 23100885610263 / 250000000000, 46762966037671 / 1000000000000⟩, 12, 68⟩,
    ⟨⟨2401, 274, 12, 11675460894333 / 125000000000, 47650761339743 / 1000000000000⟩, 12, 69⟩,
    ⟨⟨2704, 306, 12, 23707462311489 / 250000000000, 24473653447391 / 500000000000⟩, 12, 71⟩,
    ⟨⟨3481, 385, 12, 6116306165859 / 62500000000, 51652145166983 / 1000000000000⟩, 12, 75⟩,
    ⟨⟨3721, 409, 12, 24665243185041 / 250000000000, 26183081347177 / 500000000000⟩, 12, 76⟩,
    ⟨⟨3969, 434, 12, 1553675522397 / 15625000000, 13266835587103 / 250000000000⟩, 12, 77⟩,
    ⟨⟨3481, 385, 13, 26503993385389 / 250000000000, 55073647814793 / 1000000000000⟩, 12, 80⟩,
    ⟨⟨4489, 486, 13, 54661004052083 / 500000000000, 2902704049003 / 50000000000⟩, 13, 84⟩,
    ⟨⟨3969, 434, 14, 3625242885593 / 31250000000, 60070687488361 / 1000000000000⟩, 12, 87⟩,
    ⟨⟨5184, 554, 14, 59873325666231 / 500000000000, 63436982851303 / 1000000000000⟩, 13, 92⟩,
    ⟨⟨4489, 486, 15, 12614077858173 / 100000000000, 65138187648847 / 1000000000000⟩, 13, 94⟩,
    ⟨⟨5329, 568, 15, 25742756646891 / 200000000000, 1053780023967 / 15625000000⟩, 13, 98⟩,
    ⟨⟨6724, 702, 15, 26440315483587 / 200000000000, 70579425434799 / 1000000000000⟩, 13, 102⟩,
    ⟨⟨6724, 702, 16, 8813438494529 / 62500000000, 74383306281607 / 1000000000000⟩, 13, 108⟩,
    ⟨⟨6084, 641, 17, 7406405005373 / 50000000000, 957537173177 / 12500000000⟩, 13, 111⟩,
    ⟨⟨7569, 783, 17, 15184087603427 / 100000000000, 19990536244411 / 250000000000⟩, 13, 116⟩,
    ⟨⟨9216, 937, 17, 19398479813739 / 125000000000, 10372852782987 / 125000000000⟩, 14, 120⟩,
    ⟨⟨9216, 937, 18, 10269783430803 / 62500000000, 86954161846479 / 1000000000000⟩, 14, 126⟩,
    ⟨⟨9216, 937, 19, 21680653909473 / 125000000000, 90872480780363 / 1000000000000⟩, 14, 132⟩,
    ⟨⟨12100, 1202, 19, 35723650780023 / 200000000000, 5972527372391 / 62500000000⟩, 14, 138⟩,
    ⟨⟨12996, 1283, 20, 9472396896789 / 50000000000, 100966324840331 / 1000000000000⟩, 14, 146⟩,
    ⟨⟨13924, 1366, 21, 50092188556893 / 250000000000, 106400570526021 / 1000000000000⟩, 14, 154⟩,
    ⟨⟨15876, 1541, 22, 106398201952933 / 500000000000, 56588157427497 / 500000000000⟩, 14, 164⟩,
    ⟨⟨18225, 1748, 23, 225642639808171 / 1000000000000, 24054750020519 / 200000000000⟩, 15, 174⟩,
    ⟨⟨19600, 1869, 24, 29649854535657 / 125000000000, 63085449406627 / 500000000000⟩, 15, 183⟩,
    ⟨⟨20736, 1968, 25, 9939626599153 / 40000000000, 131780155310423 / 1000000000000⟩, 15, 191⟩,
    ⟨⟨23409, 2199, 26, 26158277191241 / 100000000000, 69493493327001 / 500000000000⟩, 15, 201⟩,
    ⟨⟨24336, 2279, 27, 545384448783 / 2000000000, 9022371577587 / 62500000000⟩, 15, 209⟩,
    ⟨⟨25281, 2360, 28, 70964658831087 / 250000000000, 9358829721653 / 62500000000⟩, 15, 217⟩,
    ⟨⟨30276, 2785, 29, 29922520735447 / 100000000000, 15892669775621 / 100000000000⟩, 15, 230⟩,
    ⟨⟨35344, 3210, 30, 1570932588849 / 5000000000, 16770695331671 / 100000000000⟩, 16, 242⟩,
    ⟨⟨41616, 3730, 31, 329723439618359 / 1000000000000, 176989448453133 / 1000000000000⟩, 16, 256⟩]

-- Kernel reduction traverses the 64-term logarithm checks for the entire list.
set_option maxRecDepth 16384 in
/-- The remaining candidates pass the logarithm and analytic supply checks. -/
private theorem late_checked : late.all CountRow.analyticCheck = true := by decide +kernel

/-- Each indexed candidate has the required prime supply without any RH hypothesis. -/
private theorem early_ready : ∀ d ∈ early, d.Valid := by
  intro d hd
  exact d.indexed_sound (List.all_eq_true.mp early_checked d hd)

/-- Under RH both lists supply the counts used in the square bound through 350. -/
private theorem full_ready (hRH : RiemannHypothesis) : ∀ d ∈ early ++ late, d.Valid := by
  intro d hd
  rcases List.mem_append.mp hd with he | hl
  · exact early_ready d he
  · exact d.analytic_sound hRH (List.all_eq_true.mp late_checked d hl)

/-- Initial logarithmic cap for the witness given by the prime divisor itself. -/
private def seed : ℚ :=
  187233267097 / 31250000000

/-- The initial cap is strictly below twice the logarithm of the successor of 19.
Use the lower Taylor bound with a positive rational margin. -/
private theorem seed_lt : (seed : ℝ) < 2 * Real.log ((19 : ℕ) + 1 : ℝ) := by
  have h :
    Analysis.fineLogCheck ((19 + 1 : ℕ) : ℚ) 5 64 (seed / 2 + 1 / 1000000000000000000)
        (seed / 2 + 1) =
      true := by
    decide +kernel
  have hs := (Analysis.fineLogCheck_sound h).1
  simp only [Rat.cast_add, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_natCast,
    Nat.cast_add, Nat.cast_one] at hs
  rw [mul_comm, ← div_lt_iff₀ (by norm_num only : (0 : ℝ) < 2)]
  exact (lt_add_of_pos_right _ (by norm_num only : (0 : ℝ) < 1 / 1000000000000000000)).trans_le hs

/-- A list meeting the seed budget and the successive candidate budgets
gives a rejecting prime on the requested interval by the divisor chain theorem. -/
private theorem shared_bound {n p : ℕ} (hn : 1 < n) (ho : Odd n) (hp : p.Prime) (hdiv : p ^ 2 ∣ n)
    (L : List CountRow) (hcert : ∀ d ∈ L, d.Valid) (c lo hi : ℚ) (hc : 0 ≤ c) (hl : 0 ≤ lo)
    (hb : ((19 : ℕ) : ℚ) ≤ c * lo ^ 2) (hcheck : squareChainCheck c lo hi seed L = true)
    (hL : (lo : ℝ) ≤ Real.log n) (hU : Real.log n ≤ (hi : ℝ)) :
    ∃ r : ℕ,
      r.Prime ∧
        (r : ℝ) ≤ (c : ℝ) * Real.log n ^ 2 ∧ ¬PrimeTest.StrongMillerRabinPass n (r : ZMod n) := by
  exact
    squareCoverage_sound_divisor hn ho hp hdiv (Rat.cast_nonneg.mpr hc) (Rat.cast_nonneg.mpr hl) hL
      hU seed_lt hb L hcert hcheck

/-- An odd input divisible by a prime square with logarithm in
`[85 / 2, 161 / 2]` has a rejecting prime bounded by `3/10 * (log n)²`.
The first 38 certified candidates cover this interval from the common seed. -/
theorem exists_prime_reject_03_square_mid {n p : ℕ} (hn : 1 < n) (ho : Odd n) (hp : p.Prime)
    (hdiv : p ^ 2 ∣ n) (hL : (85 / 2 : ℝ) ≤ Real.log n) (hU : Real.log n ≤ 161 / 2) :
    ∃ r : ℕ,
      r.Prime ∧
        (r : ℝ) ≤ (3 / 10 : ℝ) * Real.log n ^ 2 ∧
        ¬PrimeTest.StrongMillerRabinPass n (r : ZMod n) := by
  have h :=
    shared_bound hn ho hp hdiv early early_ready (3 / 10) (85 / 2) (161 / 2) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [Rat.cast_div, Rat.cast_ofNat] at h
  exact h hL hU

/-- Under RH, an odd prime square with logarithm in
`[8, 350]` has a rejecting prime bounded by `371/1000 * (log n)²`.
All 76 certified candidates cover this interval from the common seed. -/
theorem exists_prime_reject_square_371 {n p : ℕ} (hn : 1 < n) (ho : Odd n) (hp : p.Prime)
    (hpow : n = p ^ 2) (hRH : RiemannHypothesis) (hlo : (8 : ℝ) ≤ Real.log n)
    (hhi : Real.log n ≤ 350) :
    ∃ r : ℕ,
      r.Prime ∧
        (r : ℝ) ≤ (371 / 1000 : ℝ) * (Real.log n) ^ 2 ∧
        ¬PrimeTest.StrongMillerRabinPass n (r : ZMod n) := by
  have hdiv : p ^ 2 ∣ n := hpow ▸ dvd_refl _
  have h :=
    shared_bound hn ho hp hdiv (early ++ late) (full_ready hRH) (371 / 1000) (8) 350
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [Rat.cast_div, Rat.cast_ofNat] at h
  exact h hlo hhi

end PseudoPrime.PrimeTestBounds.MillerRabin
