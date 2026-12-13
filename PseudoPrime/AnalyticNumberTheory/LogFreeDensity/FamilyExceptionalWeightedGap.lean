/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.LogFreeDensity.FamilyExceptionalConductors
public import PseudoPrime.AnalyticNumberTheory.LogFreeDensity.FamilyWeightedGap

/-! # Weighted zero sums after removing a bounded exceptional conductor set -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.LogFreeDensity

/-- Every family occurrence has absolute ordinate at most its ledger height.
Extract the recorded zero and read the imaginary interval of the closed rectangle.
This is the geometric input when excluding bad conductors from a weighted packet. -/
theorem occurrence_height_le {Q H : ℕ} {σ : ℝ} {o : FamilyZeroOccurrence Q}
    (ho : o ∈ occurrenceLedger Q σ H) : |(occurrenceValue o).im| ≤ H := by
  obtain ⟨q, χ, ρ, i, hne, heq, hp, hρ⟩ := ledger_mem_extract ho
  subst o
  have hb := (DirichletL.mem_completedZerosInRectangle_iff.mp hρ).1
  rw [DirichletL.completedRectangleBox, Rectangle.rectangleClosedBox, Complex.mem_reProdIm] at hb
  have him := hb.2
  simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    zero_mul, mul_one, zero_sub, Complex.add_im, Complex.one_im, zero_add, add_zero,
    Complex.ofReal_re] at him
  rw [Set.uIcc_of_le (by linarith only [(Nat.cast_nonneg H : (0 : ℝ) ≤ H)] : -(H : ℝ) ≤ H)] at him
  exact abs_le.mpr him

/-- Read the lower real-part threshold from a zero occurrence in the ledger. -/
theorem occurrence_re_ge {R T : ℕ} {σ : ℝ} {o : FamilyZeroOccurrence R} (hσ : σ ≤ 1)
    (ho : o ∈ occurrenceLedger R σ T) : σ ≤ (occurrenceValue o).re := by
  obtain ⟨q, χ, ρ, i, hχ, rfl, _, hρ⟩ := ledger_mem_extract ho
  have hbox := ((DirichletL.mem_completedZerosInRectangle_iff (hχ := hχ)).mp hρ).1
  rw [DirichletL.completedRectangleBox, Rectangle.rectangleClosedBox, Complex.mem_reProdIm] at hbox
  have hre := hbox.1
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, Complex.one_re, Complex.add_re, mul_zero, mul_one, sub_zero, add_zero,
    Set.uIcc_of_le hσ] at hre
  exact hre.1

/-- The height ledger is empty on the line Re(s) = 1 at every level and height.
Every occurrence would give a nonprincipal completed L-function zero on that line. -/
theorem occurrenceLedger_one (R J : ℕ) : occurrenceLedger R 1 J = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro o ho
  have hre := occurrence_re_ge (le_refl (1 : ℝ)) ho
  obtain ⟨q, χ, ρ, i, hne, rfl, _, hρ⟩ := ledger_mem_extract ho
  exact
    (not_lt_of_ge hre)
      (DirichletL.completedLFunction_zero_re_lt_one hne
        ((DirichletL.mem_completedZerosInRectangle_iff (hχ := hne)).mp hρ).2)

/-- If a progression modulus avoids the fixed-height exceptional set,
every completed zero of a primitive nonprincipal character with
conductor dividing that modulus lies strictly left of the threshold
below the selected height. -/
theorem zero_re_lt_of_level_avoids {R H n : ℕ} {σ : ℝ} {q : Fin R}
    {χ : DirichletCharacter ℂ (q.val + 1)} (hp : χ.IsPrimitive) (hne : χ ≠ 1) (hqn : q.val + 1 ∣ n)
    (havoid : ∀ e ∈ exceptionalConductorsAtHeight R H σ, ¬e ∣ n) {ρ : ℂ}
    (hz : χ.completedLFunction ρ = 0) (hh : |ρ.im| ≤ H) : ρ.re < σ := by
  by_contra h
  exact havoid _ (mem_exceptional_at_height hp hne hz (le_of_not_gt h) hh) hqn

/-- A fixed-height packet in a strip of width `b/log R` has uniformly
bounded cardinality. For a level avoiding the exceptional set at width
`c/log R`, each summand is at most `y^(1-c/log R)`. This estimates
the contribution of the packet without a lower bound on `log y/log R`. -/
theorem fixed_height_packet_pow_le {b c y : ℝ} {R H n : ℕ} (hb : 0 < b) (hR : 2 ≤ R) (hHR : H ≤ R)
    (hlog : 2 * b ≤ Real.log R) (hy : 1 ≤ y)
    (havoid : ∀ e ∈ exceptionalConductorsAtHeight R H (1 - c / Real.log R), ¬e ∣ n)
    (S : Finset (FamilyZeroOccurrence R)) (hS : S ⊆ occurrenceLedger R (1 - b / Real.log R) H)
    (hdvd : ∀ o ∈ S, o.1.val + 1 ∣ n) :
    ∑ o ∈ S, y ^ (occurrenceValue o).re ≤
      familyDensityCoeff * Real.exp (familyDensityExponent * b) * y ^ (1 - c / Real.log R) := by
  have hR₁ : (1 : ℝ) < R := by exact_mod_cast (Nat.one_lt_two.trans_le hR)
  have hl := Real.log_pos hR₁
  have hσ : 1 - b / Real.log R ≤ 1 := sub_le_self _ (div_nonneg hb.le hl.le)
  have hσ₁ : (1 / 2 : ℝ) ≤ 1 - b / Real.log R := by
    have h := (div_le_iff₀ hl).mpr (show b ≤ (1 / 2 : ℝ) * Real.log R by linarith only [hlog])
    linarith only [h]
  have hsub : S ⊆ occurrenceLedger R (1 - b / Real.log R) R := by
    intro o ho
    have hh := (occurrence_height_le (hS ho)).trans (Nat.cast_le.mpr hHR)
    have hre := occurrence_re_ge hσ (hS ho)
    obtain ⟨q, χ, ρ, i, hne, rfl, hp, hr⟩ := ledger_mem_extract (hS ho)
    have hz := ((DirichletL.mem_completedZerosInRectangle_iff (hχ := hne)).mp hr).2
    exact
      ledger_mem_of_coords i hne hp hz hre (DirichletL.completedLFunction_zero_re_lt_one hne hz).le
        hh
  have hcount : (S.card : ℝ) ≤ familyZeros R (1 - b / Real.log R) := by
    rw [← familyNatZeros_eq, familyNat_ledger_card]
    exact_mod_cast Finset.card_le_card hsub
  have he :
    (R : ℝ) ^ (familyDensityExponent * (1 - (1 - b / Real.log R))) =
      Real.exp (familyDensityExponent * b) := by
    rw [Real.rpow_def_of_pos (zero_lt_one.trans hR₁)]
    congr 1
    calc
      _ = familyDensityExponent * ((b / Real.log R) * Real.log R) := by ring
      _ = _ := by rw [div_mul_cancel₀ _ hl.ne']
  have hcard := hcount.trans (familyDensity_at.2.2 R hR _ hσ₁ hσ)
  rw [Real.rpow_eq_pow, he] at hcard
  calc
    _ ≤ ∑ _o ∈ S, y ^ (1 - c / Real.log R) := by
      apply Finset.sum_le_sum
      intro o ho
      have hh := occurrence_height_le (hS ho)
      have hqn := hdvd o ho
      obtain ⟨q, χ, ρ, i, hne, rfl, hp, hr⟩ := ledger_mem_extract (hS ho)
      have hz := (DirichletL.mem_completedZerosInRectangle_iff (hχ := hne)).mp hr |>.2
      exact
        Real.rpow_le_rpow_of_exponent_le hy (zero_re_lt_of_level_avoids hp hne hqn havoid hz hh).le
    _ = (S.card : ℝ) * y ^ (1 - c / Real.log R) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hcard (Real.rpow_nonneg (zero_le_one.trans hy) _)

/-- At a polynomial height cutoff `T ≤ R^k`, a strip of width
`b/log R` contains at most `C exp(A*b*(k+2))` primitive zero
occurrences. Use the separated density bound in conductor and height. -/
theorem near_one_packet_card_le {b : ℝ} {R T : ℕ} {k : ℝ} (hb : 0 < b) (hR : 2 ≤ R) (hT : 2 ≤ T)
    (hTk : (T : ℝ) ≤ (R : ℝ) ^ k) (hlog : 2 * b ≤ Real.log R)
    (hstrip : familyDensityExponent * (b / Real.log R) ≤ 1 / 2)
    (S : Finset (FamilyZeroOccurrence R)) (hS : S ⊆ occurrenceLedger R (1 - b / Real.log R) T) :
    (S.card : ℝ) ≤ familyDensityCoeff * Real.exp (familyDensityExponent * b * (k + 2)) := by
  obtain ⟨hA, hC, hcount⟩ := familyDensity_heights_at
  let a := familyDensityExponent * (b / Real.log R)
  have hR₂ : (2 : ℝ) ≤ R := by exact_mod_cast hR
  have hR₁ : (1 : ℝ) < R := (by norm_num only : (1 : ℝ) < 2).trans_le hR₂
  have hl := Real.log_pos hR₁
  have ha : 0 ≤ a := mul_nonneg hA.le (div_nonneg hb.le hl.le)
  have hσ : 1 - b / Real.log R ≤ 1 := sub_le_self _ (div_nonneg hb.le hl.le)
  have hσ₁ : (1 / 2 : ℝ) ≤ 1 - b / Real.log R := by
    have h := (div_le_iff₀ hl).mpr (show b ≤ (1 / 2 : ℝ) * Real.log R by linarith only [hlog])
    linarith only [h]
  have hδ : familyDensityExponent * (1 - (1 - b / Real.log R)) = a := by
    dsimp only [a]
    ring
  have hN : (S.card : ℝ) ≤ familyNatZeros R (1 - b / Real.log R) T := by
    rw [familyNat_ledger_card]
    exact_mod_cast Finset.card_le_card hS
  have hbnd := hN.trans ((hcount R _ hσ₁ hσ (hδ.symm ▸ hstrip)).1 T hT)
  rw [hδ] at hbnd
  have hRpow : ((R + 1 : ℕ) : ℝ) ≤ (R : ℝ) ^ (2 : ℝ) := by
    rw [Real.rpow_ofNat, Nat.cast_add, Nat.cast_one]
    nlinarith only [hR₂, mul_nonneg (sub_nonneg.mpr hR₂) (Nat.cast_nonneg (α := ℝ) R)]
  have hQ := Real.rpow_le_rpow (Nat.cast_nonneg ((R + 1 : ℕ))) hRpow ha
  have hU := Real.rpow_le_rpow (Nat.cast_nonneg T) hTk ha
  refine
    hbnd.trans
      ((mul_le_mul (mul_le_mul_of_nonneg_left hQ hC.le) hU (Real.rpow_nonneg (Nat.cast_nonneg T) _)
            (mul_nonneg hC.le
              (Real.rpow_nonneg (Real.rpow_nonneg (Nat.cast_nonneg R) _) _))).trans_eq
        ?_)
  rw [mul_assoc, ← Real.rpow_mul (Nat.cast_nonneg R), ← Real.rpow_mul (Nat.cast_nonneg R), ←
    Real.rpow_add (zero_lt_one.trans hR₁), Real.rpow_def_of_pos (zero_lt_one.trans hR₁)]
  congr 2
  have he : a * Real.log R = familyDensityExponent * b := by
    dsimp only [a]
    rw [mul_assoc, div_mul_cancel₀ _ hl.ne']
  calc
    _ = (2 + k) * (a * Real.log R) := by ring
    _ = _ := by
      rw [he]; ring

/-- The explicit-formula weight above the fixed height `H > 0` gives a
factor `1/H` in the near-one strip, even up to a polynomial height cutoff. -/
theorem high_near_one_packet_le {b k y : ℝ} {R T H : ℕ} (hb : 0 < b) (hR : 2 ≤ R) (hT : 2 ≤ T)
    (hTk : (T : ℝ) ≤ (R : ℝ) ^ k) (hlog : 2 * b ≤ Real.log R)
    (hstrip : familyDensityExponent * (b / Real.log R) ≤ 1 / 2) (hy : 1 ≤ y) (hH : 0 < H)
    (S : Finset (FamilyZeroOccurrence R)) (hS : S ⊆ occurrenceLedger R (1 - b / Real.log R) T)
    (htail : ∀ o ∈ S, (H : ℝ) ≤ |(occurrenceValue o).im|) :
    ∑ o ∈ S, y ^ (occurrenceValue o).re / ‖occurrenceValue o‖ ≤
      (familyDensityCoeff * Real.exp (familyDensityExponent * b * (k + 2))) * (y / H) := by
  have hH₀ : (0 : ℝ) < H := Nat.cast_pos.mpr hH
  calc
    _ ≤ ∑ _o ∈ S, y / (H : ℝ) := by
      apply Finset.sum_le_sum
      intro o ho
      have hnorm := (htail o ho).trans (Complex.abs_im_le_norm (occurrenceValue o))
      have hre : (occurrenceValue o).re ≤ 1 := by
        obtain ⟨q, χ, ρ, i, hne, rfl, _, hr⟩ := ledger_mem_extract (hS ho)
        exact
          (DirichletL.completedLFunction_zero_re_lt_one hne
              ((DirichletL.mem_completedZerosInRectangle_iff (hχ := hne)).mp hr).2).le
      exact
        (div_le_div_of_nonneg_left (Real.rpow_nonneg (zero_le_one.trans hy) _) hH₀ hnorm).trans
          (div_le_div_of_nonneg_right
            ((Real.rpow_le_rpow_of_exponent_le hy hre).trans_eq (Real.rpow_one y)) hH₀.le)
    _ = (S.card : ℝ) * (y / H) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ :=
      mul_le_mul_of_nonneg_right (near_one_packet_card_le hb hR hT hTk hlog hstrip S hS)
        (div_nonneg (zero_le_one.trans hy) hH₀.le)

/-- For a fixed near-one strip parameter and polynomial height exponent,
choose the exceptional height so that all higher zeros in the strip cost
at most `ε*y`, uniformly at sufficiently large conductor cutoffs. -/
theorem eventually_high_near_one_small {b k ε : ℝ} (hb : 0 < b) (hε : 0 < ε) :
    ∃ H : ℕ,
      0 < H ∧
        ∀ᶠ R : ℕ in Filter.atTop,
          ∀ (T : ℕ),
            2 ≤ T →
              (T : ℝ) ≤ (R : ℝ) ^ k →
              ∀ y : ℝ,
                1 ≤ y →
                  ∀ S : Finset (FamilyZeroOccurrence R),
                    S ⊆ occurrenceLedger R (1 - b / Real.log R) T →
                      (∀ o ∈ S, (H : ℝ) ≤ |(occurrenceValue o).im|) →
                      ∑ o ∈ S, y ^ (occurrenceValue o).re / ‖occurrenceValue o‖ ≤ ε * y := by
  let K := familyDensityCoeff * Real.exp (familyDensityExponent * b * (k + 2))
  let H := max 1 ⌈K / ε⌉₊
  have hH : 0 < H := Nat.zero_lt_one.trans_le (le_max_left _ _)
  have hK : K ≤ ε * (H : ℝ) :=
    ((div_le_iff₀ hε).mp
          ((Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 ⌈K / ε⌉₊)))).trans_eq
      (mul_comm _ _)
  refine ⟨H, hH, ?_⟩
  have hlog :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
      (max (2 * b) (2 * familyDensityExponent * b))
  filter_upwards [Filter.eventually_ge_atTop (2 : ℕ), hlog] with R hR hlog
  change max (2 * b) (2 * familyDensityExponent * b) ≤ Real.log R at hlog
  have hl := (mul_pos (by norm_num only : (0 : ℝ) < 2) hb).trans_le ((le_max_left _ _).trans hlog)
  have hstrip : familyDensityExponent * (b / Real.log R) ≤ 1 / 2 := by
    rw [← mul_div_assoc, div_le_iff₀ hl]
    have h := (le_max_right (2 * b) _).trans hlog
    linarith only [h]
  intro T hT hTk y hy S hS ht
  refine
    (high_near_one_packet_le hb hR hT hTk ((le_max_left _ _).trans hlog) hstrip hy hH S hS ht).trans
      ?_
  calc
    K * (y / (H : ℝ)) ≤ (ε * (H : ℝ)) * (y / (H : ℝ)) :=
      mul_le_mul_of_nonneg_right hK (div_nonneg (zero_le_one.trans hy) (Nat.cast_nonneg H))
    _ = _ := by rw [mul_assoc, mul_div_cancel₀ _ (Nat.cast_pos.mpr hH).ne']

/-- Delete the fixed-height exceptional conductors in the near-one strip.
All remaining zeros of a progression level in that strip are above the
exceptional height, so their combined explicit-formula weight is at most `ε*y`. -/
theorem eventually_near_one_off_small {b k ε : ℝ} (hb : 0 < b) (hε : 0 < ε) :
    ∃ H : ℕ,
      0 < H ∧
        ∀ᶠ R : ℕ in Filter.atTop,
          let σ := 1 - b / Real.log R
          ∀ (T : ℕ),
            2 ≤ T →
              (T : ℝ) ≤ (R : ℝ) ^ k →
              ∀ y : ℝ,
                1 ≤ y →
                  ∀ (n : ℕ),
                    (∀ e ∈ exceptionalConductorsAtHeight R H σ, ¬e ∣ n) →
                      ∀ S : Finset (FamilyZeroOccurrence R),
                        S ⊆ occurrenceLedger R σ T →
                          (∀ o ∈ S, o.1.val + 1 ∣ n) →
                          ∑ o ∈ S, y ^ (occurrenceValue o).re / ‖occurrenceValue o‖ ≤ ε * y := by
  obtain ⟨H, hH, hsmall⟩ := eventually_high_near_one_small (k := k) hb hε
  refine ⟨H, hH, ?_⟩
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (0 : ℝ)
  filter_upwards [hsmall, hlog] with R hsmall hlog
  change 0 ≤ Real.log R at hlog
  dsimp only
  intro T hT hTk y hy n hav S hS hdvd
  apply hsmall T hT hTk y hy S hS
  intro o ho
  by_contra ht
  have hσ : 1 - b / Real.log R ≤ 1 := sub_le_self _ (div_nonneg hb.le hlog)
  have hre := occurrence_re_ge hσ (hS ho)
  have hqn := hdvd o ho
  obtain ⟨q, χ, ρ, i, hne, rfl, hp, hr⟩ := ledger_mem_extract (hS ho)
  have hz := ((DirichletL.mem_completedZerosInRectangle_iff (hχ := hne)).mp hr).2
  exact (not_lt_of_ge hre) (zero_re_lt_of_level_avoids hp hne hqn hav hz (lt_of_not_ge ht).le)

/-- For level exponent θ and split τ, combine the off-exception near-one estimate with the
variable-exponent dyadic bound. The middle contribution decays exponentially in b/κ. -/
theorem eventually_upper_zeros {b k ε κ C A θ τ d : ℝ} (hb : 0 < b) (hε : 0 < ε) (hκ : 0 < κ)
    (hC : 0 ≤ C) (hA : 0 ≤ A) (hd : 0 < d) (hsave : A * θ ≤ 1 - d) (hhalf : 1 / 2 ≤ τ)
    (htau : τ ≤ 1) (hs : A * (1 - τ) < 1) :
    ∃ H : ℕ,
      0 < H ∧
        ∀ᶠ R : ℕ in Filter.atTop,
          let σR := 1 - b / Real.log R
          ∀ (T : ℕ),
            2 ≤ T →
              (T : ℝ) ≤ (R : ℝ) ^ k →
              ∀ (y : ℝ),
                1 < y →
                  Real.log R ≤ κ * Real.log y →
                  ∀ (n : ℕ),
                    0 < n →
                      (n : ℝ) ≤ y ^ θ →
                      (∀ e ∈ exceptionalConductorsAtHeight R H σR, ¬e ∣ n) →
                      ∀ S : Finset (FamilyZeroOccurrence R),
                        (∀ o ∈ S, τ ≤ (occurrenceValue o).re ∧ o.1.val + 1 ∣ n) →
                          S.filter (fun o ↦ σR ≤ (occurrenceValue o).re) ⊆ occurrenceLedger R σR T →
                          (∀ σ : ℝ,
                            τ ≤ σ →
                              σ ≤ 1 →
                              ∀ j : ℕ,
                                (((S.filter (fun o ↦ σ ≤ (occurrenceValue o).re)).filter
                                        (fun o ↦
                                          |(occurrenceValue o).im| ≤ (2 ^ (j + 1) : ℕ))).card :
                                    ℝ) ≤
                                  C * Real.exp (A * Real.log n * (1 - σ)) *
                                    ((2 ^ (j + 1) : ℕ) : ℝ) ^ (A * (1 - σ))) →
                          ∑ o ∈ S, y ^ (occurrenceValue o).re / ‖occurrenceValue o‖ ≤
                            ε * y +
                              (6 * C / (1 - (2 : ℝ) ^ (A * (1 - τ)) * (1 / 2))) *
                                (Real.exp 1 / (1 - Real.exp (-d))) *
                                y *
                                Real.exp (-d * (b / κ)) := by
  classical
  obtain ⟨H, hH, hnear⟩ := eventually_near_one_off_small (k := k) hb hε
  refine ⟨H, hH, ?_⟩
  filter_upwards [hnear, Filter.eventually_ge_atTop (2 : ℕ)] with R hnear hR
  dsimp only
  intro T hT hTk y hy hscale n hn hmod hav S hS hledger hcount
  let σR := 1 - b / Real.log R
  let p (o : FamilyZeroOccurrence R) := σR ≤ (occurrenceValue o).re
  have hR' : (1 : ℝ) < R := by exact_mod_cast (lt_of_lt_of_le (by decide : 1 < 2) hR)
  have hcut : σR ≤ 1 - (b / κ) / Real.log y := by
    rw [div_div]
    exact sub_le_sub_left (div_le_div_of_nonneg_left hb.le (Real.log_pos hR') hscale) 1
  have hnear' :=
    hnear T hT hTk y hy.le n hav (S.filter p) hledger
      (fun o ho ↦ (hS o (Finset.mem_filter.mp ho).1).2)
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hmid :=
    level_middle_zero_sum (S.filter fun o ↦ ¬p o) hy hn' hmod hA hd hsave hhalf htau hs hC
      (div_nonneg hb.le hκ.le) (fun o ho ↦ (hS o (Finset.mem_filter.mp ho).1).1)
      (fun o ho ↦ (le_of_lt (lt_of_not_ge (Finset.mem_filter.mp ho).2)).trans hcut)
      (fun σ hσ hσ₁ j ↦
        (Nat.cast_le.mpr
              (Finset.card_le_card
                (Finset.filter_subset_filter _
                  (Finset.filter_subset_filter _ (Finset.filter_subset _ _))))).trans
          (hcount σ hσ hσ₁ j))
  rw [← Finset.sum_filter_add_sum_filter_not S p]
  exact add_le_add hnear' hmid

/-- For level exponent `83/200`, split the zeros of real part at least `73/125`
at `1 - b/log R`. Avoiding the bounded exceptional set controls the upper
part. A dyadic density bound of exponent `2401/1000` controls the lower part,
with a uniform saving when `log R ≤ κ * log y`. -/
theorem eventually_upper_zeros_231 {b k ε κ C : ℝ} (hb : 0 < b) (hε : 0 < ε) (hκ : 0 < κ)
    (hC : 0 ≤ C) :
    ∃ H : ℕ,
      0 < H ∧
        ∀ᶠ R : ℕ in Filter.atTop,
          let σR := 1 - b / Real.log R
          ∀ (T : ℕ),
            2 ≤ T →
              (T : ℝ) ≤ (R : ℝ) ^ k →
              ∀ (y : ℝ),
                1 < y →
                  Real.log R ≤ κ * Real.log y →
                  ∀ (n : ℕ),
                    0 < n →
                      (n : ℝ) ≤ y ^ (83 / 200 : ℝ) →
                      (∀ e ∈ exceptionalConductorsAtHeight R H σR, ¬e ∣ n) →
                      ∀ S : Finset (FamilyZeroOccurrence R),
                        (∀ o ∈ S, (73 / 125 : ℝ) ≤ (occurrenceValue o).re ∧ o.1.val + 1 ∣ n) →
                          S.filter (fun o ↦ σR ≤ (occurrenceValue o).re) ⊆ occurrenceLedger R σR T →
                          (∀ σ : ℝ,
                            73 / 125 ≤ σ →
                              σ ≤ 1 →
                              ∀ j : ℕ,
                                (((S.filter (fun o ↦ σ ≤ (occurrenceValue o).re)).filter
                                        (fun o ↦
                                          |(occurrenceValue o).im| ≤ (2 ^ (j + 1) : ℕ))).card :
                                    ℝ) ≤
                                  C * Real.exp ((2401 / 1000) * Real.log n * (1 - σ)) *
                                    ((2 ^ (j + 1) : ℕ) : ℝ) ^ ((2401 / 1000 : ℝ) * (1 - σ))) →
                          ∑ o ∈ S, y ^ (occurrenceValue o).re / ‖occurrenceValue o‖ ≤
                            ε * y +
                              (6 * C /
                                  (1 - (2 : ℝ) ^ ((2401 / 1000 : ℝ) * (1 - 73 / 125)) * (1 / 2))) *
                                (Real.exp 1 / (1 - Real.exp (-(3 / 1000)))) *
                                y *
                                Real.exp (-(3 / 1000) * (b / κ)) := by
  exact
    eventually_upper_zeros (k := k) hb hε hκ hC (A := 2401 / 1000) (d := 3 / 1000)
      (by norm_num only) (by norm_num only) (by norm_num only) level_strip_split_231.1
      (by norm_num only) level_strip_split_231.2.2

/-- For any positive tolerance, choose a gap and an exception height uniformly in the level.
The positive rate d absorbs the middle contribution for all polynomial heights. -/
theorem eventually_upper_zeros_small {k ε κ C A θ τ d : ℝ} (hε : 0 < ε) (hκ : 0 < κ) (hC : 0 ≤ C)
    (hA : 0 ≤ A) (hd : 0 < d) (hsave : A * θ ≤ 1 - d) (hhalf : 1 / 2 ≤ τ) (htau : τ ≤ 1)
    (hs : A * (1 - τ) < 1) :
    ∃ b : ℝ,
      0 < b ∧
        ∃ H : ℕ,
          0 < H ∧
            ∀ᶠ R : ℕ in Filter.atTop,
              let σR := 1 - b / Real.log R
              ∀ (T : ℕ),
                2 ≤ T →
                  (T : ℝ) ≤ (R : ℝ) ^ k →
                  ∀ (y : ℝ),
                    1 < y →
                      Real.log R ≤ κ * Real.log y →
                      ∀ (n : ℕ),
                        0 < n →
                          (n : ℝ) ≤ y ^ θ →
                          (∀ e ∈ exceptionalConductorsAtHeight R H σR, ¬e ∣ n) →
                          ∀ S : Finset (FamilyZeroOccurrence R),
                            (∀ o ∈ S, τ ≤ (occurrenceValue o).re ∧ o.1.val + 1 ∣ n) →
                              S.filter (fun o ↦ σR ≤ (occurrenceValue o).re) ⊆
                                occurrenceLedger R σR T →
                              (∀ σ : ℝ,
                                τ ≤ σ →
                                  σ ≤ 1 →
                                  ∀ j : ℕ,
                                    (((S.filter (fun o ↦ σ ≤ (occurrenceValue o).re)).filter
                                            (fun o ↦
                                              |(occurrenceValue o).im| ≤ (2 ^ (j + 1) : ℕ))).card :
                                        ℝ) ≤
                                      C * Real.exp (A * Real.log n * (1 - σ)) *
                                        ((2 ^ (j + 1) : ℕ) : ℝ) ^ (A * (1 - σ))) →
                              ∑ o ∈ S, y ^ (occurrenceValue o).re / ‖occurrenceValue o‖ ≤
                                ε * y := by
  classical
  let M := (6 * C / (1 - (2 : ℝ) ^ (A * (1 - τ)) * (1 / 2))) * (Real.exp 1 / (1 - Real.exp (-d)))
  have hlim := Real.tendsto_exp_atBot.const_mul M
  rw [mul_zero] at hlim
  obtain ⟨B, hB⟩ := Filter.eventually_atBot.mp (hlim.eventually (eventually_lt_nhds (half_pos hε)))
  let t := min B (-1)
  have ht : t < 0 := (min_le_right _ _).trans_lt (by norm_num only)
  let b := (-t / d) * κ
  have hb : 0 < b := mul_pos (div_pos (neg_pos.mpr ht) hd) hκ
  have he : -d * (b / κ) = t := by
    dsimp only [b]
    rw [mul_div_cancel_right₀ _ (ne_of_gt hκ), neg_mul, mul_comm d, div_mul_cancel₀ _ (ne_of_gt hd),
      neg_neg]
  obtain ⟨H, hH, hu⟩ :=
    eventually_upper_zeros (k := k) hb (half_pos hε) hκ hC hA hd hsave hhalf htau hs
  refine ⟨b, hb, H, hH, ?_⟩
  filter_upwards [hu] with R hu
  dsimp only
  intro T hT hTk y hy hscale n hn hmod hav S hS hledger hcount
  have hsmall : M * Real.exp t ≤ ε / 2 := (hB t (min_le_left _ _)).le
  refine (hu T hT hTk y hy hscale n hn hmod hav S hS hledger hcount).trans ?_
  change ε / 2 * y + M * y * Real.exp (-d * (b / κ)) ≤ ε * y
  rw [he, mul_right_comm M]
  linarith only [mul_le_mul_of_nonneg_right hsmall (zero_le_one.trans hy.le)]

/-- For a fixed density constant and a positive error tolerance, choose the
gap parameter and exception height once. The exponential saving in the
middle strip absorbs half the tolerance, and the near-one bound supplies
the other half at every sufficiently large family scale. -/
theorem eventually_upper_zeros_231_small {k ε κ C : ℝ} (hε : 0 < ε) (hκ : 0 < κ) (hC : 0 ≤ C) :
    ∃ b : ℝ,
      0 < b ∧
        ∃ H : ℕ,
          0 < H ∧
            ∀ᶠ R : ℕ in Filter.atTop,
              let σR := 1 - b / Real.log R
              ∀ (T : ℕ),
                2 ≤ T →
                  (T : ℝ) ≤ (R : ℝ) ^ k →
                  ∀ (y : ℝ),
                    1 < y →
                      Real.log R ≤ κ * Real.log y →
                      ∀ (n : ℕ),
                        0 < n →
                          (n : ℝ) ≤ y ^ (83 / 200 : ℝ) →
                          (∀ e ∈ exceptionalConductorsAtHeight R H σR, ¬e ∣ n) →
                          ∀ S : Finset (FamilyZeroOccurrence R),
                            (∀ o ∈ S, (73 / 125 : ℝ) ≤ (occurrenceValue o).re ∧ o.1.val + 1 ∣ n) →
                              S.filter (fun o ↦ σR ≤ (occurrenceValue o).re) ⊆
                                occurrenceLedger R σR T →
                              (∀ σ : ℝ,
                                73 / 125 ≤ σ →
                                  σ ≤ 1 →
                                  ∀ j : ℕ,
                                    (((S.filter (fun o ↦ σ ≤ (occurrenceValue o).re)).filter
                                            (fun o ↦
                                              |(occurrenceValue o).im| ≤ (2 ^ (j + 1) : ℕ))).card :
                                        ℝ) ≤
                                      C * Real.exp ((2401 / 1000) * Real.log n * (1 - σ)) *
                                        ((2 ^ (j + 1) : ℕ) : ℝ) ^ ((2401 / 1000 : ℝ) * (1 - σ))) →
                              ∑ o ∈ S, y ^ (occurrenceValue o).re / ‖occurrenceValue o‖ ≤
                                ε * y := by
  exact
    eventually_upper_zeros_small (k := k) hε hκ hC (A := 2401 / 1000) (d := 3 / 1000)
      (by norm_num only) (by norm_num only) (by norm_num only) level_strip_split_231.1
      (by norm_num only) level_strip_split_231.2.2

/-- For a primitive nonprincipal character of conductor different from four,
avoiding the reduced exceptional set gives a strict zero gap below the cutoff.
Its conductor would otherwise belong to the raw exceptional set and survive erasure.
The separate exclusion of conductor four is explicit. -/
theorem zero_re_lt_off_except {R : ℕ} {q : Fin R} {χ : DirichletCharacter ℂ (q.val + 1)}
    (hp : χ.IsPrimitive) (hne : χ ≠ 1) {σ : ℝ} (hq4 : q.val + 1 ≠ 4)
    (hq : q.val + 1 ∉ exceptionalExceptFour R σ) {ρ : ℂ} (hz : χ.completedLFunction ρ = 0)
    (hh : |ρ.im| ≤ R) : ρ.re < σ := by
  apply zero_re_lt_of_not_mem hp hne ?_ hz hh
  intro hraw
  exact hq (Finset.mem_erase.mpr ⟨hq4, hraw⟩)

/-- There are positive absolute constants such that, for each fixed positive
width parameter, one natural bound works for every sufficiently large cutoff.
The reduced exception set has at most that many elements, all greater than one
and none dividing four. Choose the ceiling bound before the cutoff and erase four.
No zero-free claim for conductor four is made. -/
theorem exists_exceptFourCap :
    ∃ A C : ℝ,
      0 < A ∧
        0 < C ∧
        ∀ (c : ℝ),
          0 < c →
            ∃ D : ℕ,
              ∀ R : ℕ,
                2 ≤ R →
                  2 * c ≤ Real.log R →
                  (exceptionalExceptFour R (1 - c / Real.log R)).card ≤ D ∧
                    (∀ e ∈ exceptionalExceptFour R (1 - c / Real.log R), 1 < e ∧ ¬e ∣ 4) := by
  obtain ⟨A, C, hA, hC, hcard⟩ := exists_exceptionalCap
  refine ⟨A, C, hA, hC, ?_⟩
  intro c hc
  refine ⟨⌈C * Real.exp (A * c)⌉₊, ?_⟩
  intro R hR hlog
  exact ⟨(Finset.card_erase_le).trans (hcard c hc R hR hlog), fun _ he ↦ exceptFour_not_dvd he⟩

/-- There are positive absolute constants giving an exponentially decaying
power-weighted zero sum outside the reduced exceptional conductors, for packets
whose conductors differ from four. The near-one strip and conductor-scale conditions
remain explicit. Extract each actual zero, derive its gap from exception avoidance,
and apply the unconditional weighted family density. The bad-conductor selection
is now concrete; conductor four must still be handled separately. -/
theorem family_inverseOff_at :
    let A := familyDensityExponent
    let C := 16 * familyDensityCoeff * Analysis.exponentialHalfTailConstant
    0 < A ∧
      0 < C ∧
      ∀ (c : ℝ),
        0 < c →
          ∀ (R : ℕ),
            2 ≤ R →
              ∀ (x σ₀ : ℝ),
                1 < x →
                  (1 / 2 : ℝ) ≤ σ₀ →
                  σ₀ ≤ 1 →
                  A * (1 - σ₀) ≤ 1 / 2 →
                  2 * A * Real.log ((R + 1 : ℕ) : ℝ) ≤ Real.log x →
                  ∀ S : Finset (FamilyZeroOccurrence R),
                    S ⊆ occurrenceLedger R (1 / 2) R →
                      (∀ o ∈ S, σ₀ ≤ (occurrenceValue o).re) →
                      (∀ o ∈ S, o.1.val + 1 ≠ 4) →
                      (∀ o ∈ S, o.1.val + 1 ∉ exceptionalExceptFour R (1 - c / Real.log R)) →
                      ∑ o ∈ S, x ^ (occurrenceValue o).re / (1 + (occurrenceValue o).im ^ 2) ≤
                        C * x * Real.exp (-(c / Real.log R) * Real.log x / 2) := by
  let A := familyDensityExponent
  let C := 16 * familyDensityCoeff * Analysis.exponentialHalfTailConstant
  obtain ⟨hA, hC, hbound⟩ := family_inverseGap_at
  refine ⟨hA, hC, ?_⟩
  intro c hc R hR x σ₀ hx hσ₀lo hσ₀hi hδ hscale S hS hβlo hfour havoid
  have hRreal : (1 : ℝ) < R := by
    have hh : (2 : ℝ) ≤ R := by exact_mod_cast hR
    linarith only [hh]
  apply
    hbound R R x σ₀ (c / Real.log R) hx hσ₀lo hσ₀hi hδ (div_nonneg hc.le (Real.log_pos hRreal).le)
      hscale S hS hβlo
  intro o ho
  have hh := occurrence_height_le (hS ho)
  have h4 := hfour o ho
  have hav := havoid o ho
  obtain ⟨q, χ, ρ, i, hne, heq, hp, hρ⟩ := ledger_mem_extract (hS ho)
  subst o
  have hz := (DirichletL.mem_completedZerosInRectangle_iff.mp hρ).2
  exact (zero_re_lt_off_except hp hne h4 hav hz hh).le

/-- There are positive absolute constants giving an exponentially decaying
power-weighted zero sum outside the reduced exceptional conductors, for packets
whose conductors differ from four. The near-one strip and conductor-scale conditions
remain explicit. Extract each actual zero, derive its gap from exception avoidance,
and apply the unconditional weighted family density. The bad-conductor selection
is now concrete; conductor four must still be handled separately. -/
theorem family_inverseOff_le :
    ∃ A C : ℝ,
      0 < A ∧
        0 < C ∧
        ∀ (c : ℝ),
          0 < c →
            ∀ (R : ℕ),
              2 ≤ R →
                ∀ (x σ₀ : ℝ),
                  1 < x →
                    (1 / 2 : ℝ) ≤ σ₀ →
                    σ₀ ≤ 1 →
                    A * (1 - σ₀) ≤ 1 / 2 →
                    2 * A * Real.log ((R + 1 : ℕ) : ℝ) ≤ Real.log x →
                    ∀ S : Finset (FamilyZeroOccurrence R),
                      S ⊆ occurrenceLedger R (1 / 2) R →
                        (∀ o ∈ S, σ₀ ≤ (occurrenceValue o).re) →
                        (∀ o ∈ S, o.1.val + 1 ≠ 4) →
                        (∀ o ∈ S, o.1.val + 1 ∉ exceptionalExceptFour R (1 - c / Real.log R)) →
                        ∑ o ∈ S, x ^ (occurrenceValue o).re / (1 + (occurrenceValue o).im ^ 2) ≤
                          C * x * Real.exp (-(c / Real.log R) * Real.log x / 2) := by
  obtain ⟨hA, hC, hbound⟩ := family_inverseOff_at
  exact ⟨_, _, hA, hC, hbound⟩

end PseudoPrime.AnalyticNumberTheory.LogFreeDensity
