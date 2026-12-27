/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannXi.CriticalLineZeros
public import PseudoPrime.AnalyticNumberTheory.RiemannXi.CriticalNormalizedSign
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ZeroHeightCounting
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.LowZero100Bounds
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.LowZero100Bounds
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ZeroCount100RH
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ZetaFiniteGridApprox
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.LowZero100FastBounds
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.LowZero100EndpointChecksNode01Lower
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.LowZero100EndpointChecksNode01Upper
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.LowZero100EndpointChecksNode02Lower
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.LowZero100EndpointChecksNode02Upper
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.LowZero100EndpointChecksNode03Lower
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.LowZero100EndpointChecksNode03Upper
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.LowZero100EndpointChecksNode04Lower
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.LowZero100EndpointChecksNode04Upper
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.LowZero100EndpointChecksNode05Lower
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.LowZero100EndpointChecksNode05Upper
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.LowZero100EndpointChecksNode06Lower
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.LowZero100EndpointChecksNode06Upper
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.LowZero100EndpointChecksNode07Lower
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.LowZero100EndpointChecksNode07Upper
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.LowZero100EndpointChecksNode08Lower
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.LowZero100EndpointChecksNode08Upper
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.LowZero100EndpointChecksNode09Lower
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.LowZero100EndpointChecksNode09Upper
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.LowZero100EndpointChecksNode10Lower
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.LowZero100EndpointChecksNode10Upper
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.LowZero100EndpointChecksNode11Lower
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.LowZero100EndpointChecksNode11Upper
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.LowZero100EndpointChecksNode12Lower
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.LowZero100EndpointChecksNode12Upper
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.LowZero100EndpointChecksNode13Lower
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.LowZero100EndpointChecksNode13Upper
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.LowZero100EndpointChecksNode14Lower
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.LowZero100EndpointChecksNode14Upper
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.LowZero100EndpointChecksNode15Lower
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.LowZero100EndpointChecksNode15Upper
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.LowZero100EndpointChecksNode16Lower
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.LowZero100EndpointChecksNode16Upper
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.LowZero100EndpointChecksNode17Lower
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.LowZero100EndpointChecksNode17Upper
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.LowZero100EndpointChecksNode18Lower
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.LowZero100EndpointChecksNode18Upper
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.LowZero100EndpointChecksNode19Lower
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.LowZero100EndpointChecksNode19Upper
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.LowZero100EndpointChecksNode20Lower
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.LowZero100EndpointChecksNode20Upper
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.LowZero100EndpointChecksNode21Lower
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.LowZero100EndpointChecksNode21Upper
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.LowZero100EndpointChecksNode22Lower
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.LowZero100EndpointChecksNode22Upper
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.LowZero100EndpointChecksNode23Lower
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.LowZero100EndpointChecksNode23Upper
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.LowZero100EndpointChecksNode24Lower
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.LowZero100EndpointChecksNode24Upper
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.LowZero100EndpointChecksNode25Lower
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.LowZero100EndpointChecksNode25Upper
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.LowZero100EndpointChecksNode26Lower
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.LowZero100EndpointChecksNode26Upper
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.LowZero100EndpointChecksNode27Lower
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.LowZero100EndpointChecksNode27Upper
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.LowZero100EndpointChecksNode28Lower
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.LowZero100EndpointChecksNode28Upper
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.LowZero100EndpointChecksNode29Lower
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.LowZero100EndpointChecksNode29Upper

/-! # Endpoint signs and completeness of the zeros through height 100 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- The xi function changes sign at the endpoints of each of the 29 rational
candidate intervals. This proposition is the remaining finite sign-certificate
input; it does not assert the signs without proof. -/
def LowZero100SignChanges : Prop :=
  ∀ i : Fin 29,
    let a : ℝ := lowZero100Lower i
    let b : ℝ := a + 1 / 100
    let f := fun t : ℝ ↦ (RiemannXi.riemannXi (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)).re
    (f a < 0 ∧ 0 < f b) ∨ (f b < 0 ∧ 0 < f a)

/-- The normalized zeta value has the prescribed alternating margin `9/100000` at both
endpoints of each of the 29 candidate intervals. The zero-based even indices have negative
lower-endpoint values and positive upper-endpoint values; odd indices have the reverse signs. -/
def LowZero100SignMargins : Prop :=
  ∀ i : Fin 29,
    let a : ℝ := lowZero100Lower i
    let b : ℝ := a + 1 / 100
    if i.val % 2 = 0 then
      RiemannXi.normalizedZeta a < -(9 / 100000 : ℝ) ∧ (9 / 100000 : ℝ) < RiemannXi.normalizedZeta b
    else
      (9 / 100000 : ℝ) < RiemannXi.normalizedZeta a ∧ RiemannXi.normalizedZeta b < -(9 / 100000 : ℝ)

/-- Each rational bracket starts at height at least 14 and ends at most at 100.
The finite check supplies the range for the approximation and the xi sign transfer. -/
private theorem low_zero_bracket_range :
    ∀ i : Fin 29, 14 ≤ lowZero100Lower i ∧ lowZero100Lower i + 1 / 100 ≤ 100 := by decide +kernel

/-- The ordinates belong to the open intervals used in the height-100 sign certificate. -/
def LowZero100OpenBoxes (g : Fin 29 → ℝ) : Prop :=
  ∀ i, (lowZero100Lower i : ℝ) < g i ∧ g i < (lowZero100Lower i : ℝ) + 1 / 100

/-- Height-100 endpoint signs give ordered zeros strictly inside their certified intervals. -/
theorem low_zero_100_open_of_signs (hsign : LowZero100SignChanges) :
    ∃ g : Fin 29 → ℝ,
      StrictMono g ∧
        (∀ i, 0 < g i) ∧
        (∀ i, g i ≤ 100) ∧
        (∀ i, riemannZeta (((1 / 2 : ℝ) : ℂ) + (g i : ℂ) * Complex.I) = 0) ∧
        LowZero100OpenBoxes g := by
  let a : Fin 29 → ℝ := fun i ↦ lowZero100Lower i
  let b : Fin 29 → ℝ := fun i ↦ (lowZero100Lower i : ℝ) + 1 / 100
  have hpa : ∀ i : Fin 29, (0 : ℚ) ≤ lowZero100Lower i := by decide +kernel
  have hbu : ∀ i : Fin 29, lowZero100Lower i + (1 / 100 : ℚ) ≤ 100 := by decide +kernel
  have hsepq : ∀ i j : Fin 29, i < j → lowZero100Lower i + (1 / 100 : ℚ) ≤ lowZero100Lower j := by
    decide +kernel
  have hab : ∀ i, a i < b i := by
    intro i
    dsimp only [a, b]
    linarith only
  have hsep : ∀ i j, i < j → b i ≤ a j := by
    intro i j hij
    have h := hsepq i j hij
    dsimp only [a, b]
    have hr : ((lowZero100Lower i + (1 / 100 : ℚ) : ℚ) : ℝ) ≤ (lowZero100Lower j : ℝ) :=
      Rat.cast_le.mpr h
    norm_num only [Rat.cast_add, Rat.cast_div, Rat.cast_ofNat] at hr
    exact hr
  have hs :
    ∀ i,
      let f := fun t : ℝ ↦ (RiemannXi.riemannXi (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)).re
      (f (a i) < 0 ∧ 0 < f (b i)) ∨ (f (b i) < 0 ∧ 0 < f (a i)) :=
    hsign
  obtain ⟨g, hm, hg, hz⟩ := RiemannXi.critical_zeros_of_sign_intervals a b hab hsep hs
  refine ⟨g, hm, ?_, ?_, hz, hg⟩
  · intro i
    have h : (0 : ℝ) ≤ a i := by
      dsimp only [a]
      exact_mod_cast hpa i
    exact h.trans_lt (hg i).1
  · intro i
    have h : b i ≤ (100 : ℝ) := by
      dsimp only [b]
      have hr : ((lowZero100Lower i + (1 / 100 : ℚ) : ℚ) : ℝ) ≤ ((100 : ℚ) : ℝ) :=
        Rat.cast_le.mpr (hbu i)
      norm_num only [Rat.cast_add, Rat.cast_div, Rat.cast_ofNat] at hr
      exact hr
    exact (hg i).2.le.trans h

/-- Certified sign changes on the candidate intervals produce the ordered
critical-line zero ordinates and both bracket predicates. The rational
endpoints are checked internally for positivity, separation and height. -/
theorem low_zero_100_of_signs (hsign : LowZero100SignChanges) :
    ∃ g : Fin 29 → ℝ,
      StrictMono g ∧
        (∀ i, 0 < g i) ∧
        (∀ i, g i ≤ 100) ∧
        (∀ i, riemannZeta (((1 / 2 : ℝ) : ℂ) + (g i : ℂ) * Complex.I) = 0) ∧
        LowZero100LowerBounds g ∧ LowZero100UpperBounds g := by
  obtain ⟨g, hm, hp, hh, hz, hb⟩ := low_zero_100_open_of_signs hsign
  exact ⟨g, hm, hp, hh, hz, fun i ↦ (hb i).1.le, fun i ↦ (hb i).2.le⟩

/-- Under RH and the 29 endpoint sign changes, the internally certified
height-100 upper bound and the constructed zeros give the exact count 58. -/
theorem count_100_eq_58_of_signs (hRH : RiemannHypothesis) (hs : LowZero100SignChanges) :
    zeroCount 100 = 58 := by
  obtain ⟨g, hm, hp, hh, hz, _, _⟩ := low_zero_100_of_signs hs
  exact critical_zeros_count_eq_58 hRH (zero_count_100_le_58_of_RH hRH) g hm hp hh hz

/-- The phase check succeeds at the rational height and its finite value is below
the negative threshold needed to certify the normalized zeta margin. -/
private def NegativeEndpoint (t : ℚ) : Prop :=
  endpointPrecisePhaseCheck t = true ∧ (endpointFastRotated t).1 < (-913 / 10000000 : ℚ)

/-- The phase check succeeds at the rational height and its finite value is above
the positive threshold needed to certify the normalized zeta margin. -/
private def PositiveEndpoint (t : ℚ) : Prop :=
  endpointPrecisePhaseCheck t = true ∧ (913 / 10000000 : ℚ) < (endpointFastRotated t).1

/-- Match each bracket to its two kernel checks. The left endpoint is negative
for even indices and positive for odd indices, with the opposite sign on the right. -/
private theorem low_zero_endpoint_checks (i : Fin 29) :
    let a := lowZero100Lower i
    let b := a + 1 / 100
    if i.val % 2 = 0 then NegativeEndpoint a ∧ PositiveEndpoint b
    else PositiveEndpoint a ∧ NegativeEndpoint b := by
  fin_cases i
  · exact And.intro endpoint_01_lower_check endpoint_01_upper_check
  · exact And.intro endpoint_02_lower_check endpoint_02_upper_check
  · exact And.intro endpoint_03_lower_check endpoint_03_upper_check
  · exact And.intro endpoint_04_lower_check endpoint_04_upper_check
  · exact And.intro endpoint_05_lower_check endpoint_05_upper_check
  · exact And.intro endpoint_06_lower_check endpoint_06_upper_check
  · exact And.intro endpoint_07_lower_check endpoint_07_upper_check
  · exact And.intro endpoint_08_lower_check endpoint_08_upper_check
  · exact And.intro endpoint_09_lower_check endpoint_09_upper_check
  · exact And.intro endpoint_10_lower_check endpoint_10_upper_check
  · exact And.intro endpoint_11_lower_check endpoint_11_upper_check
  · exact And.intro endpoint_12_lower_check endpoint_12_upper_check
  · exact And.intro endpoint_13_lower_check endpoint_13_upper_check
  · exact And.intro endpoint_14_lower_check endpoint_14_upper_check
  · exact And.intro endpoint_15_lower_check endpoint_15_upper_check
  · exact And.intro endpoint_16_lower_check endpoint_16_upper_check
  · exact And.intro endpoint_17_lower_check endpoint_17_upper_check
  · exact And.intro endpoint_18_lower_check endpoint_18_upper_check
  · exact And.intro endpoint_19_lower_check endpoint_19_upper_check
  · exact And.intro endpoint_20_lower_check endpoint_20_upper_check
  · exact And.intro endpoint_21_lower_check endpoint_21_upper_check
  · exact And.intro endpoint_22_lower_check endpoint_22_upper_check
  · exact And.intro endpoint_23_lower_check endpoint_23_upper_check
  · exact And.intro endpoint_24_lower_check endpoint_24_upper_check
  · exact And.intro endpoint_25_lower_check endpoint_25_upper_check
  · exact And.intro endpoint_26_lower_check endpoint_26_upper_check
  · exact And.intro endpoint_27_lower_check endpoint_27_upper_check
  · exact And.intro endpoint_28_lower_check endpoint_28_upper_check
  · exact And.intro endpoint_29_lower_check endpoint_29_upper_check

/-- On a bracket in the approximation range, transfer both rational checks to
normalized zeta. The right endpoint uses the same rational increment after casting. -/
private theorem endpoint_pair_margins {a : ℚ} (ha : 14 ≤ a) (hb : a + 1 / 100 ≤ 100) {p : Prop}
    [Decidable p]
    (h :
      if p then NegativeEndpoint a ∧ PositiveEndpoint (a + 1 / 100)
      else PositiveEndpoint a ∧ NegativeEndpoint (a + 1 / 100)) :
    if p then
      RiemannXi.normalizedZeta a < -(9 / 100000 : ℝ) ∧
        (9 / 100000 : ℝ) < RiemannXi.normalizedZeta ((a : ℝ) + 1 / 100)
    else
      (9 / 100000 : ℝ) < RiemannXi.normalizedZeta a ∧
        RiemannXi.normalizedZeta ((a : ℝ) + 1 / 100) < -(9 / 100000 : ℝ) := by
  have ha' : a ≤ 100 := by linarith only [hb]
  have hb' : 14 ≤ a + 1 / 100 := by linarith only [ha]
  have hc : ((a + 1 / 100 : ℚ) : ℝ) = (a : ℝ) + 1 / 100 := by
    simp only [Rat.cast_add, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
  rw [← hc]
  by_cases hp : p
  · rw [ite_eq_left hp] at h ⊢
    exact
      ⟨endpoint_fast_negative_margin a ha ha' h.1.1 h.1.2,
        endpoint_fast_positive_margin _ hb' hb h.2.1 h.2.2⟩
  · rw [ite_eq_right hp] at h ⊢
    exact
      ⟨endpoint_fast_positive_margin a ha ha' h.1.1 h.1.2,
        endpoint_fast_negative_margin _ hb' hb h.2.1 h.2.2⟩

/-- All 58 candidate endpoints satisfy the prescribed alternating normalized zeta margins
of `9/100000`. Each endpoint follows from a kernel-checked rational approximation and the
uniform analytic error bound, without RH or an external numerical table. -/
theorem low_zero_100_sign_margins : LowZero100SignMargins := by
  intro i
  exact
    endpoint_pair_margins (low_zero_bracket_range i).1 (low_zero_bracket_range i).2 (p :=
      i.val % 2 = 0) (low_zero_endpoint_checks i)

/-- Opposite normalized zeta margins give opposite xi signs on each bracket.
Both heights are at least 14, so the sign transfer reverses the two signs. -/
private theorem low_zero_signs_of_margins (hm : LowZero100SignMargins) : LowZero100SignChanges := by
  intro i
  have ha : (14 : ℝ) ≤ lowZero100Lower i := by exact_mod_cast (low_zero_bracket_range i).1
  have hb : (14 : ℝ) ≤ (lowZero100Lower i : ℝ) + 1 / 100 := by linarith only [ha]
  have h := hm i
  dsimp only at h
  split at h
  · exact
      Or.inr
        ⟨(RiemannXi.normalized_zeta_xi_sign hb).1 (by linarith only [h.2]),
          (RiemannXi.normalized_zeta_xi_sign ha).2 (by linarith only [h.1])⟩
  · exact
      Or.inl
        ⟨(RiemannXi.normalized_zeta_xi_sign ha).1 (by linarith only [h.1]),
          (RiemannXi.normalized_zeta_xi_sign hb).2 (by linarith only [h.2])⟩

/-- All 29 candidate intervals have opposite xi endpoint signs. Each pair follows from
kernel-checked rational finite approximations and the uniform analytic error bounds; no RH
assumption or external zero table is used. This supplies the input for the low-zero count and
the global Lee–Nosal estimate. -/
theorem low_zero_100_sign_changes : LowZero100SignChanges := by
  exact low_zero_signs_of_margins low_zero_100_sign_margins

/-- There are 29 strictly increasing positive critical-line zeta zeros through height 100,
each in its internally certified candidate interval. The endpoint sign changes and continuity
provide these zeros without assuming RH. -/
theorem low_zero_100_exists :
    ∃ g : Fin 29 → ℝ,
      StrictMono g ∧
        (∀ i, 0 < g i) ∧
        (∀ i, g i ≤ 100) ∧
        (∀ i, riemannZeta (((1 / 2 : ℝ) : ℂ) + (g i : ℂ) * Complex.I) = 0) ∧
        LowZero100LowerBounds g ∧ LowZero100UpperBounds g := by
  exact low_zero_100_of_signs low_zero_100_sign_changes

/-- Under RH, the multiplicity-weighted number of nontrivial zeta zeros through height 100
is exactly 58. The certified 29 positive zeros and the independently proved upper bound
force equality. -/
theorem count_100_eq_58_of_RH (hRH : RiemannHypothesis) : zeroCount 100 = 58 := by
  exact count_100_eq_58_of_signs hRH low_zero_100_sign_changes

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
