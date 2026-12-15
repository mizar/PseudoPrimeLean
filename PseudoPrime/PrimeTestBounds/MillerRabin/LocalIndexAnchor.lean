/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterEvenCorrection
public import PseudoPrime.PrimeTestBounds.MillerRabin.LocalEvenNumerics

/-! # Local witness anchors for a variable subgroup index -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- If a local modulus satisfies q² ≤ Jn, a certified bound for log J
gives a bound on log q. This is the input to the even-character shift. -/
private theorem local_log_of_index {n q J : ℕ} (hn : 0 < n) (hq : 0 < q) (hJ : 0 < J)
    (hsize : q ^ 2 ≤ J * n) {j : ℝ} (hj : Real.log J ≤ j) : Real.log q ≤ (Real.log n + j) / 2 := by
  have hR : (q : ℝ) ^ 2 ≤ (J : ℝ) * n := by exact_mod_cast hsize
  have hl := Real.log_le_log (pow_pos (Nat.cast_pos.mpr hq) 2) hR
  rw [Real.log_pow, Real.log_mul (Nat.cast_ne_zero.mpr hJ.ne') (Nat.cast_ne_zero.mpr hn.ne')] at hl
  norm_num only [Nat.cast_ofNat] at hl
  linarith only [hl, hj]

/-- Under GRH, an odd nonuniform composite with Fermat subgroup index at most
J and n ≥ J³ has a witness below r² if a local anchor b ≤ r absorbs the log
modulus bound. The even-character kernel needs only a correction at b. -/
public theorem exists_reject_of_index_anchor {n J : ℕ} [NeZero n] (hn : 1 < n) (ho : Odd n)
    (hc : ¬n.Prime) (hu : ¬UniformKorseltTriple n) (hJ : 1 ≤ J)
    (hi : (PrimeTest.fermatSubgroup n).index ≤ J) (hlarge : J ^ 3 ≤ n)
    (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) {r b δ j : ℝ} (hj : Real.log J ≤ j)
    (hb : 8 ≤ b) (hbr : b ≤ r) (hδ : δ < LLS.PaperStatements.fullEndpointEvenGapCorrection b)
    (hshift : (Real.log n + j) / 2 - δ ≤ r) :
    ∃ p : ℕ, p.Prime ∧ (p : ℝ) ≤ r ^ 2 ∧ ¬PrimeTest.StrongMillerRabinPass n (p : ZMod n) := by
  rcases
    localSubgroup_or_uniformKorseltTriple hn ho hc (PrimeTest.fermatSubgroup n) le_rfl hJ hlarge
      hi with
    hlocal | ht
  · obtain ⟨q, hq, hqn, hsize, K, hproper, hpass⟩ := hlocal
    have hqpos : 0 < q := (by decide : 0 < 2).trans_le hq
    let : NeZero q := ⟨hqpos.ne'⟩
    have hlog := local_log_of_index (Nat.zero_lt_of_lt hn) hqpos hJ hsize hj
    obtain ⟨p, hp, hle, hf⟩ :=
      exists_prime_reject_of_local_shift hn ho hqn K hproper hpass hg hb hδ hlog
    have hb₀ := (by norm_num only : (0 : ℝ) ≤ 8).trans hb
    exact ⟨p, hp, hle.trans (pow_le_pow_left₀ (le_max_of_le_left hb₀) (max_le hbr hshift) 2), hf⟩
  · exact False.elim (hu ht)

/-- Fixed endpoint inequalities certify a small-index witness on an entire
logarithmic interval. The left endpoint bounds the anchor radius and proves
n ≥ J³. The right endpoint controls the shift when s ≤ 1/2. -/
public theorem exists_reject_of_index_interval {n J : ℕ} [NeZero n] (hn : 1 < n) (ho : Odd n)
    (hc : ¬n.Prime) (hu : ¬UniformKorseltTriple n) (hJ : 1 ≤ J)
    (hi : (PrimeTest.fermatSubgroup n).index ≤ J)
    (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) {s u v δ j : ℝ} (hs : 0 ≤ s)
    (hhalf : s ≤ 1 / 2) (hL : u ≤ Real.log n) (hU : Real.log n ≤ v) (hj : Real.log J ≤ j)
    (hcube : 3 * j ≤ u) (hb : 8 ≤ s * u)
    (hδ : δ < LLS.PaperStatements.fullEndpointEvenGapCorrection (s * u))
    (hbudget : (1 / 2 - s) * v + j / 2 ≤ δ) :
    ∃ p : ℕ,
      p.Prime ∧
        (p : ℝ) ≤ (s * Real.log n) ^ 2 ∧ ¬PrimeTest.StrongMillerRabinPass n (p : ZMod n) := by
  have hJpos : (0 : ℝ) < J := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hJ)
  have hlog : Real.log ((J : ℝ) ^ 3) ≤ Real.log n := by
    rw [Real.log_pow]
    norm_num only
    linarith only [hj, hcube, hL]
  have hlarge : J ^ 3 ≤ n := by
    exact_mod_cast
      (Real.log_le_log_iff (pow_pos hJpos 3) (Nat.cast_pos.mpr (Nat.zero_lt_of_lt hn))).mp hlog
  have hshift := mul_le_mul_of_nonneg_left hU (sub_nonneg.mpr hhalf)
  exact
    exists_reject_of_index_anchor hn ho hc hu hJ hi hlarge hg hj hb
      (mul_le_mul_of_nonneg_left hL hs) hδ (by linarith only [hbudget, hshift])

/-- Under GRH, for an odd nonuniform composite with log in [u, v], index at
most J implies a prime witness below (s log n)². This is the small-index
branch of one local interval. -/
@[expose]
public def IndexOn (J : ℕ) (s u v : ℝ) : Prop :=
  ∀ n : ℕ,
    1 < n →
      Odd n →
      ¬n.Prime →
      ¬UniformKorseltTriple n →
      AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis →
      u ≤ Real.log n →
      Real.log n ≤ v →
      (∀ [NeZero n],
        (PrimeTest.fermatSubgroup n).index ≤ J →
          ∃ p : ℕ,
            p.Prime ∧
              (p : ℝ) ≤ (s * Real.log n) ^ 2 ∧ ¬PrimeTest.StrongMillerRabinPass n (p : ZMod n))

/-- A checked local correction with positive margin certifies an anchor on
[u, v]. The other conditions are endpoint inequalities and the log J bound. -/
public theorem IndexOn.of_check {J : ℕ} {s u v : ℝ} {b δ ε : ℚ} {k : ℕ} {j : ℝ} (hJ : 1 ≤ J)
    (hs : 0 ≤ s) (hhalf : s ≤ 1 / 2) (hj : Real.log J ≤ j) (hcube : 3 * j ≤ u) (hb : 8 ≤ (b : ℝ))
    (hbu : (b : ℝ) = s * u) (hbudget : (1 / 2 - s) * v + j / 2 ≤ (δ : ℝ)) (hε : 0 < ε)
    (hcheck : localCorrectionCheck b (δ + ε) k = true) : IndexOn J s u v := by
  intro n hn ho hc hu hg hL hU hzero hi
  have h := localCorrectionCheck_sound hcheck
  rw [Rat.cast_add] at h
  have hδ := (lt_add_of_pos_right (δ : ℝ) (Rat.cast_pos.mpr hε)).trans_le h
  rw [hbu] at hb hδ
  exact exists_reject_of_index_interval hn ho hc hu hJ hi hg hs hhalf hL hU hj hcube hb hδ hbudget

/-- Two certified anchors whose intervals overlap cover the union between
their outer endpoints. The index threshold and radius multiplier agree. -/
public theorem IndexOn.join {J : ℕ} {s a b c d : ℝ} (h₁ : IndexOn J s a b) (h₂ : IndexOn J s c d)
    (hcb : c ≤ b) : IndexOn J s a d := by
  intro n hn ho hc hu hg hL hU hzero hi
  by_cases h : Real.log n ≤ b
  · exact h₁ n hn ho hc hu hg hL h hi
  · exact h₂ n hn ho hc hu hg (hcb.trans (le_of_not_ge h)) hU hi

/-- Restrict a local anchor certificate to a closed subinterval. -/
public theorem IndexOn.restrict {J : ℕ} {s a b c d : ℝ} (h : IndexOn J s a b) (ha : a ≤ c)
    (hb : d ≤ b) : IndexOn J s c d := by
  intro n hn ho hc hu hg hL hU hzero hi
  exact h n hn ho hc hu hg (ha.trans hL) (hU.trans hb) hi

end PseudoPrime.PrimeTestBounds.MillerRabin
