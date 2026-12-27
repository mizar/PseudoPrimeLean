/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianK131Witness
public import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianK131TailPartition
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterCriterion
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterNonuniformLog8
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterUniformTo663

import all PseudoPrime.PrimeTestBounds.MillerRabin.GaussianK131EulerTail

/-! # K131 witnesses for logarithms from 8000 through 42410 -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Under GRH an odd uniform Korselt triple with logarithm in [8000, 42410]
has a prime rejecting base at the squared affine tail radius. -/
theorem uniform_k131_tail_affine_witness {n : ℕ} (hn : 1 < n) (ho : Odd n)
    (hu : UniformKorseltTriple n) (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis)
    (hL : Real.log n ∈ Set.Icc (8000 : ℝ) 42410) :
    HasRejectingPrime n (gaussianK131TailScale (Real.log n) ^ 2) := by
  obtain ⟨lo, hi, a, b, r, c, hmem, ha, hr, hp, hl, hupp, hc, hgap⟩ :=
    k131_tail_partition_enclosure hL
  refine
    k131_tail_witness_of_box hn ho hu hGRH ⟨hL.1, by linarith only [hL.2]⟩ ?_ ha hr hp hl hupp hc
      (fun hy hroot hlog ↦ k131_rounded_tail_cap_sound hy ha.le hr hroot hlog) hgap
  simp only [Rat.cast_sub, Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat, Rat.cast_natCast,
    gaussianK131TailScale]
  exact ⟨by linarith only [hmem.1], by linarith only [hmem.2]⟩

/-- Under GRH an odd uniform Korselt triple with logarithm in [8000, 42410]
has a prime rejecting base within the old Gaussian envelope. -/
theorem uniform_k131_tail_witness {n : ℕ} (hn : 1 < n) (ho : Odd n) (hu : UniformKorseltTriple n)
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis)
    (hL : Real.log n ∈ Set.Icc (8000 : ℝ) 42410) :
    HasRejectingPrime n
      (max 2
        (max ((1 / 4 : ℝ) * Real.log n ^ 2)
          ((9090 / 33659 : ℝ) * Real.log n ^ 2 -
            8 * Real.log n * Real.exp (-(Real.log n / 1000000) ^ 2)))) := by
  exact
    (uniform_k131_tail_affine_witness hn ho hu hGRH hL).mono
      ((k131_tail_scale_sq_le hL.1).trans ((le_max_right _ _).trans (le_max_right _ _)))

/-- Under GRH, the compressed prefix and both K131 ranges provide a uniform
Korselt witness through log 42410. Only the witness above that range is supplied separately. -/
theorem uniform_gaussian_to_k131_cutoff {n : ℕ} (hn : 1 < n) (ho : Odd n)
    (hu : UniformKorseltTriple n) (hL : 663 ≤ Real.log n)
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis)
    (htail :
      UniformKorseltTriple n →
        42410 < Real.log n → HasRejectingPrime n (gaussianWitnessCutoff (Real.log n))) :
    HasRejectingPrime n (gaussianWitnessCutoff (Real.log n)) := by
  apply uniform_gaussian_witness_of_cutoff hn ho hu hL hGRH
  · exact fun h ha hb ↦ uniform_k131_gaussian_witness hn ho h hGRH ⟨ha, hb⟩
  · intro h hlo
    by_cases hhi : Real.log n ≤ 42410
    · exact (uniform_k131_tail_witness hn ho h hGRH ⟨hlo, hhi⟩).mono (gaussian_old_cutoff_le hlo)
    · exact htail h (lt_of_not_ge hhi)

/-- A nonnegative affine witness radius below 0.519486 L gives coefficient 0.269866. -/
private theorem affine_radius_sq_le_269866 {y L : ℝ} (hy : 0 ≤ y) (h : y ≤ 519486 / 1000000 * L) :
    y ^ 2 ≤ (134933 / 500000) * L ^ 2 := by
  have hs := pow_le_pow_left₀ hy h 2
  rw [mul_pow] at hs
  exact hs.trans (mul_le_mul_of_nonneg_right (by norm_num only) (sq_nonneg L))

/-- Throughout the K131 bridge the retained affine correction gives coefficient 0.269866. -/
theorem k131_bridge_sq_le_269866 {L : ℝ} (hL : L ∈ Set.Icc (9055 / 4 : ℝ) 8000) :
    gaussianBridgeScale L ^ 2 ≤ (134933 / 500000) * L ^ 2 := by
  unfold gaussianBridgeScale
  apply affine_radius_sq_le_269866
  · linarith only [hL.1]
  · linarith only [hL.2]

/-- Up to log n = 42410 the raw K131 tail radius certifies coefficient 0.269866. -/
theorem k131_tail_sq_le_269866 {L : ℝ} (hL : L ∈ Set.Icc (8000 : ℝ) 42410) :
    gaussianK131TailScale L ^ 2 ≤ (134933 / 500000) * L ^ 2 := by
  unfold gaussianK131TailScale
  apply affine_radius_sq_le_269866
  · linarith only [hL.1]
  · linarith only [hL.2]

/-- The Gaussian cutoff divided by L² is increasing above 663.
Its endpoint at 9055/4 lies below 0.269866 by the tangent bound for exp. -/
private theorem gaussian_prefix_le_269866 {L : ℝ} (hL : 663 ≤ L) (hu : L ≤ 9055 / 4) :
    gaussianWitnessCutoff L ≤ 134933 / 500000 * L ^ 2 := by
  let U : ℝ := 9055 / 4
  have he := Real.add_one_le_exp (-(U / 11000) ^ 2)
  have hmono :=
    gaussianCutoff_ratio_mono (Set.mem_Ici.mpr hL)
      (Set.mem_Ici.mpr (by norm_num only [U] : 663 ≤ U)) hu
  apply (div_le_iff₀ (sq_pos_of_pos (by linarith only [hL] : 0 < L))).mp
  apply hmono.trans
  change gaussianWitnessCutoff U / U ^ 2 ≤ 134933 / 500000
  rw [gaussianCutoff_eq_quadratic (by norm_num only [U] : 663 ≤ U)]
  apply (div_le_iff₀ (by norm_num only [U] : 0 < U ^ 2)).mpr
  dsimp only [U] at he ⊢
  linarith only [he]

/-- Under GRH every odd composite with log n ≤ 42410 has a rejecting prime
at most max(2, 0.269866 (log n)²). The affine K131 bounds cover the two upper ranges. -/
theorem witness_269866_to42410 {n : ℕ} (hn : 1 < n) (ho : Odd n) (hc : ¬n.Prime)
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hU : Real.log n ≤ 42410) :
    HasRejectingPrime n (max 2 (134933 / 500000 * Real.log n ^ 2)) := by
  have hcut :
    max 2 ((1 / 4 : ℝ) * Real.log n ^ 2) ≤ max 2 ((134933 / 500000 : ℝ) * Real.log n ^ 2) :=
    max_le_max_left _ (mul_le_mul_of_nonneg_right (by norm_num only) (sq_nonneg _))
  by_cases hukt : UniformKorseltTriple n
  swap
  · exact (quarter_nonuniform_witness hn ho hc hukt hGRH).mono hcut
  by_cases hlow : Real.log n ≤ 663
  · exact (quarter_ukt_witness_to663 hn ho hc hukt hGRH hlow).mono hcut
  have hL := le_of_not_ge hlow
  by_cases hpre : Real.log n ≤ 9055 / 4
  · have hw :=
      uniform_gaussian_to_k131_cutoff hn ho hukt hL hGRH (fun _ hh => (not_lt_of_ge hU hh).elim)
    exact hw.mono ((gaussian_prefix_le_269866 hL hpre).trans (le_max_right _ _))
  by_cases hmid : Real.log n ≤ 8000
  · have hm := And.intro (le_of_not_ge hpre) hmid
    exact
      (uniform_k131_gaussian_witness hn ho hukt hGRH hm).mono
        ((k131_bridge_sq_le_269866 hm).trans (le_max_right _ _))
  have ht := And.intro (le_of_not_ge hmid) hU
  exact
    (uniform_k131_tail_affine_witness hn ho hukt hGRH ht).mono
      ((k131_tail_sq_le_269866 ht).trans (le_max_right _ _))

/-- Under GRH the coefficient 0.269866 supplies a rejecting prime for every
odd composite with logarithm at most 42411. -/
theorem witness_269866_to42411 {n : ℕ} (hn : 1 < n) (ho : Odd n) (hc : ¬n.Prime)
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hU : Real.log n ≤ 42411) :
    HasRejectingPrime n (max 2 (134933 / 500000 * Real.log n ^ 2)) := by
  by_cases h : Real.log n ≤ 42410
  · exact witness_269866_to42410 hn ho hc hGRH h
  by_cases hu : UniformKorseltTriple n
  · have hL : Real.log n ∈ Set.Icc (42410 : ℝ) 42411 := ⟨(lt_of_not_ge h).le, hU⟩
    apply (k131_extension_witness hn ho hu hGRH hL).mono
    apply le_trans _ (le_max_right _ _)
    unfold gaussianK131TailScale
    exact affine_radius_sq_le_269866 (by linarith only [hL.1]) (by linarith only [hU])
  exact
    (quarter_nonuniform_witness hn ho hc hu hGRH).mono
      (max_le_max_left _ (mul_le_mul_of_nonneg_right (by norm_num only) (sq_nonneg _)))

end PseudoPrime.PrimeTestBounds.MillerRabin
