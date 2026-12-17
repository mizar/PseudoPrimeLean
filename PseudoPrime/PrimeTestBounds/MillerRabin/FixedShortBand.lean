/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMassCover
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortReflection
import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianPairCharacterData

/-! # Excluding uniform triples by a single zero band -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- At log height L and prime cutoff X, a compact even test f with a finite
prime-power comparison bounding its three zero contributions by A. The
support, decay and truncation witnesses do not depend on the pair levels. -/
@[expose]
def BandTest (f : ℝ → ℝ) (L X A : ℝ) : Prop :=
  Function.Even f ∧
    Continuous f ∧
    HasCompactSupport f ∧
    ∃ (R K : ℝ) (N : ℕ),
      (∀ x, R < |x| → f x = 0) ∧
        (∀ m : ℕ, N ≤ m → f (Real.log m) = 0) ∧
        0 ≤ K ∧
        (∀ t, ‖splineAngularFourier f t‖ ≤ K / (1 / 4 + t ^ 2)) ∧
        2 * L * f 0 + 3 * compactEvenGamma f - signedPairMass f X N ≤ A

/-- A main test with nonnegative spectrum excludes central multiplicity
when its total zero mass is less than its Fourier value at zero. -/
private theorem center_weight_zero {q : ℕ} [NeZero q] (hq : 2 ≤ q) {χ : DirichletCharacter ℂ q}
    (hRH : AnalyticNumberTheory.GRH.DirichletRiemannHypothesis χ) (hp : χ.IsPrimitive) (hne : χ ≠ 1)
    {f : ℝ → ℝ} {K : ℝ} (he : Function.Even f)
    (hf : ∀ t, ‖splineAngularFourier f t‖ ≤ K / (1 / 4 + t ^ 2))
    (hpos : ∀ t, 0 ≤ (splineAngularFourier f t).re)
    (hlt : (splineDirichletMellinZeros χ f).re < (splineAngularFourier f 0).re)
    (ρ : AnalyticNumberTheory.DirichletL.CompletedZero χ) (hz : (ρ : ℂ).im = 0) :
    analyticOrderNatAt χ.completedLFunction (ρ : ℂ) = 0 := by
  rw [spline_dirichlet_zero_fourier hRH hp (inv_ne_one.mpr hne) he, Complex.ofReal_re] at hlt
  have ht :=
    (summable_zero_fourier hq hRH hp hne hf).le_tsum ρ
      (fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (hpos _))
  rw [hz] at ht
  by_contra hn
  have hm : 1 ≤ (analyticOrderNatAt χ.completedLFunction (ρ : ℂ) : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  exact (not_lt_of_ge (le_mul_of_one_le_left (hpos 0) hm)) (ht.trans_lt hlt)

/-- A noncentral zero of positive multiplicity contributes at both heights.
The sum of these two nonnegative Fourier values cannot exceed the entire
zero mass. This excludes gaps in the numerical band comparison. -/
private theorem reflected_pair_le {q : ℕ} [NeZero q] (hq : 2 ≤ q) {χ : DirichletCharacter ℂ q}
    (hRH : AnalyticNumberTheory.GRH.DirichletRiemannHypothesis χ) (hp : χ.IsPrimitive) (hne : χ ≠ 1)
    (hi : χ⁻¹ = χ) {f : ℝ → ℝ} {K : ℝ} (he : Function.Even f)
    (hf : ∀ t, ‖splineAngularFourier f t‖ ≤ K / (1 / 4 + t ^ 2))
    (hpos : ∀ t, 0 ≤ (splineAngularFourier f t).re)
    (ρ : AnalyticNumberTheory.DirichletL.CompletedZero χ) (hz : (ρ : ℂ).im ≠ 0)
    (hm : analyticOrderNatAt χ.completedLFunction (ρ : ℂ) ≠ 0) :
    (splineAngularFourier f (ρ : ℂ).im).re + (splineAngularFourier f (-(ρ : ℂ).im)).re ≤
      (splineDirichletMellinZeros χ f).re := by
  classical
  let σ : AnalyticNumberTheory.DirichletL.CompletedZero χ :=
    ⟨1 - (ρ : ℂ), by rw [hp.completedLFunction_one_sub, hi, ρ.property, mul_zero]⟩
  have hs : (σ : ℂ).im = -(ρ : ℂ).im := by
    change (1 - (ρ : ℂ)).im = _
    rw [Complex.sub_im, Complex.one_im, zero_sub]
  have hd : ρ ≠ σ := by
    intro h
    have ht := congrArg (fun z : ℂ ↦ z.im) (congrArg Subtype.val h)
    exact hz (by linarith only [ht, hs])
  have hw :
    analyticOrderNatAt χ.completedLFunction (σ : ℂ) =
      analyticOrderNatAt χ.completedLFunction (ρ : ℂ) :=
    reflected_order hp hne hi _
  have ht :=
    (summable_zero_fourier hq hRH hp hne hf).sum_le_tsum {ρ, σ}
      (fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (hpos _))
  rw [Finset.sum_pair hd, hs, hw] at ht
  have hn : 1 ≤ (analyticOrderNatAt χ.completedLFunction (ρ : ℂ) : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm
  rw [spline_dirichlet_zero_fourier hRH hp (inv_ne_one.mpr hne) he, Complex.ofReal_re]
  exact
    (add_le_add (le_mul_of_one_le_left (hpos _) hn) (le_mul_of_one_le_left (hpos _) hn)).trans ht

/-- The floor test rules out every even count between the two signed bounds.
Divide each inequality by two before taking integer floors. -/
private theorem no_even_count {A B : ℝ} (h : ⌊A / 2⌋ + ⌊B / 2⌋ < 0) (k : ℤ) (ha : -A ≤ 2 * k)
    (hb : 2 * (k : ℝ) ≤ B) : False := by
  have hl : -k ≤ ⌊A / 2⌋ :=
    Int.le_floor.mpr
      (by
        rw [Int.cast_neg]; linarith only [ha])
  have hu : k ≤ ⌊B / 2⌋ := Int.le_floor.mpr (by linarith only [hb])
  exact (not_lt_of_ge ((neg_add_cancel k) ▸ add_le_add hl hu)) h

/-- For a uniform triple, a main test excludes central zeros and two signed
tests bracket a common count wherever the pair contribution fits the main bound.
If their caps exclude
every even integer, the three reflected character sums contradict all-pass. -/
theorem uniform_witness_of_band {n : ℕ} (hn : 1 < n) (ho : Odd n) (hu : UniformKorseltTriple n)
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) {X A B C : ℝ} {u f g : ℝ → ℝ}
    (hmain : BandTest u (Real.log n) X C) (hf : BandTest f (Real.log n) X A)
    (hg : BandTest g (Real.log n) X B) (hpos : ∀ t, 0 ≤ (splineAngularFourier u t).re)
    (hc : C < (splineAngularFourier u 0).re) (count : ℝ → ℕ)
    (h :
      ∀ t : ℝ,
        t ≠ 0 →
          (splineAngularFourier u t).re + (splineAngularFourier u (-t)).re ≤ C →
          -(splineAngularFourier f t).re ≤ count |t| ∧
            (count |t| : ℝ) ≤ (splineAngularFourier g t).re)
    (hfloor : ⌊A / 2⌋ + ⌊B / 2⌋ < 0) : HasRejectingPrime n X := by
  classical
  by_contra hno
  have hpass (l : ℕ) (hl : l.Prime) (hlx : (l : ℝ) ≤ X) :
    PrimeTest.StrongMillerRabinPass n (l : ZMod n) :=
    Classical.byContradiction fun hf ↦ hno ⟨l, hl, hlx, hf⟩
  refine
    uniform_with_factors hn ho hu (P := False) fun {p q r} _ _ _ _ _ _ _ _ _ _ hprod hp hq hr ↦ ?_
  obtain ⟨hpq, hpr, hqr, ha, hb, hd, _⟩ := pair_data_of_uniform_pass hn ho hu hprod hp hq hr X hpass
  have bound {v : ℝ → ℝ} {D : ℝ} (hv : BandTest v (Real.log n) X D) :
    pairZeroMass hp hq hr v ≤ D := by
    obtain ⟨he, hv, hs, _, _, _, hR, ht, hK, hF, hD⟩ := hv
    exact (pairZeroMass_le hn ho hu hprod hp hq hr hGRH he hv hs hR ht hK hF hpass).trans hD
  have hm := bound hmain
  have hl := bound hf
  have hh := bound hg
  unfold pairZeroMass at hm hl hh
  obtain ⟨heu, _, _, _, _, _, _, _, _, hU, _⟩ := hmain
  obtain ⟨hef, _, _, _, _, _, _, _, _, hF, _⟩ := hf
  obtain ⟨heg, _, _, _, _, _, _, _, _, hG, _⟩ := hg
  have pos {d : ℕ} [NeZero d] {χ : DirichletCharacter ℂ d}
    (hχ : χ.IsPrimitive ∧ χ ≠ 1 ∧ χ⁻¹ = χ ∧ χ.Even) : 0 ≤ (splineDirichletMellinZeros χ u).re := by
    rw [spline_dirichlet_zero_fourier (hGRH d χ hχ.1) hχ.1 (inv_ne_one.mpr hχ.2.1) heu,
      Complex.ofReal_re]
    exact tsum_nonneg fun _ ↦ mul_nonneg (Nat.cast_nonneg _) (hpos _)
  have pair {d : ℕ} [NeZero d] (hd : 2 ≤ d) {χ : DirichletCharacter ℂ d}
    (hχ : χ.IsPrimitive ∧ χ ≠ 1 ∧ χ⁻¹ = χ ∧ χ.Even)
    (ht : (splineDirichletMellinZeros χ u).re ≤ C) :=
    even_zero_bracket hd (hGRH d χ hχ.1) hχ.1 hχ.2.1 hχ.2.2.1
      (center_weight_zero hd (hGRH d χ hχ.1) hχ.1 hχ.2.1 heu hU hpos (ht.trans_lt hc)) hef heg hF hG
      count fun ρ hz hw ↦
      h _ hz
        ((reflected_pair_le hd (hGRH d χ hχ.1) hχ.1 hχ.2.1 hχ.2.2.1 heu hU hpos ρ hz hw).trans ht)
  obtain ⟨i, ia, ib⟩ := pair hpq ha (by linarith only [hm, pos hb, pos hd])
  obtain ⟨j, ja, jb⟩ := pair hpr hb (by linarith only [hm, pos ha, pos hd])
  obtain ⟨k, ka, kb⟩ := pair hqr hd (by linarith only [hm, pos ha, pos hb])
  apply no_even_count hfloor (i + j + k)
  · simp only [Int.cast_add]
    linarith only [hl, ia, ja, ka]
  simp only [Int.cast_add]
  linarith only [hh, ib, jb, kb]

/-- For the corrected cutoff, two endpoint checks at the same initial prime
cutoff suffice for every height in a cell. The sign at zero selects which
endpoint controls the affine conductor term. Increasing the cutoff only
improves the signed arithmetic lower bound. -/
theorem BandTest.cell {f : ℝ → ℝ} {a b L X A : ℝ} (ha : 0 < a) (hl : a ≤ L) (hu : L ≤ b)
    (hx : X ≤ fixedShortCutoff a) (hleft : BandTest f a X A) (hright : BandTest f b X A) :
    BandTest f L (fixedShortCutoff L) A := by
  have hcut := hx.trans (fixedShortCutoff_mono ha (ha.trans_le hl) hl)
  have aux {t : ℝ} (ht : BandTest f t X A) (hc : L * f 0 ≤ t * f 0) :
    BandTest f L (fixedShortCutoff L) A := by
    obtain ⟨he, hv, hs, R, K, N, hR, hN, hK, hF, hA⟩ := ht
    refine ⟨he, hv, hs, R, K, N, hR, hN, hK, hF, ?_⟩
    linarith only [hA, hc, signedPairMass_mono f N hcut]
  rcases le_total 0 (f 0) with h | h
  · exact aux hright (mul_le_mul_of_nonneg_right hu h)
  exact aux hleft (mul_le_mul_of_nonpos_right hl h)

/-- Apply the single-band comparison on a closed FixedShort cell. The two
endpoint checks per test allow both signs of the auxiliary functions at zero.
The main cap removes both the center and every excluded gap in the band. -/
theorem fixedShort_band_cell {n : ℕ} (hn : 1 < n) (ho : Odd n) (hu : UniformKorseltTriple n)
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) {a b X A B C : ℝ} {u f g : ℝ → ℝ}
    (ha : 0 < a) (hl : a ≤ Real.log n) (hr : Real.log n ≤ b) (hx : X ≤ fixedShortCutoff a)
    (hm : BandTest u a X C ∧ BandTest u b X C) (hf : BandTest f a X A ∧ BandTest f b X A)
    (hg : BandTest g a X B ∧ BandTest g b X B) (hpos : ∀ t, 0 ≤ (splineAngularFourier u t).re)
    (hc : C < (splineAngularFourier u 0).re) (count : ℝ → ℕ)
    (h :
      ∀ t : ℝ,
        t ≠ 0 →
          (splineAngularFourier u t).re + (splineAngularFourier u (-t)).re ≤ C →
          -(splineAngularFourier f t).re ≤ count |t| ∧
            (count |t| : ℝ) ≤ (splineAngularFourier g t).re)
    (hfloor : ⌊A / 2⌋ + ⌊B / 2⌋ < 0) : HasRejectingPrime n (fixedShortCutoff (Real.log n)) := by
  exact
    uniform_witness_of_band hn ho hu hGRH (BandTest.cell ha hl hr hx hm.1 hm.2)
      (BandTest.cell ha hl hr hx hf.1 hf.2) (BandTest.cell ha hl hr hx hg.1 hg.2) hpos hc count h
      hfloor

end PseudoPrime.PrimeTestBounds.MillerRabin
