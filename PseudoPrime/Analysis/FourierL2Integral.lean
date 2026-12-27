/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! # Plancherel for pointwise transforms of integrable L² functions -/

@[expose] public section

namespace PseudoPrime.Analysis

/-- For an integrable complex function f and a Schwartz function g,
the Fourier transform can be moved between the two factors of the
bilinear integral. Use the symmetry of the real inner product in Fubini.
This computation identifies the distribution of the pointwise transform. -/
private theorem fourier_test_swap {f : ℝ → ℂ} (hf : MeasureTheory.Integrable f)
    (g : SchwartzMap ℝ ℂ) :
    (∫ t, FourierTransform.fourier g t • f t) = ∫ t, g t • FourierTransform.fourier f t := by
  have h :=
    VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ) Real.continuous_fourierChar
      continuous_inner (g.integrable (μ := MeasureTheory.volume)) hf
  rw [flip_innerₗ] at h
  rw [SchwartzMap.fourier_coe]
  exact h

/-- For f in L¹ and L², pairing its L² Fourier transform with any
Schwartz function yields the integral against its pointwise transform.
Apply compatibility with tempered distributions and the swap identity. -/
private theorem fourierLp_test {f : ℝ → ℂ} (hf : MeasureTheory.Integrable f)
    (h₂ : MeasureTheory.MemLp f 2) (g : SchwartzMap ℝ ℂ) :
    (∫ t, g t • (FourierTransform.fourier (h₂.toLp f) : MeasureTheory.Lp (α := ℝ) ℂ 2) t) =
      ∫ t, g t • FourierTransform.fourier f t := by
  have he :=
    congrArg (fun T : TemperedDistribution ℝ ℂ => T g)
      (MeasureTheory.Lp.fourier_toTemperedDistribution_eq (h₂.toLp f))
  simp only [TemperedDistribution.fourier_apply,
    MeasureTheory.Lp.toTemperedDistribution_apply] at he
  rw [← he, ← fourier_test_swap hf]
  exact
    MeasureTheory.integral_congr_ae
      (h₂.coeFn_toLp.mono fun t ht => congrArg (FourierTransform.fourier g t • ·) ht)

/-- The pointwise Fourier integral of integrable f on the real line is
continuous. This implies the local integrability used by test functions. -/
theorem continuous_fourier_integral {f : ℝ → ℂ} (hf : MeasureTheory.Integrable f) :
    Continuous (FourierTransform.fourier f) := by
  exact
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂ hf

/-- If the complex function f is integrable and square integrable on ℝ,
its L² Fourier transform agrees almost everywhere with its pointwise
Fourier integral. Use the equality against compactly supported smooth
functions to transfer Plancherel to the actual integral representative. -/
theorem fourier_toLp_ae {f : ℝ → ℂ} (hf : MeasureTheory.Integrable f)
    (h₂ : MeasureTheory.MemLp f 2) :
    ∀ᵐ t,
      (FourierTransform.fourier (h₂.toLp f) : MeasureTheory.Lp (α := ℝ) ℂ 2) t =
        FourierTransform.fourier f t := by
  apply
    ae_eq_of_integral_contDiff_smul_eq ((MeasureTheory.Lp.memLp _).locallyIntegrable one_le_two)
      (continuous_fourier_integral hf).locallyIntegrable
  intro g hg hc
  have hk : HasCompactSupport (Complex.ofRealCLM ∘ g) := hc.comp_left rfl
  have hu := Complex.ofRealCLM.contDiff.comp hg
  have h := fourierLp_test hf h₂ (hk.toSchwartzMap hu)
  have he : ∀ t, hk.toSchwartzMap hu t = (g t : ℂ) := fun t => rfl
  simpa only [he, Complex.real_smul, smul_eq_mul] using h

/-- For integrable f in L², its pointwise Fourier transform is in L².
Use agreement with the L² representative to infer integrability of
the products in the correlation calculation. -/
theorem memLp_fourier_integral {f : ℝ → ℂ} (hf : MeasureTheory.Integrable f)
    (h₂ : MeasureTheory.MemLp f 2) : MeasureTheory.MemLp (FourierTransform.fourier f) 2 := by
  exact MeasureTheory.MemLp.ae_eq (fourier_toLp_ae hf h₂) (MeasureTheory.Lp.memLp _)

/-- For two L² classes represented by complex functions f and g,
their inner product is the integral of g times the conjugate of f.
Replace both representatives using the two almost everywhere identities.
This also fixes the order of conjugation for the shifted correlation. -/
private theorem inner_eq_of_ae {f g : ℝ → ℂ} {u v : MeasureTheory.Lp (α := ℝ) ℂ 2}
    (hu : ∀ᵐ t, u t = f t) (hv : ∀ᵐ t, v t = g t) :
    inner ℂ u v = ∫ t, g t * starRingEnd ℂ (f t) := by
  rw [MeasureTheory.L2.inner_def]
  apply MeasureTheory.integral_congr_ae
  refine (hu.and hv).mono fun t ht => ?_
  simp only [RCLike.inner_apply, ht.1, ht.2]

/-- For integrable complex functions f and g in L² on ℝ, Plancherel
equates the integral of the product of their Fourier transforms, with
the second one conjugated, to the corresponding product integral.
Use the L² isometry and the pointwise representative on each side.
The transform convention here uses the phase exp(−2πitx). -/
theorem integral_fourier_mul_conj {f g : ℝ → ℂ} (hf : MeasureTheory.Integrable f)
    (hf₂ : MeasureTheory.MemLp f 2) (hg : MeasureTheory.Integrable g)
    (hg₂ : MeasureTheory.MemLp g 2) :
    (∫ t, FourierTransform.fourier f t * starRingEnd ℂ (FourierTransform.fourier g t)) =
      ∫ t, f t * starRingEnd ℂ (g t) := by
  rw [← inner_eq_of_ae (fourier_toLp_ae hg hg₂) (fourier_toLp_ae hf hf₂),
    MeasureTheory.Lp.inner_fourier_eq]
  exact inner_eq_of_ae hg₂.coeFn_toLp hf₂.coeFn_toLp

end PseudoPrime.Analysis
