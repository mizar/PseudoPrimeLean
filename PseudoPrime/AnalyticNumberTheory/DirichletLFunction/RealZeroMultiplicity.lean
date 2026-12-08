/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.DirichletLFunction.ZeroCounting
import PseudoPrime.AnalyticNumberTheory.DirichletLFunction.CompletedZeroPole
import PseudoPrime.AnalyticNumberTheory.DirichletLFunction.LogDerivChangeLevel
import PseudoPrime.AnalyticNumberTheory.DirichletLFunction.RealPairedEuler
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.MainIntegral

/-! # Zeros at small height near one for primitive characters -/

namespace PseudoPrime.AnalyticNumberTheory.DirichletLFunction

/-- At the shift `1 + a / log T` with `0 < a ≤ 1`, regularize the zeta
logarithmic derivative by its pole. For sufficiently large `T` the
remainder is bounded by the absolute Euler–Mascheroni constant plus one. -/
private theorem zeta_shift_budget_eventually {a : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1) :
    ∀ᶠ T : ℕ in Filter.atTop,
      let σ := (1 : ℝ) + a / Real.log T
      1 < σ ∧ σ ≤ 2 ∧
        -(logDeriv riemannZeta (σ : ℂ)).re ≤
          a⁻¹ * Real.log T + |Real.eulerMascheroniConstant| + 1 := by
  let σ : ℕ → ℝ := fun T ↦ 1 + a / Real.log T
  have hlog := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hη := ((tendsto_inv_atTop_zero : Filter.Tendsto (fun t : ℝ ↦ t⁻¹)
    Filter.atTop (nhds 0)).comp hlog).const_mul a
  have hto : Filter.Tendsto σ Filter.atTop (nhds 1) := by
    simpa only [σ, div_eq_mul_inv, Function.comp_apply, add_zero, mul_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).add hη
  have hwithin : ∀ᶠ T : ℕ in Filter.atTop, σ T ∈ Set.Ioi 1 :=
    (hlog.eventually_gt_atTop 0).mono fun T hT ↦
      lt_add_of_pos_right 1 (div_pos ha hT)
  have hto' := tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within σ hto hwithin
  have hζ := (RiemannZeta.tendsto_logDeriv_zeta_add_inv_sub_one.comp hto').eventually
    (eventually_gt_nhds (sub_lt_self Real.eulerMascheroniConstant (zero_lt_one' ℝ)))
  filter_upwards [hζ, hwithin, hlog.eventually_ge_atTop 1] with T hz hσ hT
  have hlogpos : 0 < Real.log T := zero_lt_one.trans_le hT
  have hσ₂ : σ T ≤ 2 := by
    have hη₁ : a / Real.log T ≤ 1 :=
      (div_le_iff₀ hlogpos).mpr ((ha₁.trans hT).trans_eq (one_mul _).symm)
    change 1 + a / Real.log T ≤ 2
    linarith only [hη₁]
  have hi : (σ T - 1)⁻¹ = a⁻¹ * Real.log T := by
    dsimp only [σ]
    rw [add_sub_cancel_left, inv_div, div_eq_mul_inv, mul_comm]
  change Real.eulerMascheroniConstant - 1 <
    (logDeriv riemannZeta ((σ T : ℝ) : ℂ)).re + (σ T - 1)⁻¹ at hz
  rw [hi] at hz
  exact ⟨hσ, hσ₂, by linarith only [hz, neg_abs_le Real.eulerMascheroniConstant]⟩

/-- A zero in the box of width and half-height `b / L` at one contributes
at least `k L` at `1 + a / L` when `k (a+b) (a²+b²) ≤ a²`.
The real-part gap is at least `a / L`, which controls the imaginary part
in the denominator of the real reciprocal. -/
private theorem close_zero_kernel_lower {L a b k : ℝ} {ρ : ℂ}
    (hL : 0 < L) (hx : ρ.re < 1) (ha : 0 < a) (hb : 0 ≤ b) (hk : 0 ≤ k)
    (hclose : 1 - b / L ≤ ρ.re) (hy : |ρ.im| ≤ b / L)
    (hscale : k * (a + b) * (a ^ 2 + b ^ 2) ≤ a ^ 2) :
    k * L ≤ (1 / (((1 + a / L : ℝ) : ℂ) - ρ)).re := by
  let d := 1 + a / L - ρ.re
  have hd₀ : 0 < d := sub_pos.mpr (hx.trans (lt_add_of_pos_right 1 (div_pos ha hL)))
  have hdlo : a / L ≤ d := by
    dsimp only [d]
    linarith only [hx]
  have hdhi : d ≤ (a + b) / L := by
    dsimp only [d]
    rw [add_div]
    linarith only [hclose]
  have hab : a * |ρ.im| ≤ b * d :=
    (mul_le_mul_of_nonneg_left hy ha.le).trans (by
      rw [show a * (b / L) = b * (a / L) by ring]
      exact mul_le_mul_of_nonneg_left hdlo hb)
  have hsq := pow_le_pow_left₀ (mul_nonneg ha.le (abs_nonneg ρ.im)) hab 2
  rw [mul_pow, mul_pow, sq_abs] at hsq
  have hnorm : a ^ 2 * (d ^ 2 + ρ.im ^ 2) ≤ (a ^ 2 + b ^ 2) * d ^ 2 := by
    nlinarith only [hsq]
  have hprod : k * L * d ≤ k * (a + b) := by
    calc
      _ ≤ k * L * ((a + b) / L) := mul_le_mul_of_nonneg_left hdhi (mul_nonneg hk hL.le)
      _ = k * (((a + b) / L) * L) := by ring
      _ = _ := by rw [div_mul_cancel₀ _ hL.ne']
  have hmain : a ^ 2 * ((k * L) * (d ^ 2 + ρ.im ^ 2)) ≤ a ^ 2 * d := by
    calc
      _ = (k * L) * (a ^ 2 * (d ^ 2 + ρ.im ^ 2)) := by ring
      _ ≤ (k * L) * ((a ^ 2 + b ^ 2) * d ^ 2) :=
        mul_le_mul_of_nonneg_left hnorm (mul_nonneg hk hL.le)
      _ = ((k * L * d) * (a ^ 2 + b ^ 2)) * d := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_right hprod (add_nonneg (sq_nonneg _) (sq_nonneg _))).trans hscale)
        hd₀.le
  have hd : 0 < d ^ 2 + ρ.im ^ 2 := add_pos_of_pos_of_nonneg (sq_pos_of_pos hd₀) (sq_nonneg _)
  have hker : (1 / (((1 + a / L : ℝ) : ℂ) - ρ)).re = d / (d ^ 2 + ρ.im ^ 2) := by
    rw [one_div, Complex.inv_re, Complex.normSq_apply, Complex.sub_re, Complex.ofReal_re,
      Complex.sub_im, Complex.ofReal_im, zero_sub, neg_mul_neg]
    change d / (d * d + ρ.im * ρ.im) = d / _
    rw [pow_two, pow_two]
  rw [hker]
  exact (le_div_iff₀ hd).mpr (le_of_mul_le_mul_left hmain (sq_pos_of_pos ha))

/-- A zero contributes its real reciprocal kernel to the ordinary finite
zero-sum bound. The kernel is nonnegative to the right of one, so
its analytic multiplicity can be weakened to one. -/
private theorem ordinary_zero_kernel_le {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    {χ : DirichletCharacter ℂ q} (hp : χ.IsPrimitive) (hn : χ ≠ 1)
    {s ρ : ℂ} (hs : 1 < s.re) (hs₂ : s.re ≤ 2) (hρ : χ.completedLFunction ρ = 0) :
    (1 / (s - ρ)).re ≤
      (logDeriv χ.LFunction s).re + (Real.log q + 4 + 109 * (Real.log 4 + 1)) +
        54 * (Real.log (2 * |s.im| + 2) + 1) := by
  have h := ordinary_zero_poles_le hq hp hn (inv_ne_one.mpr hn) hs hs₂ {ρ}
    (fun z hz ↦ (Finset.mem_singleton.mp hz).symm ▸ hρ)
  rw [Finset.sum_singleton] at h
  have horder : (1 : ℝ) ≤ (analyticOrderNatAt χ.completedLFunction ρ : ℝ) := by
    exact_mod_cast (completed_zero_orderNat_pos χ hn hρ)
  have hnonneg : 0 ≤ (1 / (s - ρ)).re := by
    rw [one_div, Complex.inv_re, Complex.sub_re]
    exact div_nonneg (sub_nonneg.mpr ((completedLFunction_zero_re_lt_one hn hρ).le.trans hs.le))
      (Complex.normSq_nonneg _)
  exact (le_mul_of_one_le_left hnonneg horder).trans h

/-- Uniformly over primitive nonprincipal characters of modulus at most `T`,
a finite set of zeros in the box of width and half-height `1 / (16 log T)`
at one has total analytic
multiplicity at most one for sufficiently large `T`. The paired Euler sum
bounds the ordinary logarithmic derivative by a single zeta pole. -/
private theorem eventually_near_one_mass_le_one :
    ∀ᶠ T : ℕ in Filter.atTop, ∀ q : ℕ, ∀ [NeZero q], 2 ≤ q → q ≤ T →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → χ ≠ 1 → ∀ S : Finset ℂ,
        (∀ ρ ∈ S, χ.completedLFunction ρ = 0 ∧ |ρ.im| ≤ (1 / 16) / Real.log T ∧
          1 - (1 / 16) / Real.log T ≤ ρ.re) →
        (∑ ρ ∈ S, analyticOrderNatAt χ.completedLFunction ρ) ≤ 1 := by
  let B := 4 + 109 * (Real.log 4 + 1) + 54 * (Real.log 2 + 1) + |Real.eulerMascheroniConstant| + 1
  have hlog := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [zeta_shift_budget_eventually (a := 1 / 4) (by norm_num only) (by norm_num only),
    hlog.eventually_gt_atTop B,
    hlog.eventually_ge_atTop 1] with T hζ hbig hT
  intro q _ hq hqT χ hp hn S hS
  let L := Real.log T
  let σ := 1 + (1 / 4 : ℝ) / L
  have hL : 0 < L := zero_lt_one.trans_le hT
  have hχ := neg_real_logDeriv_pair_nonneg χ hζ.1
  rw [DirichletCharacter.LFunction_modOne_eq] at hχ
  have hup := ordinary_zero_poles_le hq hp hn (inv_ne_one.mpr hn)
    (show 1 < (σ : ℂ).re by rw [Complex.ofReal_re]; exact hζ.1)
    (show (σ : ℂ).re ≤ 2 by rw [Complex.ofReal_re]; exact hζ.2.1)
    S (fun ρ hρ ↦ (hS ρ hρ).1)
  simp only [Complex.ofReal_im, abs_zero, mul_zero, zero_add] at hup
  have hqlog : Real.log q ≤ L :=
    Real.log_le_log (Nat.cast_pos.mpr (zero_lt_two.trans_le hq)) (Nat.cast_le.mpr hqT)
  have hz := hζ.2.2
  have hbudget :
      (∑ ρ ∈ S, (analyticOrderNatAt χ.completedLFunction ρ : ℝ) * (1 / ((σ : ℂ) - ρ)).re) ≤
        5 * L + B := by
    change -(logDeriv riemannZeta (σ : ℂ)).re ≤
      (1 / 4 : ℝ)⁻¹ * L + |Real.eulerMascheroniConstant| + 1 at hz
    rw [show (1 / 4 : ℝ)⁻¹ = 4 by norm_num only [one_div, inv_inv]] at hz
    dsimp only [B]
    linarith only [hup, hχ, hz, hqlog]
  have hlower :
      (∑ ρ ∈ S, (analyticOrderNatAt χ.completedLFunction ρ : ℝ)) * (3 * L) ≤
        ∑ ρ ∈ S, (analyticOrderNatAt χ.completedLFunction ρ : ℝ) * (1 / ((σ : ℂ) - ρ)).re := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun ρ hρ ↦
      mul_le_mul_of_nonneg_left
        (close_zero_kernel_lower (k := 3) (a := 1 / 4) (b := 1 / 16) hL
          (completedLFunction_zero_re_lt_one hn (hS ρ hρ).1)
          (by norm_num only) (by norm_num only) (by norm_num only)
          (hS ρ hρ).2.2 (hS ρ hρ).2.1 (by norm_num only)) (Nat.cast_nonneg _)
  by_contra h
  have htwo : (2 : ℝ) ≤ (∑ ρ ∈ S, (analyticOrderNatAt χ.completedLFunction ρ : ℝ)) := by
    rw [← Nat.cast_sum]
    exact_mod_cast (Nat.succ_le_of_lt (lt_of_not_ge h))
  have hm := (mul_le_mul_of_nonneg_right htwo (mul_nonneg (by norm_num only) hL.le)).trans
    (hlower.trans hbudget)
  change B < L at hbig
  linarith only [hm, hbig]

/-- A completed zero in the rectangle with real endpoints `σ` and one and
ordinate endpoints `-H` and `H` is precisely a zero with these bounds. -/
public theorem completed_zero_box_iff {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hn : χ ≠ 1) {ρ : ℂ} {σ H : ℝ} (hσ : σ ≤ 1) (hH : 0 ≤ H) :
    ρ ∈ completedZerosInRectangle χ hn ⟨σ, -H⟩ ⟨1, H⟩ ↔
      χ.completedLFunction ρ = 0 ∧ |ρ.im| ≤ H ∧ σ ≤ ρ.re ∧ ρ.re ≤ 1 := by
  rw [mem_completedZerosInRectangle_iff, completedRectangleBox, Rectangle.rectangleClosedBox,
    Complex.mem_reProdIm]
  change ((ρ.re ∈ Set.uIcc σ 1 ∧ ρ.im ∈ Set.uIcc (-H) H) ∧ χ.completedLFunction ρ = 0) ↔ _
  simp only [Set.uIcc_of_le hσ,
    Set.uIcc_of_le (neg_le_self hH), Set.mem_Icc, abs_le]
  exact ⟨fun h ↦ ⟨h.2, h.1.2, h.1.1⟩, fun h ↦ ⟨⟨h.2.2, h.2.1⟩, h.1⟩⟩

/-- For sufficiently large `T`, each primitive nonprincipal character of
modulus at most `T` has at most one occurrence in the box
`1 - 1 / (16 log T) ≤ Re ρ ≤ 1`, `|Im ρ| ≤ H ≤ 1 / (16 log T)`.
Occurrences retain analytic multiplicity. -/
public theorem eventually_near_one_card_le_one :
    ∀ᶠ T : ℕ in Filter.atTop, ∀ q : ℕ, ∀ [NeZero q], 2 ≤ q → q ≤ T →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → ∀ hn : χ ≠ 1,
        ∀ H : ℝ, 0 ≤ H → H ≤ (1 / 16) / Real.log T →
          (completedZeroMultiplicityOccurrences χ hn
            ⟨1 - (1 / 16) / Real.log T, -H⟩ ⟨1, H⟩).card ≤ 1 := by
  have hlog := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_near_one_mass_le_one, hlog.eventually_ge_atTop 0] with T hmass hT
  intro q _ hq hqT χ hp hn H hH hH'
  let σ := 1 - (1 / 16 : ℝ) / Real.log T
  have hσ : σ ≤ 1 := sub_le_self _ (div_nonneg (by norm_num only) hT)
  have hcount : completedMultiplicityCount χ hn ⟨σ, -H⟩ ⟨1, H⟩ ≤ 1 := by
    unfold completedMultiplicityCount
    have h := hmass q hq hqT χ hp hn (completedZerosInRectangle χ hn ⟨σ, -H⟩ ⟨1, H⟩) ?_
    · exact_mod_cast h
    intro ρ hρ
    obtain ⟨hz, him, hlo, _⟩ := (completed_zero_box_iff hn hσ hH).mp hρ
    exact ⟨hz, him.trans hH', hlo⟩
  rw [completedMultiplicityCount_eq_card] at hcount
  exact_mod_cast hcount

/-- For sufficiently large `T`, each primitive nonprincipal character of
modulus at most `T` has at most one completed real zero occurrence in
`[1 - 1 / (16 log T), 1]`, counting analytic multiplicity. -/
public theorem eventually_real_slice_card_le_one :
    ∀ᶠ T : ℕ in Filter.atTop, ∀ q : ℕ, ∀ [NeZero q], 2 ≤ q → q ≤ T →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → ∀ hn : χ ≠ 1,
        (completedZeroMultiplicityOccurrences χ hn ((1 - (1 / 16) / Real.log T : ℝ) : ℂ) 1).card ≤
          1 := by
  have hlog := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_near_one_card_le_one, hlog.eventually_ge_atTop 0] with T hmass hT
  intro q _ hq hqT χ hp hn
  let σ := 1 - (1 / 16 : ℝ) / Real.log T
  have h := hmass q hq hqT χ hp hn 0 le_rfl (div_nonneg (by norm_num only) hT)
  have hl : (⟨σ, -0⟩ : ℂ) = (σ : ℂ) := Complex.ext (Complex.ofReal_re _).symm
    (neg_zero.trans (Complex.ofReal_im _).symm)
  have hr : (⟨1, 0⟩ : ℂ) = 1 := Complex.ext Complex.one_re.symm Complex.one_im.symm
  rw [hl, hr] at h
  exact h

/-- The real logarithmic derivative at the original level is at most its
value after induction plus the logarithm of the level quotient. -/
private theorem lower_logDeriv_of_lift {q n : ℕ} [NeZero q] [NeZero n] (hqn : q ∣ n)
    (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re) :
    (logDeriv χ.LFunction s).re - (logDeriv (χ.changeLevel hqn).LFunction s).re ≤
      Real.log (n / q : ℕ) := by
  have h := Complex.re_le_norm
    (logDeriv χ.LFunction s - logDeriv (χ.changeLevel hqn).LFunction s)
  rw [Complex.sub_re, norm_sub_rev] at h
  exact h.trans (norm_logDeriv_changeLevel_sub_le hqn χ hs)

/-- At a real point in `(1, 2]), the negative real logarithmic derivative
of a nonprincipal character is bounded by the logarithm of its level and
the absolute Hadamard-center and gamma-factor errors. The conductor term
and the correction from induction add to the logarithm of the level. -/
public theorem neg_real_logDeriv_le_log_level {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hne : χ ≠ 1) {σ : ℝ} (hσ : 1 < σ) (h₂ : σ ≤ 2) :
    -(logDeriv χ.LFunction (σ : ℂ)).re ≤
      Real.log q + 4 + 109 * (Real.log 4 + 1) + 54 * (Real.log 2 + 1) := by
  let d := χ.conductor
  have hd : d ≠ 0 := χ.conductor_ne_zero
  let : NeZero d := ⟨hd⟩
  have hdq : d ∣ q := χ.conductor_dvd_level
  have hp : χ.primitiveCharacter ≠ 1 := by
    intro h
    apply hne
    rw [← DirichletCharacter.changeLevel_primitiveCharacter χ, h, map_one]
  have hd₂ : 2 ≤ d := Nat.succ_le_of_lt (lt_of_le_of_ne (Nat.one_le_iff_ne_zero.mpr hd)
    (fun h ↦ hne (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr h.symm)))
  have hs : 1 < (σ : ℂ).re := by rwa [Complex.ofReal_re]
  have hs₂ : (σ : ℂ).re ≤ 2 := by rwa [Complex.ofReal_re]
  have h0 := ordinary_zero_poles_le hd₂ χ.primitiveCharacter_isPrimitive hp
    (inv_ne_one.mpr hp) hs hs₂ ∅ (fun z hz ↦ (Finset.notMem_empty z hz).elim)
  simp only [Finset.sum_empty, Complex.ofReal_im, abs_zero, mul_zero, zero_add] at h0
  have hu := lower_logDeriv_of_lift hdq χ.primitiveCharacter hs
  rw [DirichletCharacter.changeLevel_primitiveCharacter χ] at hu
  have hqdiv : q / d ≠ 0 := Nat.ne_of_gt (Nat.div_pos
    (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne q)) hdq) (Nat.pos_of_ne_zero hd))
  have hlog : Real.log (q / d : ℕ) + Real.log d = Real.log q := by
    rw [← Real.log_mul (Nat.cast_ne_zero.mpr hqdiv) (Nat.cast_ne_zero.mpr hd), ← Nat.cast_mul,
      Nat.div_mul_cancel hdq]
  change 0 ≤ (logDeriv χ.primitiveCharacter.LFunction (σ : ℂ)).re +
    (Real.log d + 4 + 109 * (Real.log 4 + 1)) + 54 * (Real.log 2 + 1) at h0
  linarith only [h0, hu, hlog]

/-- Induce two distinct primitive characters to their product level. If the
second is quadratic, a principal product would force the induced characters
to agree, hence their conductors and their primitive characters to agree. -/
private theorem common_product_ne_one {q r : ℕ} [NeZero q] [NeZero r]
    {χ : DirichletCharacter ℂ q} {ψ : DirichletCharacter ℂ r} (hχ : χ.IsPrimitive)
    (hψ : ψ.IsPrimitive) (hquad : ψ.IsQuadratic)
    (hne : (⟨q, χ⟩ : Σ n : ℕ, DirichletCharacter ℂ n) ≠ ⟨r, ψ⟩) :
    χ.changeLevel (dvd_mul_right q r) * ψ.changeLevel (dvd_mul_left r q) ≠ 1 := by
  intro h
  let A := χ.changeLevel (dvd_mul_right q r)
  let B := ψ.changeLevel (dvd_mul_left r q)
  have hB : B ^ 2 = 1 := by
    rw [show B = ψ.changeLevel (dvd_mul_left r q) from rfl, ← map_pow, hquad.sq_eq_one, map_one]
  have he : A = B := by
    calc
      A = A * (B * B) := by rw [← pow_two, hB, mul_one]
      _ = B := by rw [← mul_assoc, (show A * B = 1 from h), one_mul]
  have hlevel := congrArg DirichletCharacter.conductor he
  change (χ.changeLevel (dvd_mul_right q r)).conductor =
    (ψ.changeLevel (dvd_mul_left r q)).conductor at hlevel
  rw [DirichletCharacter.conductor_changeLevel, DirichletCharacter.conductor_changeLevel,
    (DirichletCharacter.isPrimitive_def χ).mp hχ,
    (DirichletCharacter.isPrimitive_def ψ).mp hψ] at hlevel
  subst r
  exact hne (congrArg (Sigma.mk q) (DirichletCharacter.changeLevel_injective _ he))

/-- For two distinct primitive characters, one quadratic, bound the sum of
their real logarithmic derivatives at a real point in `(1, 2]).
Lift to the product level, apply the four-factor Euler inequality, and
use the nonprincipal bound for the product character. -/
public theorem real_logDeriv_distinct_pair_le {q r : ℕ} [NeZero q] [NeZero r]
    {χ : DirichletCharacter ℂ q} {ψ : DirichletCharacter ℂ r} (hχ : χ.IsPrimitive)
    (hψ : ψ.IsPrimitive) (hquad : ψ.IsQuadratic)
    (hne : (⟨q, χ⟩ : Σ n : ℕ, DirichletCharacter ℂ n) ≠ ⟨r, ψ⟩)
    {σ : ℝ} (hσ : 1 < σ) (h₂ : σ ≤ 2) :
    (logDeriv χ.LFunction (σ : ℂ)).re + (logDeriv ψ.LFunction (σ : ℂ)).re ≤
      -(logDeriv riemannZeta (σ : ℂ)).re +
        2 * (Real.log q + Real.log r) + 4 + 109 * (Real.log 4 + 1) + 54 * (Real.log 2 + 1) := by
  let A := χ.changeLevel (dvd_mul_right q r)
  let B := ψ.changeLevel (dvd_mul_left r q)
  have hB : B.IsQuadratic := MulChar.isQuadratic_iff_sq_eq_one.mpr (by
    rw [show B = ψ.changeLevel (dvd_mul_left r q) from rfl, ← map_pow, hquad.sq_eq_one, map_one])
  have hreal (m : ℕ) : (B m).im = 0 := by
    rcases hB (m : ZMod (q * r)) with h | h | h
    · rw [h, Complex.zero_im]
    · rw [h, Complex.one_im]
    · rw [h, Complex.neg_im, Complex.one_im, neg_zero]
  have h4 := neg_real_logDeriv_four_nonneg A B hreal hσ
  have h3 := neg_real_logDeriv_le_log_level (A * B)
    (common_product_ne_one hχ hψ hquad hne) hσ h₂
  rw [Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr (NeZero.ne q))
    (Nat.cast_ne_zero.mpr (NeZero.ne r))] at h3
  have hs : 1 < (σ : ℂ).re := by rwa [Complex.ofReal_re]
  have hq := lower_logDeriv_of_lift (dvd_mul_right q r) χ hs
  have hr := lower_logDeriv_of_lift (dvd_mul_left r q) ψ hs
  rw [Nat.mul_div_cancel_left r (Nat.pos_of_ne_zero (NeZero.ne q))] at hq
  rw [Nat.mul_div_cancel q (Nat.pos_of_ne_zero (NeZero.ne r))] at hr
  change _ - (logDeriv A.LFunction (σ : ℂ)).re ≤ _ at hq
  change _ - (logDeriv B.LFunction (σ : ℂ)).re ≤ _ at hr
  linarith only [h4, h3, hq, hr]


/-- For sufficiently large `T`, two distinct primitive nonprincipal characters
with moduli at most `T`, one quadratic, cannot both have a zero in the
box of width and half-height `1 / (64 log T)` at one. Each zero contributes at least `12 log T`,
and the common-level Euler comparison bounds their total by `22 log T + O(1)`. -/
public theorem eventually_distinct_near_one :
    ∀ᶠ T : ℕ in Filter.atTop, ∀ q r : ℕ, ∀ [NeZero q] [NeZero r],
      2 ≤ q → q ≤ T → 2 ≤ r → r ≤ T →
      ∀ (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r),
        χ.IsPrimitive → ψ.IsPrimitive → ψ.IsQuadratic → χ ≠ 1 → ψ ≠ 1 →
        (⟨q, χ⟩ : Σ n : ℕ, DirichletCharacter ℂ n) ≠ ⟨r, ψ⟩ →
        ∀ ρ τ : ℂ,
          (χ.completedLFunction ρ = 0 ∧ |ρ.im| ≤ (1 / 64) / Real.log T ∧
            1 - (1 / 64) / Real.log T ≤ ρ.re) →
          (ψ.completedLFunction τ = 0 ∧ |τ.im| ≤ (1 / 64) / Real.log T ∧
            1 - (1 / 64) / Real.log T ≤ τ.re) →
          False := by
  let C := 4 + 109 * (Real.log 4 + 1) + 54 * (Real.log 2 + 1)
  let K := 3 * C + |Real.eulerMascheroniConstant| + 1
  have hlog := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [zeta_shift_budget_eventually (a := 1 / 16) (by norm_num only) (by norm_num only),
    hlog.eventually_gt_atTop K, hlog.eventually_ge_atTop 1] with T hζ hbig hT
  intro q r _ _ hq hqT hr hrT χ ψ hχ hψ hquad hnχ hnψ hne ρ τ ⟨hρ, hiρ, hnearρ⟩ ⟨hτ, hiτ, hnearτ⟩
  let L := Real.log T
  let σ := 1 + (1 / 16 : ℝ) / L
  have hL : 0 < L := zero_lt_one.trans_le hT
  have hs : 1 < (σ : ℂ).re := by rw [Complex.ofReal_re]; exact hζ.1
  have hs₂ : (σ : ℂ).re ≤ 2 := by rw [Complex.ofReal_re]; exact hζ.2.1
  have hoχ := ordinary_zero_kernel_le hq hχ hnχ hs hs₂ hρ
  have hoψ := ordinary_zero_kernel_le hr hψ hnψ hs hs₂ hτ
  simp only [Complex.ofReal_im, abs_zero, mul_zero, zero_add] at hoχ hoψ
  have hpair := real_logDeriv_distinct_pair_le hχ hψ hquad hne
    (show 1 < σ from hζ.1) (show σ ≤ 2 from hζ.2.1)
  have hpρ := close_zero_kernel_lower (k := 12) (a := 1 / 16) (b := 1 / 64) hL
    (completedLFunction_zero_re_lt_one hnχ hρ)
    (by norm_num only) (by norm_num only) (by norm_num only) hnearρ hiρ (by norm_num only)
  have hpτ := close_zero_kernel_lower (k := 12) (a := 1 / 16) (b := 1 / 64) hL
    (completedLFunction_zero_re_lt_one hnψ hτ)
    (by norm_num only) (by norm_num only) (by norm_num only) hnearτ hiτ (by norm_num only)
  have hqlog : Real.log q ≤ L :=
    Real.log_le_log (Nat.cast_pos.mpr (zero_lt_two.trans_le hq)) (Nat.cast_le.mpr hqT)
  have hrlog : Real.log r ≤ L :=
    Real.log_le_log (Nat.cast_pos.mpr (zero_lt_two.trans_le hr)) (Nat.cast_le.mpr hrT)
  have hz := hζ.2.2
  change -(logDeriv riemannZeta (σ : ℂ)).re ≤
    (1 / 16 : ℝ)⁻¹ * L + |Real.eulerMascheroniConstant| + 1 at hz
  rw [show (1 / 16 : ℝ)⁻¹ = 16 by norm_num only [one_div, inv_inv]] at hz
  have hcontr : 24 * L ≤ 22 * L + K := by
    dsimp only [K, C]
    linarith only [hoχ, hoψ, hpair, hpρ, hpτ, hqlog, hrlog, hz]
  change K < L at hbig
  linarith only [hcontr, hbig, hL]

/-- On the real axis, the negative real logarithmic derivatives of zeta,
a character, and its square with weights `3, 4, 1` have nonnegative sum.
For a character value of norm at most one, the polynomial in its real and
imaginary parts dominates twice the square of one plus its real part. -/
private theorem neg_real_logDeriv_three_four_one {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {σ : ℝ} (hσ : 1 < σ) :
    0 ≤ -3 * (logDeriv riemannZeta (σ : ℂ)).re - 4 * (logDeriv χ.LFunction (σ : ℂ)).re -
      (logDeriv (χ ^ 2).LFunction (σ : ℂ)).re := by
  let a : ℕ → ℝ := fun m ↦ ArithmeticFunction.vonMangoldt m / (m : ℝ) ^ σ
  let b (φ : DirichletCharacter ℂ q) : ℕ → ℝ :=
    fun m ↦ (φ m).re * ArithmeticFunction.vonMangoldt m / (m : ℝ) ^ σ
  have ha : Summable a := Arithmetic.summable_vonMangoldt_div_rpow hσ
  have hb (φ : DirichletCharacter ℂ q) : Summable (b φ) := summable_real_twistedMangoldt φ hσ
  have hEuler : 0 ≤ ∑' m, (3 * a m + 4 * b χ m + b (χ ^ 2) m) := by
    apply tsum_nonneg
    intro m
    have hnorm : Complex.normSq (χ m) ≤ 1 := by
      rw [Complex.normSq_eq_norm_sq]
      nlinarith only [χ.norm_le_one m, norm_nonneg (χ m)]
    rw [Complex.normSq_apply] at hnorm
    have hpoly : 0 ≤ 3 + 4 * (χ m).re + ((χ ^ 2) m).re := by
      rw [pow_two, MulChar.mul_apply, Complex.mul_re]
      nlinarith only [hnorm, sq_nonneg ((χ m).re + 1)]
    have heq : 3 * a m + 4 * b χ m + b (χ ^ 2) m =
        (3 + 4 * (χ m).re + ((χ ^ 2) m).re) * a m := by
      dsimp only [a, b]
      ring
    rw [heq]
    exact mul_nonneg hpoly
      (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  rw [← DirichletCharacter.LFunction_modOne_eq (χ := 1), re_logDeriv_eq_signed_Mangoldt_tsum _ hσ,
    re_logDeriv_eq_signed_Mangoldt_tsum χ hσ, re_logDeriv_eq_signed_Mangoldt_tsum (χ ^ 2) hσ]
  simp only [MulChar.one_apply (isUnit_of_subsingleton (_ : ZMod 1)), Complex.one_re, one_mul,
    neg_mul, neg_neg, mul_neg, sub_neg_eq_add]
  rw [← tsum_mul_left, ← tsum_mul_left, ← (ha.mul_left 3).tsum_add ((hb χ).mul_left 4),
    ← ((ha.mul_left 3).add ((hb χ).mul_left 4)).tsum_add (hb (χ ^ 2))]
  exact hEuler

/-- At sufficiently large cutoff `T`, a primitive nonprincipal character of
modulus at most `T` with a completed zero in the box of width and
half-height `1 / (256 log T)` at one is quadratic. If its square were nonprincipal,
the `3, 4, 1` Euler comparison and the nonprincipal logarithmic-derivative
bound would contradict the zero's pole contribution. -/
public theorem eventually_near_zero_is_quadratic :
    ∀ᶠ T : ℕ in Filter.atTop, ∀ q : ℕ, ∀ [NeZero q], 2 ≤ q → q ≤ T →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → χ ≠ 1 → ∀ ρ : ℂ,
        χ.completedLFunction ρ = 0 → |ρ.im| ≤ (1 / 256) / Real.log T →
          1 - (1 / 256) / Real.log T ≤ ρ.re →
          χ.IsQuadratic := by
  let C := 4 + 109 * (Real.log 4 + 1) + 54 * (Real.log 2 + 1)
  let K := 5 * C + 3 * (|Real.eulerMascheroniConstant| + 1)
  have hlog := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [zeta_shift_budget_eventually (a := 1 / 32) (by norm_num only) (by norm_num only),
    hlog.eventually_gt_atTop K, hlog.eventually_ge_atTop 1] with T hζ hbig hT
  intro q _ hq hqT χ hp hn ρ hρ him hclose
  by_contra hquad
  let L := Real.log T
  let σ := 1 + (1 / 32 : ℝ) / L
  have hL : 0 < L := zero_lt_one.trans_le hT
  have hs : 1 < (σ : ℂ).re := by rw [Complex.ofReal_re]; exact hζ.1
  have hs₂ : (σ : ℂ).re ≤ 2 := by rw [Complex.ofReal_re]; exact hζ.2.1
  have ho := ordinary_zero_kernel_le hq hp hn hs hs₂ hρ
  simp only [Complex.ofReal_im, abs_zero, mul_zero, zero_add] at ho
  have h2 := neg_real_logDeriv_le_log_level (χ ^ 2)
    (MulChar.isQuadratic_iff_sq_eq_one.not.mp hquad) (show 1 < σ from hζ.1)
    (show σ ≤ 2 from hζ.2.1)
  have h3 := neg_real_logDeriv_three_four_one χ (show 1 < σ from hζ.1)
  have hlo := close_zero_kernel_lower (k := 28) (a := 1 / 32) (b := 1 / 256) hL
    (completedLFunction_zero_re_lt_one hn hρ)
    (by norm_num only) (by norm_num only) (by norm_num only) hclose him (by norm_num only)
  have hqlog : Real.log q ≤ L :=
    Real.log_le_log (Nat.cast_pos.mpr (zero_lt_two.trans_le hq)) (Nat.cast_le.mpr hqT)
  have hz := hζ.2.2
  change -(logDeriv riemannZeta (σ : ℂ)).re ≤
    (1 / 32 : ℝ)⁻¹ * L + |Real.eulerMascheroniConstant| + 1 at hz
  rw [show (1 / 32 : ℝ)⁻¹ = 32 by norm_num only [one_div, inv_inv]] at hz
  have hcontr : 112 * L ≤ 101 * L + K := by
    dsimp only [K, C]
    linarith only [ho, h2, h3, hlo, hqlog, hz]
  change K < L at hbig
  linarith only [hcontr, hbig, hL]


/-- For sufficiently large `T`, two distinct primitive nonprincipal characters
with moduli at most `T`, one quadratic, cannot both have a real completed zero
in `[1 - 1 / (64 log T), 1]`. Each zero contributes at least `12 log T`,
and the common-level Euler comparison bounds their total by `22 log T + O(1)`. -/
public theorem eventually_distinct_real_zero_free :
    ∀ᶠ T : ℕ in Filter.atTop, ∀ q r : ℕ, ∀ [NeZero q] [NeZero r],
      2 ≤ q → q ≤ T → 2 ≤ r → r ≤ T →
      ∀ (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r),
        χ.IsPrimitive → ψ.IsPrimitive → ψ.IsQuadratic → χ ≠ 1 → ψ ≠ 1 →
        (⟨q, χ⟩ : Σ n : ℕ, DirichletCharacter ℂ n) ≠ ⟨r, ψ⟩ →
        ∀ ρ τ : ℂ,
          (χ.completedLFunction ρ = 0 ∧ ρ.im = 0 ∧ 1 - (1 / 64) / Real.log T ≤ ρ.re) →
          (ψ.completedLFunction τ = 0 ∧ τ.im = 0 ∧ 1 - (1 / 64) / Real.log T ≤ τ.re) →
          False := by
  have hlog := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine (eventually_distinct_near_one.and (hlog.eventually_ge_atTop 0)).mono ?_
  intro T ⟨h, hT⟩ q r _ _ hq hqT hr hrT χ ψ hχ hψ hquad hnχ hnψ hne ρ τ hρ hτ
  have hH : (0 : ℝ) ≤ (1 / 64) / Real.log T := div_nonneg (by norm_num only) hT
  exact h q r hq hqT hr hrT χ ψ hχ hψ hquad hnχ hnψ hne ρ τ
    ⟨hρ.1, by rw [hρ.2.1, abs_zero]; exact hH, hρ.2.2⟩
    ⟨hτ.1, by rw [hτ.2.1, abs_zero]; exact hH, hτ.2.2⟩

/-- At sufficiently large cutoff `T`, a primitive nonprincipal character of
modulus at most `T` with a completed real zero in
`[1 - 1 / (256 log T), 1]` is quadratic. If its square were nonprincipal,
the `3, 4, 1` Euler comparison and the nonprincipal logarithmic-derivative
bound would contradict the zero's pole contribution. -/
public theorem eventually_real_zero_is_quadratic :
    ∀ᶠ T : ℕ in Filter.atTop, ∀ q : ℕ, ∀ [NeZero q], 2 ≤ q → q ≤ T →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → χ ≠ 1 → ∀ ρ : ℂ,
        χ.completedLFunction ρ = 0 → ρ.im = 0 → 1 - (1 / 256) / Real.log T ≤ ρ.re →
          χ.IsQuadratic := by
  have hlog := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine (eventually_near_zero_is_quadratic.and (hlog.eventually_ge_atTop 0)).mono ?_
  intro T ⟨h, hT⟩ q _ hq hqT χ hp hn ρ hρ hi hlo
  exact h q hq hqT χ hp hn ρ hρ (by rw [hi, abs_zero]; exact div_nonneg (by norm_num only) hT) hlo

end PseudoPrime.AnalyticNumberTheory.DirichletLFunction
