/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.LowZero100FastArithmetic
import all PseudoPrime.Analysis.ScaledHornerTicks

/-! # Shared exact amplitude checks for low-zero endpoints -/

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Read the common rounded amplitude at an index from 1 through 128. -/
@[expose]
public def endpointAmplitude (n : ℕ) : ℚ :=
  let i := (n - 1) % 16
  let value : ℚ :=
    match (n - 1) / 16 with
    | 0 =>
      (#[1000000000000000, 707106781186842, 577350269189609, 500000000000197, 447213595499949,
            408248290463830, 377964473009263, 353553390593403, 333333333333334, 316227766016828,
            301511344577791, 288675134594788, 277350098112672, 267261241912450, 258198889747176,
            250000000000088] :
          Array ℚ)[i]!
    | 1 =>
      (#[242535625036345, 235702260395518, 229415733870601, 223606797750070, 218217890236020,
            213200716355636, 208514414057074, 204124145232009, 200000000000005, 196116135138217,
            192450089729890, 188982236504620, 185695338177087, 182574185835049, 179605302026768,
            176776695296692] :
          Array ℚ)[i]!
    | 2 =>
      (#[174077655955720, 171498585142504, 169030850945729, 166666666666665, 164398987305362,
            162221421130784, 160128153805124, 158113883008483, 156173761888621, 154303349962111,
            152498570332639, 150755672288894, 149071198500006, 147441956154896, 145864991497893,
            144337567297456] :
          Array ℚ)[i]!
    | 3 =>
      (#[142857142857180, 141421356237309, 140028008402817, 138675049056323, 137360563948684,
            136082763487960, 134839972492667, 133630620956219, 132453235706533, 131306432859737,
            130188910980858, 129099444873577, 128036879932912, 127000127000185, 125988157669765,
            125000000000035] :
          Array ℚ)[i]!
    | 4 =>
      (#[124034734589239, 123091490979354, 122169444356355, 121267812518164, 120385853085775,
            119522860933453, 118678165819398, 117851130197756, 117041147196148, 116247638743823,
            115470053837935, 114707866935288, 113960576459668, 113227703414480, 112508790092596,
            111803398875027] :
          Array ℚ)[i]!
    | 5 =>
      (#[111111111111128, 110431526074855, 109764259989714, 109108945118006, 108465228909333,
            107832773203458, 107211253483804, 106600358177806, 105999788000638, 105409255338951,
            104828483672225, 104257207028530, 103695169473051, 103142124625866, 102597835208537,
            102062072616000] :
          Array ℚ)[i]!
    | 6 =>
      (#[101534616513373, 101015254455246, 100503781525947, 99999999999993, 99503719021007,
            99014754297675, 98532927816450, 98058067569101, 97590007294874, 97128586235724,
            96673648904605, 96225044864937, 95782628522111, 95346258924575, 94915799575258,
            94491118252303] :
          Array ℚ)[i]!
    | 7 =>
      (#[94072086838369, 93658581158181, 93250480824033, 92847669088538, 92450032704233,
            92057461789854, 91669849702838, 91287092917524, 90909090909119, 90535746042522,
            90166963466754, 89802651013382, 89442719100000, 89087080637492, 88735650941633,
            88388347648342] :
          Array ℚ)[i]!
    | _ => 0
  value / 1000000000000000

/-- Combine the shared amplitude with the rounded phase at one summation index. -/
@[expose]
public def endpointAmplitudePower (t : ℚ) (n : ℕ) : ℚ × ℚ :=
  Analysis.rationalComplexMul (endpointAmplitude n, 0)
    (Analysis.rationalHornerPhase16 (10 ^ 15) (-t * endpointCachedLog n) 11)

/-- Sum the powers at an endpoint using the shared amplitudes and the grouped correction. -/
@[expose]
public def endpointAmplitudeFinite (t : ℚ) : ℚ × ℚ :=
  Analysis.rationalComplexAdd (∑ n ∈ Finset.Icc (1 : ℕ) 127, endpointAmplitudePower t n)
    (Analysis.rationalComplexMul (endpointCoefficient t) (endpointAmplitudePower t 128))

/-- Rotate the cached-amplitude finite sum by the rounded phase at the endpoint. -/
@[expose]
public def endpointAmplitudeRotated (t : ℚ) : ℚ × ℚ :=
  Analysis.rationalComplexMul (Analysis.rationalHornerPhase16 (10 ^ 15) (endpointPreciseTheta t) 11)
    (endpointAmplitudeFinite t)

/-- For indices in [1, 17), signed tick evaluation verifies the stored amplitude. -/
private theorem amplitudeBlock0 :
    ∀ n ∈ Finset.Ico 1 17,
      endpointAmplitude n =
        (Analysis.rationalHornerRealExp16 (10 ^ 15) (-(1 / 2 : ℚ) * endpointCachedLog n) 6).1 := by
  simp only [← Analysis.tick_real_exp_eq (by decide : 0 < 10 ^ 15)]
  decide +kernel

/-- For indices in [17, 33), signed tick evaluation verifies the stored amplitude. -/
private theorem amplitudeBlock1 :
    ∀ n ∈ Finset.Ico 17 33,
      endpointAmplitude n =
        (Analysis.rationalHornerRealExp16 (10 ^ 15) (-(1 / 2 : ℚ) * endpointCachedLog n) 6).1 := by
  simp only [← Analysis.tick_real_exp_eq (by decide : 0 < 10 ^ 15)]
  decide +kernel

/-- For indices in [33, 49), signed tick evaluation verifies the stored amplitude. -/
private theorem amplitudeBlock2 :
    ∀ n ∈ Finset.Ico 33 49,
      endpointAmplitude n =
        (Analysis.rationalHornerRealExp16 (10 ^ 15) (-(1 / 2 : ℚ) * endpointCachedLog n) 6).1 := by
  simp only [← Analysis.tick_real_exp_eq (by decide : 0 < 10 ^ 15)]
  decide +kernel

/-- For indices in [49, 65), signed tick evaluation verifies the stored amplitude. -/
private theorem amplitudeBlock3 :
    ∀ n ∈ Finset.Ico 49 65,
      endpointAmplitude n =
        (Analysis.rationalHornerRealExp16 (10 ^ 15) (-(1 / 2 : ℚ) * endpointCachedLog n) 6).1 := by
  simp only [← Analysis.tick_real_exp_eq (by decide : 0 < 10 ^ 15)]
  decide +kernel

/-- For indices in [65, 81), signed tick evaluation verifies the stored amplitude. -/
private theorem amplitudeBlock4 :
    ∀ n ∈ Finset.Ico 65 81,
      endpointAmplitude n =
        (Analysis.rationalHornerRealExp16 (10 ^ 15) (-(1 / 2 : ℚ) * endpointCachedLog n) 6).1 := by
  simp only [← Analysis.tick_real_exp_eq (by decide : 0 < 10 ^ 15)]
  decide +kernel

/-- For indices in [81, 97), signed tick evaluation verifies the stored amplitude. -/
private theorem amplitudeBlock5 :
    ∀ n ∈ Finset.Ico 81 97,
      endpointAmplitude n =
        (Analysis.rationalHornerRealExp16 (10 ^ 15) (-(1 / 2 : ℚ) * endpointCachedLog n) 6).1 := by
  simp only [← Analysis.tick_real_exp_eq (by decide : 0 < 10 ^ 15)]
  decide +kernel

/-- For indices in [97, 113), signed tick evaluation verifies the stored amplitude. -/
private theorem amplitudeBlock6 :
    ∀ n ∈ Finset.Ico 97 113,
      endpointAmplitude n =
        (Analysis.rationalHornerRealExp16 (10 ^ 15) (-(1 / 2 : ℚ) * endpointCachedLog n) 6).1 := by
  simp only [← Analysis.tick_real_exp_eq (by decide : 0 < 10 ^ 15)]
  decide +kernel

/-- For indices in [113, 129), signed tick evaluation verifies the stored amplitude. -/
private theorem amplitudeBlock7 :
    ∀ n ∈ Finset.Ico 113 129,
      endpointAmplitude n =
        (Analysis.rationalHornerRealExp16 (10 ^ 15) (-(1 / 2 : ℚ) * endpointCachedLog n) 6).1 := by
  simp only [← Analysis.tick_real_exp_eq (by decide : 0 < 10 ^ 15)]
  decide +kernel

private theorem amplitude_real_eq {n : ℕ} (hlo : 1 ≤ n) (hhi : n < 129) :
    endpointAmplitude n =
      (Analysis.rationalHornerRealExp16 (10 ^ 15) (-(1 / 2 : ℚ) * endpointCachedLog n) 6).1 := by
  by_cases h0 : n < 17
  · exact amplitudeBlock0 n (Finset.mem_Ico.mpr ⟨hlo, h0⟩)
  by_cases h1 : n < 33
  · exact amplitudeBlock1 n (Finset.mem_Ico.mpr ⟨Nat.le_of_not_gt h0, h1⟩)
  by_cases h2 : n < 49
  · exact amplitudeBlock2 n (Finset.mem_Ico.mpr ⟨Nat.le_of_not_gt h1, h2⟩)
  by_cases h3 : n < 65
  · exact amplitudeBlock3 n (Finset.mem_Ico.mpr ⟨Nat.le_of_not_gt h2, h3⟩)
  by_cases h4 : n < 81
  · exact amplitudeBlock4 n (Finset.mem_Ico.mpr ⟨Nat.le_of_not_gt h3, h4⟩)
  by_cases h5 : n < 97
  · exact amplitudeBlock5 n (Finset.mem_Ico.mpr ⟨Nat.le_of_not_gt h4, h5⟩)
  by_cases h6 : n < 113
  · exact amplitudeBlock6 n (Finset.mem_Ico.mpr ⟨Nat.le_of_not_gt h5, h6⟩)
  exact amplitudeBlock7 n (Finset.mem_Ico.mpr ⟨Nat.le_of_not_gt h6, hhi⟩)

private theorem amplitude_power_eq (t : ℚ) {n : ℕ} (hlo : 1 ≤ n) (hhi : n < 129) :
    endpointAmplitudePower t n = endpointFastPower t (endpointCachedLog n) := by
  have hpair :
    (endpointAmplitude n, 0) =
      Analysis.rationalHornerRealExp16 (10 ^ 15) (-(1 / 2 : ℚ) * endpointCachedLog n) 6 :=
    Prod.ext (amplitude_real_eq hlo hhi) (Analysis.rational_horner_real_imag_zero _ _ _).symm
  rw [endpointAmplitudePower, endpointFastPower, hpair]

private theorem amplitude_finite_eq (t : ℚ) : endpointAmplitudeFinite t = endpointFastFinite t := by
  rw [endpointAmplitudeFinite, endpointFastFinite,
    amplitude_power_eq t (n := 128) (by decide) (by decide)]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro n hn
  obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hn
  exact amplitude_power_eq t hlo (hhi.trans_lt (by decide))

/-- The cached rotation equals the original rounded rotation for every rational endpoint.
The 128 cached values are checked against the exact Horner evaluator. -/
public theorem endpoint_amplitude_rotated_eq (t : ℚ) :
    endpointAmplitudeRotated t = endpointFastRotated t := by
  rw [endpointAmplitudeRotated, endpointFastRotated, amplitude_finite_eq]

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
