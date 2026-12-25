/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChirpBias

/-! # Transform blocks computed from packed inputs alone -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- The two inverse-chirp words and eleven real/imaginary input word
pairs in descending Taylor order. The encoding theorem below imposes
the exact length, ordering and contents for a certified block. -/
structure ChirpSource where
  /-- Shifted real part of the common inverse chirp. -/
  cosWord : ℕ
  /-- Shifted imaginary part of the common inverse chirp. -/
  sinWord : ℕ
  /-- Shifted coefficient words of the pre-rotated frequency sums. -/
  terms : List (ℕ × ℕ)

/-- Encode the exact integer coordinates using the two common offsets.
The result is used to relate an executable source to the input hypotheses. -/
def chirpSource (a b : ℕ → Fin 4096 → ℤ) (c d : Fin 4096 → ℤ) : ChirpSource :=
  ⟨Analysis.shiftPack (2 * 2 ^ 80) c, Analysis.shiftPack (2 * 2 ^ 80) d,
    (List.range 11).map fun i ↦
      (Analysis.shiftPack (17 * 2 ^ 80) (a (10 - i)),
        Analysis.shiftPack (17 * 2 ^ 80) (b (10 - i)))⟩

/-- Multiply a coefficient pair by the shared kernel. All four outputs
are computed from two coefficient words and two kernel words. -/
def ChirpSource.layer (p : ChirpSource) (w : ℕ × ℕ) : ChirpLayer :=
  ⟨chirpMulWord w.1 p.cosWord, chirpMulWord w.2 p.sinWord, chirpMulWord w.1 p.sinWord,
    chirpMulWord w.2 p.cosWord⟩

/-- The entire output calculation shares one set of 44 packed products.
Each group uses a strip comparison with an individual fallback. -/
def ChirpSource.check (p : ChirpSource) (G t : ℕ) : Bool :=
  let ps := p.terms.map p.layer
  let u : ChirpWord := ⟨p.cosWord, 2 * 2 ^ 80⟩
  let v : ChirpWord := ⟨p.sinWord, 2 * 2 ^ 80⟩
  (List.range 128).all fun r ↦ chirpGroup ps u v G t r

variable {m : ℕ} {f : Fin m → Fin 4096} {w z : Fin m → ℂ} {a b : ℕ → Fin 4096 → ℤ}
  {c d : Fin 4096 → ℤ}

/-- Each of the eleven computed layers agrees with the corresponding
abstract convolution. Every occurrence uses the same inverse chirp. -/
theorem chirp_source_layers (h : ChirpInputs f w z a b c d) :
    let p := chirpSource a b c d
    p.terms.map p.layer = chirpLayers a b c d 11 := by
  simp only [chirpSource, List.map_map, chirpLayers]
  refine List.map_congr_left fun i _ ↦ ?_
  have hj : 10 - i < 11 := Nat.lt_succ_of_le (Nat.sub_le _ _)
  simp only [Function.comp_apply, ChirpSource.layer, chirpLayer,
    chirp_mul_word_eq (h.realBound _ hj) h.cosBound,
    chirp_mul_word_eq (h.imagBound _ hj) h.sinBound,
    chirp_mul_word_eq (h.realBound _ hj) h.sinBound,
    chirp_mul_word_eq (h.imagBound _ hj) h.cosBound]

/-- Shifting inverse chirp coordinates by 2·2^80 and removing the shift
in the readout recovers each original integer. -/
theorem chirp_kernel_read {x : Fin 4096 → ℤ} (hx : ∀ i, |x i| ≤ 2 * 2 ^ 80) (i : Fin 4096) :
    (ChirpWord.mk (Analysis.shiftPack (2 * 2 ^ 80) x) (2 * 2 ^ 80)).read i.val = x i := by
  have h :=
    shift_pack_read (B := 2 * 2 ^ 80) (x := x)
      (by simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hx) (by decide) i
  simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using h

/-- Checking the source certifies all 128 groups on the specified layers,
without needing any additional hypotheses about products or biases. -/
theorem chirp_source_groups (h : ChirpInputs f w z a b c d) {G t : ℕ}
    (hc : (chirpSource a b c d).check G t = true) (r : ℕ) (hr : r < 128) :
    chirpGroup (chirpLayers a b c d 11) ⟨Analysis.shiftPack (2 * 2 ^ 80) c, 2 * 2 ^ 80⟩
        ⟨Analysis.shiftPack (2 * 2 ^ 80) d, 2 * 2 ^ 80⟩ G t r =
      true := by
  unfold ChirpSource.check at hc
  have he := List.all_eq_true.mp hc r (List.mem_range.mpr hr)
  rw [chirp_source_layers h] at he
  simpa only [chirpSource] using he

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
