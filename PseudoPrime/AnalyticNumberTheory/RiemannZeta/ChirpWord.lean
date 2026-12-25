/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChirpInteger
public import PseudoPrime.Analysis.SignedMesh
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.MeshChirp

/-! # Checking the output digits of packed transforms -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- A signed packed word with one offset for all digits. The natural number
contains at most 4096 digits, each occupying 200 bits. The integer records
the amount to subtract when reading a coefficient or product. -/
structure ChirpWord where
  /-- Packed unsigned digits. -/
  data : ℕ
  /-- Common signed adjustment, subtracted at every position. -/
  bias : ℤ

/-- Read a signed digit by a binary shift and mask, then remove the bias. -/
def ChirpWord.read (p : ChirpWord) (k : ℕ) : ℤ :=
  (((p.data >>> (200 * k)) &&& ((1 <<< 200) - 1) : ℕ) : ℤ) - p.bias

/-- The executable shift and mask implement the exact mesh digit operation. -/
theorem ChirpWord.read_eq (p : ChirpWord) (k : ℕ) :
    p.read k = (Analysis.meshDigit p.data k : ℤ) - p.bias := by
  simp only [read, Analysis.meshDigit, Analysis.meshRadix, Nat.shiftRight_eq_div_pow,
    Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod, mul_one]

/-- Use the common bias for the folded product of two shifted input words.
The encoded product and its bias are shared by all 4096 output checks. -/
def chirpProduct (x y : Fin 4096 → ℤ) : ChirpWord :=
  ⟨Analysis.meshCycle 4096 (Analysis.shiftPack (17 * 2 ^ 80) x) (Analysis.shiftPack (2 * 2 ^ 80) y),
    Analysis.cycleBias (17 * 2 ^ 80) (2 * 2 ^ 80) x y⟩

/-- Each digit of the word encodes the signed product needed in the transform. -/
theorem chirp_product_read (x y : Fin 4096 → ℤ) (k : Fin 4096) :
    (chirpProduct x y).read k.val = chirpDigit x y k := by
  rw [ChirpWord.read_eq]
  unfold chirpProduct chirpDigit
  rfl

/-- Store four packed real products for one Taylor degree. Their offsets
include the cross terms introduced by shifting signed inputs. -/
structure ChirpLayer where
  /-- Real input times real kernel. -/
  ac : ChirpWord
  /-- Imaginary input times imaginary kernel. -/
  bd : ChirpWord
  /-- Real input times imaginary kernel. -/
  ad : ChirpWord
  /-- Imaginary input times real kernel. -/
  bc : ChirpWord

/-- The four words for degree j of a transform with shared kernel c,d. -/
def chirpLayer (a b c d : Fin 4096 → ℤ) : ChirpLayer :=
  ⟨chirpProduct a c, chirpProduct b d, chirpProduct a d, chirpProduct b c⟩

/-- Compute the real numerator of one output at index k using the conjugate
of the kernel entry x+iy. Each component requires two signed digits. -/
def ChirpLayer.read (p : ChirpLayer) (k : ℕ) (x y : ℤ) : ℤ :=
  chirpDot (p.ac.read k - p.bd.read k) (p.ad.read k + p.bc.read k) x y

/-- A layer computed from the true inputs recovers the intended numerator. -/
theorem chirp_layer_read (a b c d : Fin 4096 → ℤ) (k : Fin 4096) :
    (chirpLayer a b c d).read k.val (c k) (d k) = chirpRead a b c d k := by
  simp only [chirpLayer, ChirpLayer.read, chirp_product_read, chirpRead]

/-- The first n layers in descending order from degree ten. Only the case
n = 11 is needed for a full transform; the parameter supports induction. -/
def chirpLayers (a b : ℕ → Fin 4096 → ℤ) (c d : Fin 4096 → ℤ) (n : ℕ) : List ChirpLayer :=
  (List.range n).map fun j ↦ chirpLayer (a (10 - j)) (b (10 - j)) c d

/-- Evaluate a list of packed layers at one centered sample h using kernel
entry x+iy at cyclic index k. The initial accumulator is zero. -/
def chirpFold (ps : List ChirpLayer) (k : ℕ) (h x y : ℤ) : ℤ :=
  ps.foldl (fun acc p ↦ chirpStep (p.read k x y) h acc) 0

/-- For encoded layers, folding in descending order equals the integer
Horner evaluator at the same index. No approximation is made here. -/
theorem chirp_fold_eq (a b : ℕ → Fin 4096 → ℤ) (c d : Fin 4096 → ℤ) (n : ℕ) (k : Fin 4096) (h : ℤ) :
    chirpFold (chirpLayers a b c d n) k.val h (c k) (d k) =
      chirpHorner (fun j ↦ chirpRead (a j) (b j) c d k) h n := by
  unfold chirpFold chirpLayers
  induction n with
  | zero => rw [List.range_zero, List.map_nil, List.foldl_nil, chirpHorner]
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.foldl_append, ih, List.map_cons, List.map_nil,
      List.foldl_cons, List.foldl_nil, chirp_layer_read, chirpHorner]

/-- Test one sample j in natural order by reading its rotated position.
The words u,v store the signed kernel coordinates with their offsets. -/
def chirpWordCheck (ps : List ChirpLayer) (u v : ChirpWord) (t j : ℕ) : Bool :=
  let k := (2048 + j) % 4096
  chirpBelow (chirpFold ps k ((j : ℤ) - 2048) (u.read k) (v.read k)) t

/-- For data with the stated digit identities the executable test implies
the integer bound required by a single sample of a certified block. -/
theorem chirp_word_sound (a b : ℕ → Fin 4096 → ℤ) (c d : Fin 4096 → ℤ) (u v : ChirpWord)
    (hu : ∀ i : Fin 4096, u.read i.val = c i) (hv : ∀ i : Fin 4096, v.read i.val = d i) (t : ℕ)
    (j : Fin 4096) (ht : chirpWordCheck (chirpLayers a b c d 11) u v t j.val = true) :
    chirpBelow (chirpHorner (fun i ↦ chirpRead (a i) (b i) c d (j - 2048)) ((j.val : ℤ) - 2048) 11)
        t =
      true := by
  have he : (2048 + j.val) % 4096 = (j - 2048).val := by
    rw [Fin.val_sub]
    rfl
  simp only [chirpWordCheck, he, hu, hv, chirp_fold_eq] at ht
  exact ht

/-- Extract a consecutive slice of a biased word as a signed linear
encoding. The extraction uses a shift and mask irrespective of sign. -/
def ChirpWord.slice (p : ChirpWord) (start n : ℕ) : ℤ :=
  (((p.data >>> (200 * start)) &&& (Analysis.meshRadix n - 1) : ℕ) : ℤ) -
    p.bias * Analysis.meshOnes n

/-- Slicing the packed output and unbiasing once gives precisely the
signed encoding of the n individual reads at the chosen start. -/
theorem ChirpWord.slice_eq (p : ChirpWord) (start n : ℕ) :
    p.slice start n = Analysis.signedMesh n (fun i ↦ p.read (start + i)) := by
  have h (i : ℕ) :
    p.read (start + i) =
      (Analysis.meshDigit (p.data / Analysis.meshRadix start) i : ℤ) - p.bias := by
    rw [read_eq, Analysis.mesh_digit_shift]
  simp only [h, Analysis.signedMesh, sub_mul, Finset.sum_sub_distrib]
  rw [← Analysis.signedMesh, ← Analysis.signedMesh, Analysis.signed_mesh_digits,
    Analysis.signed_mesh_const]
  simp only [slice, Analysis.meshRadix, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, one_mul,
    Nat.and_two_pow_sub_one_eq_mod]

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
