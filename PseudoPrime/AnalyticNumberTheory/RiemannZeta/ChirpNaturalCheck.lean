/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChirpPairCheck
public import PseudoPrime.Analysis.ChirpParts

/-! # Unsigned differences for chirp projection and Horner evaluation -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Represent u minus the signed field bias b by two natural components.
This works even when the combined real word has a negative bias. -/
def chirpUnbiasParts (u : ℕ) (b : ℤ) : ℕ × ℕ :=
  (Nat.add u (Int.neg b).toNat, b.toNat)

/-- Removing the two nonnegative parts of b gives precisely u − b.
The decomposition of the signed bias cancels the extra fields. -/
private theorem net_unbias (u : ℕ) (b : ℤ) : Analysis.chirpNet (chirpUnbiasParts u b) = ↑u - b := by
  change (↑(u + (-b).toNat) : ℤ) - ↑b.toNat = ↑u - b
  rw [Nat.cast_add]
  linarith only [Int.toNat_sub_toNat_neg b]

/-- Extract n consecutive base-2^200 digits of u starting at s.
Primitive shifts and masks implement both page and single-digit reads. -/
def chirpBitWindow (u s n : ℕ) : ℕ :=
  Nat.land (Nat.shiftRight u (Nat.mul 200 s)) (Analysis.meshRadix n - 1)

/-- Read row j from the appropriate 512-digit page of p and remove the bias
of its 32 fields. The result is the difference used in a weighted projection. -/
def chirpPageParts (p : ChirpWord) (j : ℕ) : ℕ × ℕ :=
  let v := chirpBitWindow p.data (Nat.mul 512 (Nat.div j 16)) 512
  chirpUnbiasParts (chirpBitWindow v (Nat.mul 32 (Nat.mod j 16)) 32)
    (p.bias * (Analysis.meshOnes 32 : ℕ))

/-- Accumulate the two projections of row j as four naturals. Stop when
either list ends and skip zero weights without reading the corresponding page. -/
def chirpProjectParts (j : ℕ) : List (ChirpWord × ChirpWord) → List ℤ → (ℕ × ℕ) × (ℕ × ℕ)
  | p :: ps, w :: ws =>
    let a := chirpProjectParts j ps ws
    if w == 0 then a
    else
      (Analysis.chirpAddParts (Analysis.chirpScaleParts (chirpPageParts p.1 j) w) a.1,
        Analysis.chirpAddParts (Analysis.chirpScaleParts (chirpPageParts p.2 j) w) a.2)
  | _, _ => ((0, 0), (0, 0))

/-- Decode both signed projections after all terms of row j have been added.
The two results feed the original diagonal strip tests. -/
def chirpNaturalProject (j : ℕ) (ps : List (ChirpWord × ChirpWord)) (ws : List ℤ) : ℤ × ℤ :=
  let a := chirpProjectParts j ps ws
  (Analysis.chirpNet a.1, Analysis.chirpNet a.2)

/-- Read digit i of p as an unsigned difference for the individual sample test. -/
def chirpReadParts (p : ChirpWord) (i : ℕ) : ℕ × ℕ :=
  chirpUnbiasParts (chirpBitWindow p.data i 1) p.bias

/-- Represent the dot product of the two i-th digits with the signed pair x, y.
The product is rounded only after adding both terms. -/
def chirpPointParts (p : ChirpWord × ChirpWord) (i : ℕ) (x y : ℤ) : ℕ × ℕ :=
  Analysis.chirpAddParts (Analysis.chirpScaleParts (chirpReadParts p.1 i) x)
    (Analysis.chirpScaleParts (chirpReadParts p.2 i) y)

/-- Evaluate the Horner polynomial for index i and offset h with input weights x, y.
Each step rounds the dot product and the scaled accumulator separately. -/
def chirpNaturalFold (qs : List (ChirpWord × ChirpWord)) (i : ℕ) (h x y : ℤ) : ℤ :=
  Analysis.chirpNet
    (qs.foldl
      (fun acc p =>
        Analysis.chirpAddParts (Analysis.chirpRoundParts (chirpPointParts p i x y) (2 ^ 159))
          (Analysis.chirpRoundParts (Analysis.chirpScaleParts acc h) 1024))
      (0, 0))

/-- Decoding the unsigned row gives the signed page slice for every j.
The shifts coincide and the accumulated bias is subtracted once. -/
private theorem net_page (p : ChirpWord) (j : ℕ) :
    Analysis.chirpNet (chirpPageParts p j) = p.pageSlice j := by
  unfold chirpPageParts
  rw [net_unbias]
  rfl

/-- The single-digit version removes exactly one bias for a digit at any index i. -/
private theorem net_read (p : ChirpWord) (i : ℕ) :
    Analysis.chirpNet (chirpReadParts p i) = p.read i := by
  unfold chirpReadParts
  rw [net_unbias]
  rfl

/-- For every pair of lists, decoding after the fold gives the two reference
projections. Induction covers zero weights and truncation to the shorter list. -/
private theorem natural_project_eq (j : ℕ) (ps : List (ChirpWord × ChirpWord)) (ws : List ℤ) :
    chirpNaturalProject j ps ws = pairProject j ps ws := by
  induction ps generalizing ws with
  | nil => rfl
  | cons p ps ih =>
    cases ws with
    | nil => rfl
    | cons w ws =>
      specialize ih ws
      rw [chirpNaturalProject, chirpProjectParts, pairProject]
      split
      · exact ih
      · rw [← ih]
        simp only [Analysis.net_add, Analysis.net_scale, net_page, chirpNaturalProject]

/-- The unsigned dot product decodes to the signed sum of the two products
with x and y, using the single-digit read identity. -/
private theorem net_point (p : ChirpWord × ChirpWord) (i : ℕ) (x y : ℤ) :
    Analysis.chirpNet (chirpPointParts p i x y) = chirpDot (p.1.read i) (p.2.read i) x y := by
  rw [chirpPointParts, Analysis.net_add, Analysis.net_scale, Analysis.net_scale, net_read, net_read,
    chirpDot, mul_comm x, mul_comm y]

/-- Both rounded terms decode separately to the reference Horner step.
This identity keeps the original two rounding errors and the offset h unchanged. -/
private theorem step_net (p : ChirpWord × ChirpWord) (i : ℕ) (h x y : ℤ) (a : ℕ × ℕ) :
    Analysis.chirpNet
        (Analysis.chirpAddParts (Analysis.chirpRoundParts (chirpPointParts p i x y) (2 ^ 159))
          (Analysis.chirpRoundParts (Analysis.chirpScaleParts a h) 1024)) =
      chirpStep (chirpDot (p.1.read i) (p.2.read i) x y) h (Analysis.chirpNet a) := by
  rw [Analysis.net_add, Analysis.net_round _ (by decide : 0 < (2 : ℕ) ^ 159),
    Analysis.net_round _ (by decide : 0 < (1024 : ℕ)), net_point, Analysis.net_scale, Nat.cast_pow,
    Nat.cast_ofNat]
  rfl

/-- The entire unsigned fold returns the original integer sample.
Induct on the layers while allowing any initial unsigned accumulator. -/
private theorem natural_fold_eq (qs : List (ChirpWord × ChirpWord)) (i : ℕ) (h x y : ℤ) :
    chirpNaturalFold qs i h x y = pairFold qs i h x y := by
  unfold chirpNaturalFold pairFold
  rw [show (0 : ℤ) = Analysis.chirpNet (0, 0) from rfl]
  generalize ((0, 0) : ℕ × ℕ) = a
  induction qs generalizing a with
  | nil => rfl
  | cons p ps ih => rw [List.foldl_cons, List.foldl_cons, ih, step_net]

/-- For row r, check the diagonal strips first, then their individual digits.
Evaluate the Horner polynomial only for samples that fail both projection tests. -/
def chirpNaturalGroup (qs : List (ChirpWord × ChirpWord)) (u v : ChirpWord) (G t r : ℕ) : Bool :=
  let j := (64 + r) % 128
  let a := chirpNaturalProject j qs (chirpWeights G r)
  (chirpStrip (a.1 + a.2) && chirpStrip (a.1 - a.2)) ||
    (List.range 32).all fun i ↦
      chirpDiagonalSlot a i ||
        chirpBelow
          (chirpNaturalFold (qs.map (pairRow j)) i ((↑(32 * r + i) : ℤ) - 2048) ((u.row j).read i)
            ((v.row j).read i))
          t

/-- Check all 128 rows and the original digit bounds for source p at G and t.
Compute projections and individual samples with natural differences in the kernel. -/
def ChirpSource.naturalCheck (p : ChirpSource) (G t : ℕ) : Bool :=
  let ps := p.terms.map p.layer
  let u : ChirpWord := ⟨p.cosWord, 2 * 2 ^ 80⟩
  let v : ChirpWord := ⟨p.sinWord, 2 * 2 ^ 80⟩
  let qs := ps.map ChirpLayer.reducePair
  ps.all ChirpLayer.pairSafe && (List.range 128).all fun r ↦ chirpNaturalGroup qs u v G t r

/-- Replacing both projections and the fallback by their unsigned evaluations
preserves the complete row test, including the individual digit comparisons. -/
private theorem natural_group_eq (ps : List (ChirpWord × ChirpWord)) (u v : ChirpWord) (G t r : ℕ) :
    chirpNaturalGroup ps u v G t r = pairGroup ps u v G t r := by
  simp only [chirpNaturalGroup, pairGroup, natural_project_eq, natural_fold_eq]

/-- For every source and both parameters the unsigned check equals the paired
check. The row identities preserve all input checks and both sample branches. -/
theorem ChirpSource.natural_check_eq (p : ChirpSource) (G t : ℕ) :
    p.naturalCheck G t = p.pairCheck G t := by
  simp only [ChirpSource.naturalCheck, ChirpSource.pairCheck, natural_group_eq]

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
