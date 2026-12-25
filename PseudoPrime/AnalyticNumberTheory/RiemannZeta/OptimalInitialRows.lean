/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalBinPlan
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalKernelWords
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFixedKernel

/-! # Checking the first block in small groups of input rows -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

variable {m : ℕ} [NeZero m]

/-- Compute the packed Taylor sums for a group of layout words.
Each word describes 32 frequencies starting at an absolute column index. -/
@[expose]
def initialTotals (data : Fin m → ℕ) (words : List ℕ) : List (List ℕ) :=
  let rows := (binPlan m 0 words).rows
  (recordRows rows fun i ↦ firstRecord (startColumn (data i))).map
    (List.map (recordTotal readInitial))

/-- Joining two groups concatenates their totals, since each row starts
at an absolute index. This lets the kernel release intermediate data. -/
theorem initial_totals_append {data : Fin m → ℕ} {xs ys : List ℕ} {a b : List (List ℕ)}
    (ha : initialTotals data xs = a) (hb : initialTotals data ys = b) :
    initialTotals data (xs ++ ys) = a ++ b := by
  rw [← ha, ← hb]
  simp only [initialTotals, binPlan, recordRows, List.map_append]

/-- Check the final transpose, convolution and outputs using the verified
row totals and the two fixed kernel words. -/
def initialOutput (rows : List (List ℕ)) (n G t : ℕ) : Bool :=
  (sourceFromRows rows n realWord imagWord).check G t

/-- Once the input totals and their output check are certified, recover
the original block test by replacing the fixed words with the exact kernel. -/
theorem initial_of_totals {data : Fin m → ℕ} {words : List ℕ} {rows : List (List ℕ)} {n G t : ℕ}
    (hr : initialTotals data words = rows) (hc : initialOutput rows n G t = true) :
    binaryRecordCheck readInitial
        (recordRows (binPlan m n words).rows fun i ↦ firstRecord (startColumn (data i))) n G t =
      true := by
  rw [← fixed_record_eq]
  rw [← hr] at hc
  exact hc

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
