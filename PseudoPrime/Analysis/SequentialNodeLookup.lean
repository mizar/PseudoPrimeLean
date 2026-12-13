/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.Data.Nat.Basic

/-! # Sequential lookup for finite lists of labels and values -/

@[expose] public section

namespace PseudoPrime.Analysis

/-- Traverse labels and natural values together, returning the value at the
first matching label. If no label matches, return the next value after the
label list; return zero if the value list ends first. -/
def sequentialNodeLookup {α : Type} [DecidableEq α] : List α → List ℕ → α → ℕ
  | [], [], _ => 0
  | [], r :: _, _ => r
  | _ :: _, [], _ => 0
  | k :: ks, r :: rs, a => if k = a then r else sequentialNodeLookup ks rs a

end PseudoPrime.Analysis
