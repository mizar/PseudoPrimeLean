/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.Analysis.LogTaylorTruncation

/-! # Series lengths for principal and Euler rows -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Pick a first series length from the grid size and the distance to the
normalizing power of two. The thresholds are integer comparisons of the
relative distance in percent. They do not certify an error bound. -/
def principalLogTerms (scale : ℕ) (x : ℚ) (j : ℕ) : ℕ :=
  let b := x.den * 2 ^ j
  let d := 100 * (x.num.natAbs - b + (b - x.num.natAbs))
  if d = 0 then 0
  else
    if scale ≤ 1000 then
      if d ≤ 2 * b then 1
      else
        if d ≤ 8 * b then 2
        else
          if d ≤ 16 * b then 3
          else
            if d ≤ 22 * b then 4
            else if d ≤ 30 * b then 5 else if d ≤ 34 * b then 6 else if d ≤ 37 * b then 7 else 8
    else
      if scale ≤ 10000 then
        if d ≤ 4 * b then 2
        else
          if d ≤ 8 * b then 3
          else
            if d ≤ 14 * b then 4
            else
              if d ≤ 20 * b then 5
              else
                if d ≤ 24 * b then 6
                else
                  if d ≤ 30 * b then 7 else if d ≤ 34 * b then 8 else if d ≤ 38 * b then 9 else 10
      else
        if scale ≤ 1000000 then
          if d ≤ 6 * b then 4
          else
            if d ≤ 12 * b then 6
            else
              if d ≤ 16 * b then 7
              else
                if d ≤ 20 * b then 8
                else
                  if d ≤ 25 * b then 10
                  else
                    if d ≤ 30 * b then 11
                    else
                      if d ≤ 33 * b then 12
                      else
                        if d ≤ 36 * b then 13
                        else
                          if d ≤ 40 * b then 15
                          else if d ≤ 44 * b then 16 else if d ≤ 46 * b then 18 else 20
        else
          if d ≤ 3 * b then 6
          else
            if d ≤ 8 * b then 8
            else
              if d ≤ 12 * b then 10
              else
                if d ≤ 16 * b then 13
                else
                  if d ≤ 24 * b then 15
                  else if d ≤ 28 * b then 18 else if d ≤ 32 * b then 20 else 24

/-- Try the length suggested by the input grid. An inconclusive comparison
uses the full n terms. Both branches include the complete remainder test. -/
def principalLogCheck (scale : ℕ) (x : ℚ) (j n : ℕ) (lo hi : ℚ) : Bool :=
  Analysis.rationalLogCheckFirst x j n (principalLogTerms scale x j) lo hi

/-- For all inputs, including rejected rows, the adaptive checker has the
original Boolean value. Monotonicity of the verified intervals justifies
returning a successful comparison before the last term. -/
theorem principal_log_eq (scale : ℕ) (x : ℚ) (j n : ℕ) (lo hi : ℚ) :
    principalLogCheck scale x j n lo hi = Analysis.rationalLogIntervalCheck x j n lo hi := by
  exact Analysis.rational_log_check_first_eq x j n _ lo hi

end PseudoPrime.PrimeTestBounds.MillerRabin
