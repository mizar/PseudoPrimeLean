/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.UniformPrincipalUpperRows
import all PseudoPrime.PrimeTestBounds.MillerRabin.UniformPrincipalUpperRows

/-! # Principal upper bound at 58 on (59, 157] -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Logarithm, coordinate, root and exponential inputs for the local weight check. -/
private noncomputable def rows : List (UpperRow 1000 1000000) :=
  [⟨58, 61, 0, 49, 52, 2778, 2783, 7810, 16086815114, 11073⟩,
    ⟨58, 64, 0, 97, 100, 2727, 2731, 8000, 15286957274, 10352⟩,
    ⟨58, 67, 0, 143, 146, 2677, 2681, 8185, 14541403571, 9698⟩,
    ⟨58, 71, 0, 201, 204, 2614, 2618, 8426, 13653555981, 8909⟩,
    ⟨58, 73, 0, 229, 232, 2584, 2588, 8544, 13250032419, 8546⟩,
    ⟨58, 79, 0, 308, 311, 2499, 2503, 8888, 12170317545, 7569⟩,
    ⟨58, 81, 0, 333, 336, 2472, 2476, 9000, 11846115396, 7274⟩,
    ⟨58, 83, 1, 357, 360, 2446, 2450, 9110, 11542085906, 6996⟩,
    ⟨58, 89, 1, 427, 430, 2370, 2374, 9433, 10697392274, 6228⟩,
    ⟨58, 97, 1, 513, 516, 2277, 2281, 9848, 9747394309, 5361⟩,
    ⟨58, 101, 1, 553, 556, 2234, 2238, 10049, 9337140032, 4987⟩,
    ⟨58, 103, 1, 573, 576, 2212, 2217, 10148, 9133966059, 4816⟩,
    ⟨58, 107, 1, 611, 614, 2171, 2176, 10344, 8767046695, 4484⟩,
    ⟨58, 109, 1, 629, 632, 2152, 2156, 10440, 8602045289, 4323⟩,
    ⟨58, 113, 1, 665, 668, 2113, 2117, 10630, 8273023152, 4030⟩,
    ⟨58, 121, 1, 734, 737, 2039, 2043, 11000, 7682922422, 3510⟩,
    ⟨58, 125, 1, 766, 769, 2004, 2008, 11180, 7418671508, 3280⟩,
    ⟨58, 127, 1, 782, 785, 1987, 1991, 11269, 7293620039, 3173⟩,
    ⟨58, 128, 1, 790, 793, 1978, 1982, 11313, 7228271965, 3117⟩,
    ⟨58, 131, 1, 813, 816, 1953, 1957, 11445, 7049805295, 2965⟩,
    ⟨58, 137, 1, 858, 861, 1905, 1909, 11704, 6719407616, 2687⟩,
    ⟨58, 139, 1, 873, 876, 1888, 1893, 11789, 6606143165, 2602⟩,
    ⟨58, 149, 1, 942, 945, 1814, 1818, 12206, 6134938161, 2211⟩,
    ⟨58, 151, 1, 955, 958, 1800, 1804, 12288, 6049647458, 2142⟩,
    ⟨58, 157, 1, 994, 997, 1758, 1762, 12529, 5800824128, 1948⟩]

/-- The principal sum at 58 on (59, 157] is at most the rational sum of
the checked logarithm and weight products. Only the left interval includes a shared endpoint. -/
public theorem quarter_segment58_1 :
    principalSegment 58 59 157 ≤ ((100319168181439 / 200000000000000 : ℚ) : ℝ) := by
  exact
    principal_segment_of_keys (by decide) (by decide) rows (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

end PseudoPrime.PrimeTestBounds.MillerRabin
