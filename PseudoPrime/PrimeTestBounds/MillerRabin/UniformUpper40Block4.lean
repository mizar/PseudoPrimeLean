/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.UniformPrincipalUpperRows
import all PseudoPrime.PrimeTestBounds.MillerRabin.UniformPrincipalUpperRows

/-! # Principal upper bound at 40 on (331, 443] -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Logarithm, coordinate, root and exponential inputs for the local weight check. -/
private def rows : List (UpperRow 1000000 100000000) :=
  [⟨40, 337, 3, 2131202, 2131205, 533298, 533302, 18357559, 1704544633, 1149⟩,
    ⟨40, 343, 3, 2148849, 2148852, 514239, 514244, 18520259, 1672365342, 968⟩,
    ⟨40, 347, 3, 2160444, 2160447, 501717, 501721, 18627936, 1651554553, 862⟩,
    ⟨40, 349, 3, 2166191, 2166194, 495510, 495514, 18681541, 1641335104, 812⟩,
    ⟨40, 353, 3, 2177587, 2177590, 483202, 483207, 18788294, 1621257362, 721⟩,
    ⟨40, 359, 3, 2194441, 2194444, 465000, 465004, 18947295, 1592014185, 601⟩,
    ⟨40, 361, 3, 2199997, 2200000, 459000, 459004, 19000000, 1582490699, 565⟩,
    ⟨40, 367, 3, 2216481, 2216484, 441197, 441201, 19157244, 1554566917, 468⟩,
    ⟨40, 373, 3, 2232697, 2232700, 423684, 423688, 19313207, 1527578799, 386⟩,
    ⟨40, 379, 3, 2248655, 2248658, 406449, 406453, 19467922, 1501476559, 317⟩,
    ⟨40, 383, 3, 2259154, 2259157, 395110, 395114, 19570385, 1484547479, 277⟩,
    ⟨40, 389, 3, 2274698, 2274701, 378322, 378327, 19723082, 1459832930, 225⟩,
    ⟨40, 397, 3, 2295055, 2295058, 356337, 356341, 19924858, 1428088729, 169⟩,
    ⟨40, 401, 3, 2305080, 2305083, 345510, 345514, 20024984, 1412710214, 146⟩,
    ⟨40, 409, 3, 2324834, 2324837, 324176, 324180, 20223748, 1382890669, 107⟩,
    ⟨40, 419, 3, 2348990, 2348993, 298087, 298091, 20469489, 1347278992, 72⟩,
    ⟨40, 421, 3, 2353752, 2353755, 292944, 292948, 20518284, 1340367723, 66⟩,
    ⟨40, 431, 3, 2377227, 2377230, 267591, 267595, 20760539, 1306812541, 43⟩,
    ⟨40, 433, 3, 2381857, 2381860, 262591, 262595, 20808652, 1300294786, 39⟩,
    ⟨40, 439, 3, 2395618, 2395621, 247729, 247733, 20952326, 1281112701, 29⟩,
    ⟨40, 443, 3, 2404689, 2404692, 237932, 237936, 21047565, 1268622920, 24⟩]

/-- The principal sum at 40 on (331, 443] is at most the rational sum of
the checked logarithm and weight products. Only the left interval includes a shared endpoint. -/
public theorem uniform_segment40_4 :
    principalSegment 40 331 443 ≤ ((8380263749577 / 20000000000000000 : ℚ) : ℝ) := by
  exact
    principal_segment_of_keys (by decide) (by decide) rows (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

end PseudoPrime.PrimeTestBounds.MillerRabin
