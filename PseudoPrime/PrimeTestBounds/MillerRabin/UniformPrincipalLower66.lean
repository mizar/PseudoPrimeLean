/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.UniformFineLowerCertificate

/-! # Finite principal lower bound at cutoff 66 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Rational lower weights at the prime powers through the cutoff. -/
private def rows : List UniformFineLowerRow :=
  [⟨66, 2, 5, 3496506, 3496509, 6611230, 1414214, 1345176, 10011356⟩,
    ⟨66, 3, 4, 3091041, 3091044, 6173328, 1732051, 2084287, 8991063⟩,
    ⟨66, 4, 4, 2803359, 2803362, 5862631, 2000000, 2843751, 8206196⟩,
    ⟨66, 5, 4, 2580215, 2580218, 5621636, 2236068, 3618716, 7571821⟩,
    ⟨66, 7, 3, 2243743, 2243746, 5258246, 2645752, 5204425, 6589392⟩,
    ⟨66, 8, 3, 2110212, 2110215, 5114033, 2828428, 6011788, 6195740⟩,
    ⟨66, 9, 3, 1992429, 1992432, 4986827, 3000000, 6827293, 5848788⟩,
    ⟨66, 11, 3, 1791758, 1791761, 4770102, 3316625, 8479515, 5261749⟩,
    ⟨66, 13, 2, 1624704, 1624707, 4589684, 3605552, 10156067, 4780625⟩,
    ⟨66, 16, 2, 1417065, 1417068, 4365434, 4000000, 12709138, 4197687⟩,
    ⟨66, 17, 2, 1356440, 1356443, 4299959, 4123106, 13569115, 4031488⟩,
    ⟨66, 19, 2, 1245214, 1245217, 4179835, 4358899, 15301032, 3732126⟩,
    ⟨66, 23, 2, 1054159, 1054162, 3973495, 4795832, 18807585, 3237049⟩,
    ⟨66, 25, 1, 970777, 970780, 3883443, 5000000, 20579846, 3029517⟩,
    ⟨66, 27, 1, 893816, 893819, 3800325, 5196153, 22363502, 2843008⟩,
    ⟨66, 29, 1, 822357, 822360, 3723149, 5385165, 24157775, 2674402⟩,
    ⟨66, 31, 1, 755666, 755669, 3651123, 5567765, 25961957, 2521188⟩,
    ⟨66, 32, 1, 723917, 723920, 3616834, 5656855, 26867604, 2449702⟩,
    ⟨66, 37, 1, 578735, 578738, 3460038, 6082763, 31428567, 2135227⟩,
    ⟨66, 41, 1, 476081, 476084, 3349171, 6403125, 35113451, 1925682⟩,
    ⟨66, 43, 1, 428453, 428456, 3297733, 6557439, 36966876, 1832197⟩,
    ⟨66, 47, 0, 339506, 339509, 3201670, 6855655, 40694187, 1664112⟩,
    ⟨66, 49, 0, 297833, 297836, 3156663, 7000000, 42567552, 1588320⟩,
    ⟨66, 53, 0, 219361, 219364, 3071914, 7280110, 46332389, 1450801⟩,
    ⟨66, 59, 0, 112116, 112119, 2956089, 7681146, 52021977, 1273985⟩,
    ⟨66, 61, 0, 78779, 78782, 2920085, 7810250, 53929103, 1221663⟩,
    ⟨66, 64, 0, 30770, 30773, 2868235, 8000000, 56799088, 1148527⟩]

/-- The table covers the selected prime powers. -/
private def support : Finset ℕ :=
  {2, 3, 4, 5, 7, 8, 9, 11, 13, 16, 17, 19, 23, 25, 27,
      29, 31, 32, 37, 41, 43, 47, 49, 53, 59, 61, 64}

/-- The finite principal lower bound follows from the checked numerical rows. -/
public theorem uniform_principal_lower66 :
    (19396 / 10000 : ℝ) ≤
      ∑ n ∈ Finset.Ioc 0 66,
        (refinedSixPoleKernel.summand (1 : DirichletCharacter ℂ 1) 66 n).re := by
  have h :=
    uniform_principal_lower_of_rows (X := 66) (S := 19396 / 10000) (by decide) support
      (by decide +kernel) (by decide +kernel) rows (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
  simpa only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat] using h

end PseudoPrime.PrimeTestBounds.MillerRabin
