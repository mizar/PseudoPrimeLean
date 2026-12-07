/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterStairWeightCert
import all PseudoPrime.PrimeTestBounds.MillerRabin.QuarterStairWeightCert
import all PseudoPrime.PrimeTestBounds.MillerRabin.QuarterStairWeightBounds
import all PseudoPrime.PrimeTestBounds.MillerRabin.QuarterStairDrops
import all PseudoPrime.AnalyticNumberTheory.Cert.Chebyshev.Joint.ExtendedSieve
import all PseudoPrime.AnalyticNumberTheory.Cert.Chebyshev.Joint.PowerLookup
import all PseudoPrime.AnalyticNumberTheory.Cert.Chebyshev.Joint.Scan

/-! # Quarter staircase mass below the first prime crossing -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem quarter_low_1 : QuarterMassBand 0 1265 41612895294064 41612895296642 :=
  quarter_mass_band_of_check (by decide) (by decide) (by decide +kernel)

private theorem quarter_low_2 : QuarterMassBand 1265 9457 94792187538440 94792187547746 :=
  quarter_mass_band_of_check (by decide) (by decide) (by decide +kernel)

private theorem quarter_low_3 : QuarterMassBand 9457 17649 63221657095098 63221657098554 :=
  quarter_mass_band_of_check (by decide) (by decide) (by decide +kernel)

private theorem quarter_low_4 : QuarterMassBand 17649 25841 49776244014402 49776244017521 :=
  quarter_mass_band_of_check (by decide) (by decide) (by decide +kernel)

private theorem quarter_low_5 : QuarterMassBand 25841 34033 41595728132094 41595728135062 :=
  quarter_mass_band_of_check (by decide) (by decide) (by decide +kernel)

private theorem quarter_low_6 : QuarterMassBand 34033 42225 35010016485480 35010016492527 :=
  quarter_mass_band_of_check (by decide) (by decide) (by decide +kernel)

private theorem quarter_low_7 : QuarterMassBand 42225 50417 30033866879922 30033866883202 :=
  quarter_mass_band_of_check (by decide) (by decide) (by decide +kernel)

private theorem quarter_low_8 : QuarterMassBand 50417 58609 26657633105687 26657633107674 :=
  quarter_mass_band_of_check (by decide) (by decide) (by decide +kernel)

private theorem quarter_low_9 : QuarterMassBand 58609 66801 22740111924931 22740111926473 :=
  quarter_mass_band_of_check (by decide) (by decide) (by decide +kernel)

private theorem quarter_low_10 : QuarterMassBand 66801 74993 20690646704330 20690646715380 :=
  quarter_mass_band_of_check (by decide) (by decide) (by decide +kernel)

private theorem quarter_low_11 : QuarterMassBand 74993 83185 18419824568793 18419824575680 :=
  quarter_mass_band_of_check (by decide) (by decide) (by decide +kernel)

private theorem quarter_low_12 : QuarterMassBand 83185 91377 16359822785402 16359822789503 :=
  quarter_mass_band_of_check (by decide) (by decide) (by decide +kernel)

private theorem quarter_low_13 : QuarterMassBand 91377 99569 14940191310397 14940191313200 :=
  quarter_mass_band_of_check (by decide) (by decide) (by decide +kernel)

private theorem quarter_low_14 : QuarterMassBand 99569 107761 13253292205667 13253292207844 :=
  quarter_mass_band_of_check (by decide) (by decide) (by decide +kernel)

private theorem quarter_low_15 : QuarterMassBand 107761 109893 3433352864185 3433352864686 :=
  quarter_mass_band_of_check (by decide) (by decide) (by decide +kernel)

/-- The weights below 109893 enclose the stated total mass interval.
The lower endpoint supplies the consecutive part of the first crossing prefix,
and the upper endpoint contributes to the full support mass bound. -/
public theorem quarter_low_mass : QuarterMassBand 0 109893 492537470908892 492537470971694 := by
  have h1_1 := quarter_mass_band_join (by decide) (by decide) quarter_low_1 quarter_low_2
  have h1_2 := quarter_mass_band_join (by decide) (by decide) quarter_low_3 quarter_low_4
  have h1_3 := quarter_mass_band_join (by decide) (by decide) quarter_low_5 quarter_low_6
  have h1_4 := quarter_mass_band_join (by decide) (by decide) quarter_low_7 quarter_low_8
  have h1_5 := quarter_mass_band_join (by decide) (by decide) quarter_low_9 quarter_low_10
  have h1_6 := quarter_mass_band_join (by decide) (by decide) quarter_low_11 quarter_low_12
  have h1_7 := quarter_mass_band_join (by decide) (by decide) quarter_low_13 quarter_low_14
  have h2_1 := quarter_mass_band_join (by decide) (by decide) h1_1 h1_2
  have h2_2 := quarter_mass_band_join (by decide) (by decide) h1_3 h1_4
  have h2_3 := quarter_mass_band_join (by decide) (by decide) h1_5 h1_6
  have h2_4 := quarter_mass_band_join (by decide) (by decide) h1_7 quarter_low_15
  have h3_1 := quarter_mass_band_join (by decide) (by decide) h2_1 h2_2
  have h3_2 := quarter_mass_band_join (by decide) (by decide) h2_3 h2_4
  exact quarter_mass_band_join (by decide) (by decide) h3_1 h3_2

end PseudoPrime.PrimeTestBounds.MillerRabin
