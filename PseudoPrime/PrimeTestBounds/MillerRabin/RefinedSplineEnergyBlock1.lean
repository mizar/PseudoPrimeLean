/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineSamples
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineEnergyBlock0
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineSamples

/-! # Refined spline energy groups 1 through 4 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Replay the integer block claims on grid indices 4097 through 8192. -/
private theorem refined_energy_group_1 :
    refinedEnergyBlock 4097 (-2286904886) 4096 =
      (255587652813386351948723, 8952568213) := by
  exact checked_refined_energy_eq
    [(512, 4421334541138689575466, 43936622),
     (512, 8225526149681560667393, 3606296511),
     (512, 18972764265132595303599, 2326093830),
     (512, 2598999477226108325755, -2018422422),
     (512, 10202080312088815654458, -2120698554),
     (512, 3104770489351495570141, 2732507442),
     (512, 56133099205589989854496, 8932218665),
     (512, 151929078373177096997415, 8952568213)]
    4097 _ (-2286904886) _ _ (by decide +kernel) (by decide +kernel)

/-- Replay the integer block claims on grid indices 8193 through 12288. -/
private theorem refined_energy_group_2 :
    refinedEnergyBlock 8193 8952568213 4096 =
      (27989010761119946090828014, 159801877418) := by
  exact checked_refined_energy_eq
    [(512, 27060752602424292851525, -1425002148),
     (512, 10895133718122363888167, 2088973193),
     (512, 431829414800427699997696, 27773259613),
     (512, 1851903640800746226682825, 35713984318),
     (512, 1159072157272816801190237, 16389355679),
     (512, 213279024520253271333965, 14338260937),
     (512, 2560420961823021677201994, 70898011857),
     (512, 21734549675582133757681605, 159801877418)]
    8193 _ 8952568213 _ _ (by decide +kernel) (by decide +kernel)

/-- Replay the integer block claims on grid indices 12289 through 16384. -/
private theorem refined_energy_group_3 :
    refinedEnergyBlock 12289 159801877418 4096 =
      (15513828905651150770035311911, 2681679515947) := by
  exact checked_refined_energy_eq
    [(512, 51347080190802784440557684, 186629891749),
     (512, 33449426977590180838813169, 77351913725),
     (512, 5043806150115188138251273, -108003248428),
     (512, 31691291743194517417727933, -123356387668),
     (512, 26973422637148263538775030, 302754686023),
     (512, 900209075708343992039946679, 1198813650907),
     (512, 4671761843862968068805586328, 2210337697951),
     (512, 9793352958380987774815653815, 2681679515947)]
    12289 _ 159801877418 _ _ (by decide +kernel) (by decide +kernel)

/-- Replay the integer block claims on grid indices 16385 through 20480. -/
private theorem refined_energy_group_4 :
    refinedEnergyBlock 16385 2681679515947 4096 =
      (764574596692837738235817260390, -3382601395572) := by
  exact checked_refined_energy_eq
    [(512, 9198429544780967632395866455, 1950490598384),
     (512, 2051626312121178265832925008, -294418897779),
     (512, 7626988002362531349336178545, -3835091067490),
     (512, 55201771097031097220437219430, -7926783786077),
     (512, 147919713997973898445738932484, -11377247563644),
     (512, 232141966169994489301445224711, -12719839469007),
     (512, 220235830478385466405876273943, -10477312774930),
     (512, 90198271090188109614754639814, -3382601395572)]
    16385 _ 2681679515947 _ _ (by decide +kernel) (by decide +kernel)

/-- Checked energy from the first sample through sample 20480.
The preceding certificate supplies the height at the start of this block. -/
public theorem refined_energy_through_4 :
    refinedEnergyBlock 1 754651876 20480 = (780116710172086601063453093306, -3382601395572) := by
  have h1 : refinedEnergyBlock 1 754651876 8192 =
      (295562836592111509692991, 8952568213) := by
    have joined := refined_energy_join refined_energy_group_0 refined_energy_group_1
    norm_num only at joined
    exact joined
  have h2 : refinedEnergyBlock 1 754651876 12288 =
      (28284573597712057600521005, 159801877418) := by
    have joined := refined_energy_join h1 refined_energy_group_2
    norm_num only at joined
    exact joined
  have h3 : refinedEnergyBlock 1 754651876 16384 =
      (15542113479248862827635832916, 2681679515947) := by
    have joined := refined_energy_join h2 refined_energy_group_3
    norm_num only at joined
    exact joined
  have joined := refined_energy_join h3 refined_energy_group_4
  norm_num only at joined
  exact joined

end PseudoPrime.PrimeTestBounds.MillerRabin
