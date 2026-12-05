/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineSamples
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineEnergyBlock9
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineSamples

/-! # Refined spline energy groups 62 through 70 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Replay the integer block claims on grid indices 253953 through 258048. -/
private theorem refined_energy_group_62 :
    refinedEnergyBlock 253953 32364785806 4096 =
      (10608973479710889124662031, 26498045459) := by
  exact checked_refined_energy_eq
    [(512, 1569418266813270164743950, 31565696400),
     (512, 1492876835113927965100863, 30786336582),
     (512, 1420068373214573159525120, 30026219228),
     (512, 1350810821544842189540816, 29284869226),
     (512, 1284930999415261927289595, 28561823225),
     (512, 1222264174970610490459085, 27856629296),
     (512, 1162653647930740632721898, 27168846674),
     (512, 1105950360707662595280704, 26498045459)]
    253953 _ 32364785806 _ _ (by decide +kernel) (by decide +kernel)

/-- Replay the integer block claims on grid indices 258049 through 262144. -/
private theorem refined_energy_group_63 :
    refinedEnergyBlock 258049 26498045459 4096 =
      (7111407595585898483617214, 21694764728) := by
  exact checked_refined_energy_eq
    [(512, 1052012525520942950640697, 25843806395),
     (512, 1000705269301443121015883, 25205720539),
     (512, 951900296740770808710249, 24583389075),
     (512, 905475571967875519643477, 23976423042),
     (512, 861315007319686592686276, 23384443052),
     (512, 819308178895958875157408, 22807079098),
     (512, 779350048066769730009011, 22243970320),
     (512, 741340697772450885754213, 21694764728)]
    258049 _ 26498045459 _ _ (by decide +kernel) (by decide +kernel)

/-- Replay the integer block claims on grid indices 262145 through 266240. -/
private theorem refined_energy_group_64 :
    refinedEnergyBlock 262145 21694764728 4096 =
      (4766919072922902861455007, 17762171082) := by
  exact checked_refined_energy_eq
    [(512, 705185085116576055953630, 21159119080),
     (512, 670792802830762904824822, 20636698568),
     (512, 638077851921712607091384, 20127176670),
     (512, 606958428076387648343894, 19630234901),
     (512, 577356715772704762245687, 19145562676),
     (512, 549198696897588817995378, 18672857059),
     (512, 522413960775014288882064, 18211822581),
     (512, 496935531532155776118148, 17762171082)]
    262145 _ 21694764728 _ _ (by decide +kernel) (by decide +kernel)

/-- Replay the integer block claims on grid indices 266241 through 270336. -/
private theorem refined_energy_group_65 :
    refinedEnergyBlock 266241 17762171082 4096 =
      (3195361413928852672953358, 14542435683) := by
  exact checked_refined_energy_eq
    [(512, 472699699918788949487606, 17323621520),
     (512, 449645863369842019371409, 16895899776),
     (512, 427716375572961981858022, 16478738515),
     (512, 406856401380155779278975, 16071877007),
     (512, 387013780454691082152310, 15675060947),
     (512, 368138895737089157135243, 15288042317),
     (512, 350184549930011734332814, 14910579204),
     (512, 333105847565311969336979, 14542435683)]
    266241 _ 17762171082 _ _ (by decide +kernel) (by decide +kernel)

/-- Replay the integer block claims on grid indices 270337 through 274432. -/
private theorem refined_energy_group_66 :
    refinedEnergyBlock 270337 14542435683 4096 =
      (2141914809543479630855756, 11906339350) := by
  exact checked_refined_energy_eq
    [(512, 316860083434586092236161, 14183381662),
     (512, 301406634768255590589892, 13833192732),
     (512, 286706860145599020460761, 13491649990),
     (512, 272724001832334516278665, 13158539970),
     (512, 259423095356165177489865, 12833654463),
     (512, 246770881874597481665247, 12516790410),
     (512, 234735724090872637499951, 12207749758),
     (512, 223287528041069114635214, 11906339350)]
    270337 _ 14542435683 _ _ (by decide +kernel) (by decide +kernel)

/-- Replay the integer block claims on grid indices 274433 through 278528. -/
private theorem refined_energy_group_67 :
    refinedEnergyBlock 274433 11906339350 4096 =
      (1435768441981023060894497, 9748086190) := by
  exact checked_refined_energy_eq
    [(512, 212397667004159868467703, 11612370791),
     (512, 202038910823731119582363, 11325660344),
     (512, 192185357120939822614049, 11046028797),
     (512, 182812366713194617447228, 10773301374),
     (512, 173896502435250330463596, 10507307619),
     (512, 165415469611462836898824, 10247881260),
     (512, 157348061911460841474675, 9994860166),
     (512, 149674106360823623946059, 9748086190)]
    274433 _ 11906339350 _ _ (by decide +kernel) (by decide +kernel)

/-- Replay the integer block claims on grid indices 278529 through 282624. -/
private theorem refined_energy_group_68 :
    refinedEnergyBlock 278529 9748086190 4096 =
      (962424364302505212619735, 7981057935) := by
  exact checked_refined_energy_eq
    [(512, 142374413829786617554202, 9507405072),
     (512, 135430731652604560147422, 9272666408),
     (512, 128825696618103470819863, 9043723444),
     (512, 122542793114489838851920, 8820433111),
     (512, 116566310759788550958091, 8602655855),
     (512, 110881304876393880369117, 8390255526),
     (512, 105473559844443439679417, 8183099384),
     (512, 100329553606894854239703, 7981057935)]
    278529 _ 9748086190 _ _ (by decide +kernel) (by decide +kernel)

/-- Replay the integer block claims on grid indices 282625 through 286720. -/
private theorem refined_energy_group_69 :
    refinedEnergyBlock 282625 7981057935 4096 =
      (645132345962434077578955, 6534337592) := by
  exact checked_refined_energy_eq
    [(512, 95436423692470751287065, 7784004920),
     (512, 90781934429575482038421, 7591817158),
     (512, 86354447083347177566132, 7404374516),
     (512, 82142891091835416306543, 7221559864),
     (512, 78136735087114574811516, 7043258916),
     (512, 74325961566882950867826, 6869360238),
     (512, 70701041688082885473559, 6699755137),
     (512, 67252911323124839227893, 6534337592)]
    282625 _ 7981057935 _ _ (by decide +kernel) (by decide +kernel)

/-- Replay the integer block claims on grid indices 286721 through 289279. -/
private theorem refined_energy_group_70 :
    refinedEnergyBlock 286721 6534337592 2559 =
      (290016637115593446999943, 0) := by
  exact checked_refined_energy_eq
    [(512, 63972948052055208209419, 6373004216),
     (512, 60852950504266662270404, 6215654177),
     (512, 57885117016970357008749, 6062189123),
     (512, 55062026385509885998669, 5912513135),
     (511, 52243595156791333512702, 0)]
    286721 _ 6534337592 _ _ (by decide +kernel) (by decide +kernel)

/-- Checked energy from the first sample through sample 289279.
The preceding certificate supplies the height at the start of this block. -/
public theorem refined_energy_through_70 :
    refinedEnergyBlock 1 754651876 289279 =
      (65623488297146577903834475870882086, 0) := by
  have h62 : refinedEnergyBlock 1 754651876 258048 =
      (65623488276597633222491786423907621, 26498045459) := by
    have joined := refined_energy_join refined_energy_through_61 refined_energy_group_62
    norm_num only at joined
    exact joined
  have h63 : refinedEnergyBlock 1 754651876 262144 =
      (65623488283709040818077684907524835, 21694764728) := by
    have joined := refined_energy_join h62 refined_energy_group_63
    norm_num only at joined
    exact joined
  have h64 : refinedEnergyBlock 1 754651876 266240 =
      (65623488288475959891000587768979842, 17762171082) := by
    have joined := refined_energy_join h63 refined_energy_group_64
    norm_num only at joined
    exact joined
  have h65 : refinedEnergyBlock 1 754651876 270336 =
      (65623488291671321304929440441933200, 14542435683) := by
    have joined := refined_energy_join h64 refined_energy_group_65
    norm_num only at joined
    exact joined
  have h66 : refinedEnergyBlock 1 754651876 274432 =
      (65623488293813236114472920072788956, 11906339350) := by
    have joined := refined_energy_join h65 refined_energy_group_66
    norm_num only at joined
    exact joined
  have h67 : refinedEnergyBlock 1 754651876 278528 =
      (65623488295249004556453943133683453, 9748086190) := by
    have joined := refined_energy_join h66 refined_energy_group_67
    norm_num only at joined
    exact joined
  have h68 : refinedEnergyBlock 1 754651876 282624 =
      (65623488296211428920756448346303188, 7981057935) := by
    have joined := refined_energy_join h67 refined_energy_group_68
    norm_num only at joined
    exact joined
  have h69 : refinedEnergyBlock 1 754651876 286720 =
      (65623488296856561266718882423882143, 6534337592) := by
    have joined := refined_energy_join h68 refined_energy_group_69
    norm_num only at joined
    exact joined
  have joined := refined_energy_join h69 refined_energy_group_70
  norm_num only at joined
  exact joined

end PseudoPrime.PrimeTestBounds.MillerRabin
