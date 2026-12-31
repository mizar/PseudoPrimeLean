/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineDecayEnergy
import all PseudoPrime.PrimeTestBounds.MillerRabin.DecayEnergyCheck

/-! # Kernel certificates for consecutive blocks of the rounded decay recurrence. -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin.NormCert

private theorem block0 :
    refinedDecayEnergyBlock 222209 152485723357 512 = (34837870257732258678708410, 148720837437) :=
  decayEnergy% 222209 152485723357 512

private theorem block1 :
    refinedDecayEnergyBlock 222721 148720837437 512 = (33138807279326666708624888, 145048906889) :=
  decayEnergy% 222721 148720837437 512

private theorem through1 :
    refinedDecayEnergyBlock 222209 152485723357 1024 = (67976677537058925387333298, 145048906889) :=
  refined_decay_energy_join (i := 222209) (m := 512) (n := 512) (a := 152485723357) (b :=
    148720837437) (c := 145048906889) (x := 34837870257732258678708410) (y :=
    33138807279326666708624888) block0 block1

private theorem block2 :
    refinedDecayEnergyBlock 223233 145048906889 512 = (31522608577218500267638892, 141467636611) :=
  decayEnergy% 223233 145048906889 512

private theorem through2 :
    refinedDecayEnergyBlock 222209 152485723357 1536 = (99499286114277425654972190, 141467636611) :=
  refined_decay_energy_join (i := 222209) (m := 1024) (n := 512) (a := 152485723357) (b :=
    145048906889) (c := 141467636611) (x := 67976677537058925387333298) (y :=
    31522608577218500267638892) through1 block2

private theorem block3 :
    refinedDecayEnergyBlock 223745 141467636611 512 = (29985232814848705695826074, 137974788216) :=
  decayEnergy% 223745 141467636611 512

private theorem through3 :
    refinedDecayEnergyBlock 222209 152485723357 2048 =
      (129484518929126131350798264, 137974788216) :=
  refined_decay_energy_join (i := 222209) (m := 1536) (n := 512) (a := 152485723357) (b :=
    141467636611) (c := 137974788216) (x := 99499286114277425654972190) (y :=
    29985232814848705695826074) through2 block3

private theorem block4 :
    refinedDecayEnergyBlock 224257 137974788216 512 = (28522835754414403308906545, 134568178557) :=
  decayEnergy% 224257 137974788216 512

private theorem through4 :
    refinedDecayEnergyBlock 222209 152485723357 2560 =
      (158007354683540534659704809, 134568178557) :=
  refined_decay_energy_join (i := 222209) (m := 2048) (n := 512) (a := 152485723357) (b :=
    137974788216) (c := 134568178557) (x := 129484518929126131350798264) (y :=
    28522835754414403308906545) through3 block4

private theorem block5 :
    refinedDecayEnergyBlock 224769 134568178557 512 = (27131760636346347585319457, 131245678385) :=
  decayEnergy% 224769 134568178557 512

private theorem through5 :
    refinedDecayEnergyBlock 222209 152485723357 3072 =
      (185139115319886882245024266, 131245678385) :=
  refined_decay_energy_join (i := 222209) (m := 2560) (n := 512) (a := 152485723357) (b :=
    134568178557) (c := 131245678385) (x := 158007354683540534659704809) (y :=
    27131760636346347585319457) through4 block5

private theorem block6 :
    refinedDecayEnergyBlock 225281 131245678385 512 = (25808529054965138880280390, 128005211038) :=
  decayEnergy% 225281 131245678385 512

private theorem through6 :
    refinedDecayEnergyBlock 222209 152485723357 3584 =
      (210947644374852021125304656, 128005211038) :=
  refined_decay_energy_join (i := 222209) (m := 3072) (n := 512) (a := 152485723357) (b :=
    131245678385) (c := 128005211038) (x := 185139115319886882245024266) (y :=
    25808529054965138880280390) through5 block6

private theorem block7 :
    refinedDecayEnergyBlock 225793 128005211038 512 = (24549832240980992745749583, 124844751122) :=
  decayEnergy% 225793 128005211038 512

private theorem through7 :
    refinedDecayEnergyBlock 222209 152485723357 4096 =
      (235497476615833013871054239, 124844751122) :=
  refined_decay_energy_join (i := 222209) (m := 3584) (n := 512) (a := 152485723357) (b :=
    128005211038) (c := 124844751122) (x := 210947644374852021125304656) (y :=
    24549832240980992745749583) through6 block7

public section

/-- Checked energy and following height for one consecutive decay block. -/
theorem refined_decay_certificate_38 :
    refinedDecayEnergyBlock 222209 152485723357 4096 =
      (235497476615833013871054239, 124844751122) :=
  through7

end

end PseudoPrime.PrimeTestBounds.MillerRabin.NormCert
