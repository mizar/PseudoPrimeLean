/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplinePrefixConvolution
public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedPackedPrefixWindow
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedPackedPrefixWindow
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedBinaryConvolution
import all PseudoPrime.PrimeTestBounds.MillerRabin.Cubic.Full
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedConvolutionWindow
import all PseudoPrime.PrimeTestBounds.MillerRabin.Cubic.Block0
import all PseudoPrime.PrimeTestBounds.MillerRabin.Cubic.Block1024
import all PseudoPrime.PrimeTestBounds.MillerRabin.Cubic.Block2048
import all PseudoPrime.PrimeTestBounds.MillerRabin.Cubic.Block3072
import all PseudoPrime.PrimeTestBounds.MillerRabin.Cubic.Block4096
import all PseudoPrime.PrimeTestBounds.MillerRabin.Cubic.Block5120
import all PseudoPrime.PrimeTestBounds.MillerRabin.Cubic.Block6144
import all PseudoPrime.PrimeTestBounds.MillerRabin.Cubic.Block7168
import all PseudoPrime.PrimeTestBounds.MillerRabin.Cubic.Block8192
import all PseudoPrime.PrimeTestBounds.MillerRabin.Cubic.Block9216
import all PseudoPrime.PrimeTestBounds.MillerRabin.Cubic.Block10240
import all PseudoPrime.PrimeTestBounds.MillerRabin.Cubic.Block11264
import all PseudoPrime.PrimeTestBounds.MillerRabin.Cubic.Block12288
import all PseudoPrime.PrimeTestBounds.MillerRabin.Cubic.Block13312
import all PseudoPrime.PrimeTestBounds.MillerRabin.Cubic.Block14336
import all PseudoPrime.PrimeTestBounds.MillerRabin.Cubic.Block15360
import all PseudoPrime.PrimeTestBounds.MillerRabin.Cubic.Block16384
import all PseudoPrime.PrimeTestBounds.MillerRabin.Cubic.Block17408
import all PseudoPrime.PrimeTestBounds.MillerRabin.Cubic.Block18432
import all PseudoPrime.PrimeTestBounds.MillerRabin.Cubic.Block19456
import all PseudoPrime.PrimeTestBounds.MillerRabin.Cubic.Block20480
import all PseudoPrime.PrimeTestBounds.MillerRabin.Cubic.Block21504
import all PseudoPrime.PrimeTestBounds.MillerRabin.Cubic.Block22528
import all PseudoPrime.PrimeTestBounds.MillerRabin.Cubic.Block23552
import all PseudoPrime.PrimeTestBounds.MillerRabin.Cubic.Block24576
import all PseudoPrime.PrimeTestBounds.MillerRabin.Cubic.Block25600
import all PseudoPrime.PrimeTestBounds.MillerRabin.Cubic.Block26624
import all PseudoPrime.PrimeTestBounds.MillerRabin.Cubic.Block27648
import all PseudoPrime.PrimeTestBounds.MillerRabin.Cubic.Block28672
import all PseudoPrime.PrimeTestBounds.MillerRabin.Cubic.Block29696
import all PseudoPrime.PrimeTestBounds.MillerRabin.Cubic.Block30720
import all PseudoPrime.PrimeTestBounds.MillerRabin.Cubic.Block31744
import all PseudoPrime.PrimeTestBounds.MillerRabin.Cubic.Block32768
import all PseudoPrime.PrimeTestBounds.MillerRabin.Cubic.Block33792
import all PseudoPrime.PrimeTestBounds.MillerRabin.Cubic.Block34816
import all PseudoPrime.PrimeTestBounds.MillerRabin.Cubic.Block35840
import all PseudoPrime.PrimeTestBounds.MillerRabin.Cubic.Block36864
import all PseudoPrime.PrimeTestBounds.MillerRabin.Cubic.Block37888
import all PseudoPrime.PrimeTestBounds.MillerRabin.Cubic.Block38912
import all PseudoPrime.PrimeTestBounds.MillerRabin.Cubic.Block39936
import all PseudoPrime.PrimeTestBounds.MillerRabin.Cubic.Block40960
import all PseudoPrime.PrimeTestBounds.MillerRabin.Cubic.Block41984
import all PseudoPrime.PrimeTestBounds.MillerRabin.Cubic.Block43008
import all PseudoPrime.PrimeTestBounds.MillerRabin.Cubic.Block44032
import all PseudoPrime.PrimeTestBounds.MillerRabin.Cubic.Block45056
import all PseudoPrime.PrimeTestBounds.MillerRabin.Cubic.Block46080
import all PseudoPrime.PrimeTestBounds.MillerRabin.Cubic.Block47104
import all PseudoPrime.PrimeTestBounds.MillerRabin.Cubic.Block48128
import all PseudoPrime.PrimeTestBounds.MillerRabin.Cubic.Block49152
import all PseudoPrime.PrimeTestBounds.MillerRabin.Cubic.Block50176
import all PseudoPrime.PrimeTestBounds.MillerRabin.Cubic.Block51200
import all PseudoPrime.PrimeTestBounds.MillerRabin.Cubic.Block52224
import all PseudoPrime.PrimeTestBounds.MillerRabin.Cubic.Block53248
import all PseudoPrime.PrimeTestBounds.MillerRabin.Cubic.Block54272
import all PseudoPrime.PrimeTestBounds.MillerRabin.Cubic.Block55296
import all PseudoPrime.PrimeTestBounds.MillerRabin.Cubic.Block56320
import all PseudoPrime.PrimeTestBounds.MillerRabin.Cubic.Block57344
import all PseudoPrime.PrimeTestBounds.MillerRabin.Cubic.Block58368
import all PseudoPrime.PrimeTestBounds.MillerRabin.Cubic.Block59392
import all PseudoPrime.PrimeTestBounds.MillerRabin.Cubic.Block60416
import all PseudoPrime.PrimeTestBounds.MillerRabin.Cubic.Block61440
import all PseudoPrime.PrimeTestBounds.MillerRabin.Cubic.Block62464
import all PseudoPrime.PrimeTestBounds.MillerRabin.Cubic.Block63488
import all PseudoPrime.PrimeTestBounds.MillerRabin.Cubic.Block64512
import all PseudoPrime.PrimeTestBounds.MillerRabin.Cubic.Block65536

/-! # Exact boundary controls from the certified cubic sample word -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Exact Bernstein controls on cell 66559, immediately left of zero.
The continuity and Fourier estimates use these controls at the Appendix A boundary. -/
theorem refined_boundary_controls_certified :
    refinedSplineControls 66559 =
      (63133706173457548083536370178480405, 63135521918439741270570670135080546,
        63137337658093746726095595679475616, 63139153392409262845109844402159978) := by
  rw [←
    refined_prefix_controls_of_residue
      ((refined_input_low_digits (n := 66560) (by decide)).trans Cubic.cubic_interval_full)
      (by decide) (by decide) (by decide)]
  decide +kernel

end PseudoPrime.PrimeTestBounds.MillerRabin
