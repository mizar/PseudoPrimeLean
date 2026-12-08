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
import all PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Full
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedConvolutionWindow
import all PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block0
import all PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block1024
import all PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block2048
import all PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block3072
import all PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block4096
import all PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block5120
import all PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block6144
import all PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block7168
import all PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block8192
import all PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block9216
import all PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block10240
import all PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block11264
import all PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block12288
import all PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block13312
import all PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block14336
import all PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block15360
import all PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block16384
import all PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block17408
import all PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block18432
import all PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block19456
import all PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block20480
import all PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block21504
import all PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block22528
import all PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block23552
import all PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block24576
import all PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block25600
import all PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block26624
import all PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block27648
import all PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block28672
import all PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block29696
import all PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block30720
import all PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block31744
import all PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block32768
import all PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block33792
import all PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block34816
import all PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block35840
import all PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block36864
import all PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block37888
import all PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block38912
import all PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block39936
import all PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block40960
import all PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block41984
import all PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block43008
import all PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block44032
import all PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block45056
import all PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block46080
import all PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block47104
import all PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block48128
import all PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block49152
import all PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block50176
import all PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block51200
import all PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block52224
import all PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block53248
import all PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block54272
import all PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block55296
import all PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block56320
import all PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block57344
import all PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block58368
import all PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block59392
import all PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block60416
import all PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block61440
import all PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block62464
import all PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block63488
import all PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block64512
import all PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block65536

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
      ((refined_input_low_digits (n := 66560) (by decide)).trans CubicCert.cubic_interval_full)
      (by decide) (by decide) (by decide)]
  decide +kernel

end PseudoPrime.PrimeTestBounds.MillerRabin
