/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterPowerSupport656
import all PseudoPrime.PrimeTestBounds.MillerRabin.QuarterPowerSupport656
import PseudoPrime.Analysis.ExpTaylorCap16

/-! # Certified endpoint sums of fixed prime powers in section 132 -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Fixed-point data for the logarithm, profile argument, exponential, square
root and contribution of one prime power at the chosen endpoint. -/
private structure PowerRow656 where
  p : ℕ
  k : ℕ
  shift : ℕ
  logLo : ℕ
  logHi : ℕ
  argLo : ℕ
  expLo : ℕ
  rootHi : ℕ
  credit : ℕ
  deriving DecidableEq

/-- Check all of the rational inequalities needed for a single endpoint row. -/
private def PowerRow656.Valid (r : ℕ) (L : ℚ) (a : PowerRow656) : Prop :=
  a.p.Prime ∧
    a.k ≠ 0 ∧
      r ^ 2 ≤ a.p ^ a.k ∧
        Analysis.rationalLogIntervalCheck a.p a.shift 27 (a.logLo / 1000000000)
              (a.logHi / 1000000000) =
            true ∧
          let z : ℚ := a.argLo / 1000000000
          let e : ℚ := a.expLo / 1000000000
          let s : ℚ := a.rootHi / 1000
          a.p ^ a.k * 1000 ^ 2 ≤ a.rootHi ^ 2 ∧
            z ≤ (11 / 10) * (21 / 8 - (a.k * (a.logHi / 1000000000) - 2 * L)) ∧
            z / 17 ≤ 1 / 2 ∧
            a.expLo * Analysis.expTaylorNumerator 1000000000 a.argLo ≤
                (16 : ℕ).factorial * 1000000000 ^ 17 ∧
            (a.credit : ℚ) / 1000000000 ≤ 4 * ((a.logLo / 1000000000) / s) * (z ^ 5 * e / 120)

private instance (r : ℕ) (L : ℚ) (a : PowerRow656) : Decidable (a.Valid r L) := by
  unfold PowerRow656.Valid
  infer_instance

/-- Interpret a checked rational row as a lower bound on its principal summand. -/
private theorem PowerRow656.sound {r : ℕ} {L : ℚ} (a : PowerRow656) (hr : 0 < (r : ℝ))
    (hL : (L : ℝ) ≤ Real.log r) (h : a.Valid r L) :
    (a.credit : ℝ) / 1000000000 ≤
      4 * (quarterKernel656.summand (1 : DirichletCharacter ℂ 1) ((r : ℝ) ^ 2) (a.p ^ a.k)).re := by
  obtain ⟨hp, hk, hcut, hlog, hroot, harg, ht, he, hc⟩ := h
  have hrootQ := (Analysis.scaledRoot_check_iff (G := 1000) (by decide) _ _).mp hroot
  have heQ := (Analysis.expTaylor_check_iff (G := 1000000000) (by decide) _ _).mp he
  have h :=
    quarter_power_rational_lower_656 hp hk hr (by exact_mod_cast hcut) hL hlog (by positivity)
      (by positivity) (by positivity) hrootQ harg ht heQ hc
  simpa only [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat] using h

/-- Common data for one prime power at both endpoints. The logarithm interval
and upper root bound are checked once for the pair of endpoint rows. -/
private structure PowerShared where
  p : ℕ
  k : ℕ
  shift : ℕ
  logLo : ℕ
  logHi : ℕ
  rootHi : ℕ
  deriving DecidableEq

/-- Endpoint-dependent argument, lower exponential value and contribution credit. -/
private structure PowerLocal where
  argLo : ℕ
  expLo : ℕ
  credit : ℕ
  deriving DecidableEq

/-- Check the prime-power data, logarithm interval and upper root independently
of the chosen endpoint. -/
private def PowerShared.valid (a : PowerShared) : Prop :=
  a.p.Prime ∧ a.k ≠ 0 ∧
    Analysis.rationalLogIntervalCheck a.p a.shift 27 (a.logLo / 1000000000)
      (a.logHi / 1000000000) = true ∧
    a.p ^ a.k * 1000 ^ 2 ≤ a.rootHi ^ 2

private instance (a : PowerShared) : Decidable a.valid := by
  unfold PowerShared.valid
  infer_instance

/-- Check the cutoff, Taylor argument, exponential and credit for one endpoint. -/
private def PowerShared.localValid (r : ℕ) (L : ℚ) (a : PowerShared) (b : PowerLocal) : Prop :=
  r ^ 2 ≤ a.p ^ a.k ∧
    let z : ℚ := b.argLo / 1000000000
    let e : ℚ := b.expLo / 1000000000
    let s : ℚ := a.rootHi / 1000
    z ≤ (11 / 10) * (21 / 8 - (a.k * (a.logHi / 1000000000) - 2 * L)) ∧
    z / 17 ≤ 1 / 2 ∧
    b.expLo * Analysis.expTaylorNumerator 1000000000 b.argLo ≤
      (16 : ℕ).factorial * 1000000000 ^ 17 ∧
    (b.credit : ℚ) / 1000000000 ≤ 4 * ((a.logLo / 1000000000) / s) * (z ^ 5 * e / 120)

private instance (r : ℕ) (L : ℚ) (a : PowerShared) (b : PowerLocal) :
    Decidable (a.localValid r L b) := by
  unfold PowerShared.localValid
  infer_instance

/-- Decode a shared base and one endpoint's data into the original row. -/
private def PowerShared.toRow (a : PowerShared) (b : PowerLocal) : PowerRow656 :=
  ⟨a.p, a.k, a.shift, a.logLo, a.logHi, b.argLo, b.expLo, a.rootHi, b.credit⟩

/-- A certified base and a certified endpoint together validate the original row. -/
private theorem PowerShared.toRow_valid {a : PowerShared} {b : PowerLocal} {r : ℕ} {L : ℚ}
    (hs : a.valid) (hl : a.localValid r L b) : (a.toRow b).Valid r L := by
  obtain ⟨hp, hk, hlog, hroot⟩ := hs
  obtain ⟨hcut, harg, ht, he, hc⟩ := hl
  exact ⟨hp, hk, hcut, hlog, hroot, harg, ht, he, hc⟩

/-- Transfer the grouped shared and endpoint checks to the original row list. -/
private theorem paired_power_rows_valid {rows : List (PowerShared × PowerLocal × PowerLocal)}
    {r : ℕ} {L : ℚ} (side : PowerShared × PowerLocal × PowerLocal → PowerLocal)
    (hs : ∀ a ∈ rows, a.1.valid) (hl : ∀ a ∈ rows, a.1.localValid r L (side a)) :
    ∀ a ∈ rows.map (fun row ↦ row.1.toRow (side row)), a.Valid r L := by
  intro a ha
  obtain ⟨row, hr, rfl⟩ := List.mem_map.mp ha
  exact PowerShared.toRow_valid (hs row hr) (hl row hr)


/-- Shared prime-power rows 1 through 16, with both endpoint values. -/
private def powerPairs0 : List (PowerShared × PowerLocal × PowerLocal) :=
  [⟨⟨331, 2, 8, 5802118373, 5802118378, 331000⟩,
      ⟨2826852963, 59198859, 6244055⟩, ⟨2847254964, 58003321, 6341937⟩⟩,
    ⟨⟨337, 2, 8, 5820082928, 5820082933, 337000⟩,
      ⟨2787330942, 61585367, 5964832⟩, ⟨2807732943, 60341633, 6061415⟩⟩,
    ⟨⟨7, 6, 3, 1945910148, 1945910150, 343000⟩,
      ⟨2748506404, 64023413, 1899022⟩, ⟨2768908406, 62730441, 1930761⟩⟩,
    ⟨⟨347, 2, 9, 5849324777, 5849324783, 347000⟩,
      ⟨2722998872, 65677498, 5524702⟩, ⟨2743400873, 64351122, 5618980⟩⟩,
    ⟨⟨349, 2, 9, 5855071919, 5855071925, 349000⟩,
      ⟨2710355159, 66513178, 5440317⟩, ⟨2730757161, 65169925, 5534114⟩⟩,
    ⟨⟨353, 2, 9, 5866468054, 5866468060, 353000⟩,
      ⟨2685283662, 68201843, 5275063⟩, ⟨2705685664, 66824487, 5367883⟩⟩,
    ⟨⟨359, 2, 9, 5883322386, 5883322391, 359000⟩,
      ⟨2648204134, 70778206, 5035745⟩, ⟨2668606135, 69348819, 5127060⟩⟩,
    ⟨⟨19, 4, 4, 2944438978, 2944438981, 361000⟩,
      ⟨2635981878, 71648583, 2479098⟩, ⟨2656383879, 70201619, 2524500⟩⟩,
    ⟨⟨2, 17, 1, 693147180, 693147181, 362039⟩,
      ⟨2629661109, 72102892, 578629⟩, ⟨2650063111, 70646753, 589280⟩⟩,
    ⟨⟨367, 2, 9, 5905361845, 5905361851, 367000⟩,
      ⟨2599717322, 74294575, 4732023⟩, ⟨2620119323, 72794175, 4821266⟩⟩,
    ⟨⟨373, 2, 9, 5921578417, 5921578422, 373000⟩,
      ⟨2564040866, 76992991, 4515265⟩, ⟨2584442867, 75438096, 4602913⟩⟩,
    ⟨⟨379, 2, 9, 5937536202, 5937536208, 379000⟩,
      ⟨2528933737, 79744002, 4307557⟩, ⟨2549335738, 78133549, 4393579⟩⟩,
    ⟨⟨383, 2, 9, 5948034986, 5948034992, 383000⟩,
      ⟨2505836412, 81607311, 4173939⟩, ⟨2526238413, 79959228, 4258863⟩⟩,
    ⟨⟨53, 3, 6, 3970291911, 3970291915, 385846⟩,
      ⟨2489550075, 82947277, 2720781⟩, ⟨2509952076, 81272133, 2776872⟩⟩,
    ⟨⟨389, 2, 9, 5963579341, 5963579346, 389000⟩,
      ⟨2471638833, 84446351, 3980540⟩, ⟨2492040834, 82740933, 4063800⟩⟩,
    ⟨⟨397, 2, 9, 5983936278, 5983936283, 397000⟩,
      ⟨2426853572, 88314269, 3735286⟩, ⟨2447255573, 86530737, 3816297⟩⟩]

/-- Shared prime-power rows 17 through 32, with both endpoint values. -/
private def powerPairs1 : List (PowerShared × PowerLocal × PowerLocal) :=
  [⟨⟨401, 2, 9, 5993961424, 5993961430, 401000⟩,
      ⟨2404798248, 90283708, 3617853⟩, ⟨2425200250, 88460402, 3697730⟩⟩,
    ⟨⟨11, 5, 4, 2397895271, 2397895274, 401312⟩,
      ⟨2403089387, 90438122, 1443537⟩, ⟨2423491389, 88611698, 1475452⟩⟩,
    ⟨⟨409, 2, 9, 6013715153, 6013715159, 409000⟩,
      ⟨2361340044, 94293780, 3392922⟩, ⟨2381742046, 92389490, 3470519⟩⟩,
    ⟨⟨419, 2, 9, 6037870917, 6037870923, 419000⟩,
      ⟨2308197364, 99440344, 3129506⟩, ⟨2328599365, 97432118, 3204236⟩⟩,
    ⟨⟨3, 11, 2, 1098612288, 1098612290, 420889⟩,
      ⟨2298304685, 100428957, 560341⟩, ⟨2318706687, 98400766, 573829⟩⟩,
    ⟨⟨421, 2, 9, 6042632831, 6042632836, 421000⟩,
      ⟨2297721155, 100487578, 3079086⟩, ⟨2318123156, 98458202, 3153241⟩⟩,
    ⟨⟨431, 2, 9, 6066108087, 6066108093, 431000⟩,
      ⟨2246075590, 105813666, 2837757⟩, ⟨2266477591, 103676729, 2909042⟩⟩,
    ⟨⟨433, 2, 9, 6070737725, 6070737731, 433000⟩,
      ⟨2235890386, 106896907, 2791579⟩, ⟨2256292387, 104738093, 2862291⟩⟩,
    ⟨⟨439, 2, 9, 6084499410, 6084499416, 439000⟩,
      ⟨2205614679, 110182777, 2657057⟩, ⟨2226016680, 107957604, 2726053⟩⟩,
    ⟨⟨443, 2, 9, 6093569767, 6093569773, 443000⟩,
      ⟨2185659894, 112403534, 2570630⟩, ⟨2206061895, 110133512, 2638485⟩⟩,
    ⟨⟨449, 2, 9, 6107022885, 6107022890, 449000⟩,
      ⟨2156063036, 115780046, 2445698⟩, ⟨2176465038, 113441835, 2511849⟩⟩,
    ⟨⟨59, 3, 6, 4077537442, 4077537446, 453188⟩,
      ⟨2135639822, 118168958, 1574496⟩, ⟨2156041824, 115782502, 1617808⟩⟩,
    ⟨⟨457, 2, 9, 6124683388, 6124683394, 457000⟩,
      ⟨2117209927, 120366993, 2287563⟩, ⟨2137611929, 117936146, 2351459⟩⟩,
    ⟨⟨461, 2, 9, 6133398040, 6133398046, 461000⟩,
      ⟨2098037693, 122696961, 2211969⟩, ⟨2118439694, 120219060, 2274745⟩⟩,
    ⟨⟨463, 2, 9, 6137727051, 6137727057, 463000⟩,
      ⟨2088513869, 123871087, 2175014⟩, ⟨2108915870, 121369475, 2237232⟩⟩,
    ⟨⟨467, 2, 9, 6146329255, 6146329260, 467000⟩,
      ⟨2069589022, 126237651, 2102747⟩, ⟨2089991024, 123688245, 2163855⟩⟩]

/-- Shared prime-power rows 33 through 48, with both endpoint values. -/
private def powerPairs2 : List (PowerShared × PowerLocal × PowerLocal) :=
  [⟨⟨61, 3, 6, 4110873862, 4110873866, 476426⟩,
      ⟨2025629636, 131910761, 1293891⟩, ⟨2046031638, 129246785, 1332904⟩⟩,
    ⟨⟨479, 2, 9, 6171700595, 6171700600, 479000⟩,
      ⟨2013772074, 133484211, 1898582⟩, ⟨2034174076, 130788459, 1956401⟩⟩,
    ⟨⟨487, 2, 9, 6188264120, 6188264126, 487000⟩,
      ⟨1977332317, 138438053, 1772443⟩, ⟨1997734318, 135642257, 1828109⟩⟩,
    ⟨⟨491, 2, 9, 6196444125, 6196444130, 491000⟩,
      ⟨1959336308, 140951938, 1712205⟩, ⟨1979738310, 138105373, 1766807⟩⟩,
    ⟨⟨499, 2, 9, 6212606093, 6212606098, 499000⟩,
      ⟨1923779979, 146053836, 1597136⟩, ⟨1944181980, 143104237, 1649639⟩⟩,
    ⟨⟨503, 2, 9, 6220590167, 6220590173, 503000⟩,
      ⟨1906215014, 148641930, 1542208⟩, ⟨1926617015, 145640064, 1593676⟩⟩,
    ⟨⟨509, 2, 9, 6232448014, 6232448019, 509000⟩,
      ⟨1880127752, 152570613, 1462942⟩, ⟨1900529754, 149489405, 1512876⟩⟩,
    ⟨⟨2, 18, 1, 693147180, 693147181, 512000⟩,
      ⟨1867199210, 154555934, 158297⟩, ⟨1887601212, 151434633, 163761⟩⟩,
    ⟨⟨521, 2, 9, 6255750039, 6255750044, 521000⟩,
      ⟨1828863297, 160596014, 1315107⟩, ⟨1849265299, 157352731, 1362042⟩⟩,
    ⟨⟨523, 2, 9, 6259581461, 6259581467, 523000⟩,
      ⟨1820434167, 161955419, 1291792⟩, ⟨1840836168, 158684683, 1338237⟩⟩,
    ⟨⟨23, 4, 5, 3135494214, 3135494218, 529000⟩,
      ⟨1795338835, 166071172, 612005⟩, ⟨1815740836, 162717316, 634500⟩⟩,
    ⟨⟨541, 2, 9, 6293419276, 6293419282, 541000⟩,
      ⟨1745990974, 174472006, 1097751⟩, ⟨1766392975, 170948493, 1139908⟩⟩,
    ⟨⟨547, 2, 9, 6304448800, 6304448805, 547000⟩,
      ⟨1721726023, 178757342, 1039016⟩, ⟨1742128025, 175147285, 1079797⟩⟩,
    ⟨⟨67, 3, 6, 4204692617, 4204692621, 548419⟩,
      ⟨1716027745, 179778858, 683692⟩, ⟨1736429746, 176148173, 710664⟩⟩,
    ⟨⟨557, 2, 9, 6322565237, 6322565243, 557000⟩,
      ⟨1681869860, 186025808, 947222⟩, ⟨1702271861, 182268963, 985766⟩⟩,
    ⟨⟨563, 2, 9, 6333279625, 6333279631, 563000⟩,
      ⟨1658298206, 190462832, 895617⟩, ⟨1678700207, 186616381, 932855⟩⟩]

/-- Shared prime-power rows 49 through 64, with both endpoint values. -/
private def powerPairs3 : List (PowerShared × PowerLocal × PowerLocal) :=
  [⟨⟨569, 2, 9, 6343880431, 6343880437, 569000⟩,
      ⟨1634976433, 194956965, 846481⟩, ⟨1655378434, 191019753, 882442⟩⟩,
    ⟨⟨571, 2, 9, 6347389207, 6347389212, 571000⟩,
      ⟨1627257128, 196467721, 830634⟩, ⟨1647659129, 192499999, 866174⟩⟩,
    ⟨⟨577, 2, 9, 6357842264, 6357842269, 577000⟩,
      ⟨1604260402, 201038187, 784631⟩, ⟨1624662404, 196978163, 818929⟩⟩,
    ⟨⟨587, 2, 9, 6375024817, 6375024822, 587000⟩,
      ⟨1566458786, 208783220, 712874⟩, ⟨1586860787, 204566783, 745163⟩⟩,
    ⟨⟨593, 2, 9, 6385194396, 6385194402, 593000⟩,
      ⟨1544085710, 213506989, 672616⟩, ⟨1564487711, 209195154, 703737⟩⟩,
    ⟨⟨71, 3, 6, 4262679875, 4262679879, 598257⟩,
      ⟨1524669793, 217692928, 425987⟩, ⟨1545071795, 213296557, 446067⟩⟩,
    ⟨⟨599, 2, 9, 6395261595, 6395261601, 599000⟩,
      ⟨1521937872, 218288461, 634345⟩, ⟨1542339873, 213880063, 664325⟩⟩,
    ⟨⟨601, 2, 9, 6398594932, 6398594937, 601000⟩,
      ⟨1514604533, 219895128, 622014⟩, ⟨1535006534, 215454283, 651621⟩⟩,
    ⟨⟨607, 2, 9, 6408528788, 6408528794, 607000⟩,
      ⟨1492750047, 224753721, 586260⟩, ⟨1513152049, 220214755, 614762⟩⟩,
    ⟨⟨13, 5, 4, 2564949356, 2564949359, 609339⟩,
      ⟨1484291920, 226662779, 229126⟩, ⟨1504693921, 222085259, 240358⟩⟩,
    ⟨⟨613, 2, 9, 6418364933, 6418364939, 613000⟩,
      ⟨1471110528, 229670288, 552298⟩, ⟨1491512530, 225032030, 579724⟩⟩,
    ⟨⟨617, 2, 9, 6424869021, 6424869027, 617000⟩,
      ⟨1456801535, 232980263, 530614⟩, ⟨1477203536, 228275159, 557337⟩⟩,
    ⟨⟨619, 2, 9, 6428105270, 6428105275, 619000⟩,
      ⟨1449681789, 234644942, 520050⟩, ⟨1470083791, 229906220, 546427⟩⟩,
    ⟨⟨73, 3, 6, 4290459439, 4290459443, 623713⟩,
      ⟨1432997232, 238592731, 330583⟩, ⟨1453399234, 233774282, 347631⟩⟩,
    ⟨⟨5, 8, 2, 1609437911, 1609437913, 625000⟩,
      ⟨1428459760, 239677799, 122360⟩, ⟨1448861761, 234837437, 128698⟩⟩,
    ⟨⟨631, 2, 9, 6447305860, 6447305865, 631000⟩,
      ⟨1407440491, 244768970, 460398⟩, ⟨1427842493, 239825790, 484758⟩⟩]

/-- Shared prime-power rows 65 through 80, with both endpoint values. -/
private def powerPairs4 : List (PowerShared × PowerLocal × PowerLocal) :=
  [⟨⟨641, 2, 9, 6463029454, 6463029460, 641000⟩,
      ⟨1372848582, 253384145, 415288⟩, ⟨1393250584, 248266978, 438048⟩⟩,
    ⟨⟨643, 2, 9, 6466144721, 6466144727, 643000⟩,
      ⟨1365994995, 255126699, 406737⟩, ⟨1386396996, 249974342, 429187⟩⟩,
    ⟨⟨647, 2, 9, 6472346292, 6472346297, 647000⟩,
      ⟨1352351541, 258631362, 390090⟩, ⟨1372753542, 253408227, 411926⟩⟩,
    ⟨⟨653, 2, 9, 6481577126, 6481577132, 653000⟩,
      ⟨1332043704, 263937300, 366217⟩, ⟨1352445705, 258607010, 387155⟩⟩,
    ⟨⟨659, 2, 9, 6490723532, 6490723537, 659000⟩,
      ⟨1311921613, 269302064, 343609⟩, ⟨1332323614, 263863431, 363675⟩⟩,
    ⟨⟨661, 2, 9, 6493753837, 6493753843, 661000⟩,
      ⟨1305254940, 271103411, 336344⟩, ⟨1325656941, 265628399, 356125⟩⟩,
    ⟨⟨673, 2, 9, 6511745327, 6511745332, 673000⟩,
      ⟨1265673664, 282049225, 295457⟩, ⟨1286075665, 276353160, 313587⟩⟩,
    ⟨⟨677, 2, 9, 6517671270, 6517671276, 677000⟩,
      ⟨1252636587, 285750396, 282810⟩, ⟨1273038588, 279979585, 300411⟩⟩,
    ⟨⟨683, 2, 10, 6526494856, 6526494862, 683000⟩,
      ⟨1233224698, 291351540, 264707⟩, ⟨1253626699, 285467612, 281537⟩⟩,
    ⟨⟨691, 2, 10, 6538139821, 6538139827, 691000⟩,
      ⟨1207605775, 298912086, 242116⟩, ⟨1228007776, 292875470, 257954⟩⟩,
    ⟨⟨701, 2, 10, 6552507884, 6552507890, 701000⟩,
      ⟨1175996036, 308511538, 216206⟩, ⟨1196398038, 302281058, 230864⟩⟩,
    ⟨⟨79, 3, 6, 4369447850, 4369447854, 702168⟩,
      ⟨1172335476, 309642932, 142227⟩, ⟨1192737477, 303389604, 151911⟩⟩,
    ⟨⟨709, 2, 10, 6563855523, 6563855529, 709000⟩,
      ⟨1151031230, 316310412, 197215⟩, ⟨1171433232, 309922432, 210975⟩⟩,
    ⟨⟨719, 2, 10, 6577861355, 6577861361, 719000⟩,
      ⟨1120218400, 326208542, 175486⟩, ⟨1140620401, 319620667, 188180⟩⟩,
    ⟨⟨2, 19, 1, 693147180, 693147181, 724078⟩,
      ⟨1104737311, 331297899, 17395⟩, ⟨1125139313, 324607242, 18677⟩⟩,
    ⟨⟨727, 2, 10, 6588926474, 6588926480, 727000⟩,
      ⟨1095875138, 334246966, 159599⟩, ⟨1116277140, 327496752, 171485⟩⟩]

/-- Shared prime-power rows 81 through 96, with both endpoint values. -/
private def powerPairs5 : List (PowerShared × PowerLocal × PowerLocal) :=
  [⟨⟨3, 12, 2, 1098612288, 1098612290, 729000⟩,
      ⟨1089831166, 336273263, 25970⟩, ⟨1110233168, 329482127, 27918⟩⟩,
    ⟨⟨733, 2, 10, 6597145699, 6597145705, 733000⟩,
      ⟨1077792843, 340345894, 148500⟩, ⟨1098194845, 333472510, 159804⟩⟩,
    ⟨⟨739, 2, 10, 6605297918, 6605297924, 739000⟩,
      ⟨1059857961, 346505024, 138062⟩, ⟨1080259963, 339507254, 148804⟩⟩,
    ⟨⟨743, 2, 10, 6610696042, 6610696048, 743000⟩,
      ⟨1047982089, 350644605, 131453⟩, ⟨1068384090, 343563236, 141834⟩⟩,
    ⟨⟨751, 2, 10, 6621405649, 6621405655, 751000⟩,
      ⟨1024420953, 359004285, 119036⟩, ⟨1044822955, 351754090, 128718⟩⟩,
    ⟨⟨83, 3, 6, 4418840606, 4418840610, 756166⟩,
      ⟨1009339381, 364459669, 74371⟩, ⟨1029741383, 357099300, 80537⟩⟩,
    ⟨⟨757, 2, 10, 6629363250, 6629363256, 757000⟩,
      ⟨1006914231, 365344611, 110387⟩, ⟨1027316232, 357966371, 119568⟩⟩,
    ⟨⟨761, 2, 10, 6634633355, 6634633361, 761000⟩,
      ⟨995320000, 369605151, 104921⟩, ⟨1015722001, 362140869, 113779⟩⟩,
    ⟨⟨769, 2, 10, 6645090966, 6645090972, 769000⟩,
      ⟨972313256, 378207135, 94670⟩, ⟨992715257, 370569133, 102907⟩⟩,
    ⟨⟨773, 2, 10, 6650279045, 6650279051, 773000⟩,
      ⟨960899482, 382548635, 89870⟩, ⟨981301483, 374822955, 97808⟩⟩,
    ⟨⟨787, 2, 10, 6668228245, 6668228251, 787000⟩,
      ⟨921411242, 397957030, 74648⟩, ⟨941813243, 389920173, 81604⟩⟩,
    ⟨⟨797, 2, 10, 6680854676, 6680854682, 797000⟩,
      ⟨893633094, 409166508, 65155⟩, ⟨914035095, 400903273, 71467⟩⟩,
    ⟨⟨809, 2, 10, 6695798914, 6695798920, 809000⟩,
      ⟨860755770, 422842389, 55120⟩, ⟨881157772, 414302965, 60718⟩⟩,
    ⟨⟨811, 2, 10, 6698268051, 6698268057, 811000⟩,
      ⟨855323669, 425145562, 53580⟩, ⟨875725670, 416559625, 59066⟩⟩,
    ⟨⟨821, 2, 10, 6710523106, 6710523112, 821000⟩,
      ⟨828362548, 436763880, 46413⟩, ⟨848764549, 427943308, 51358⟩⟩,
    ⟨⟨823, 2, 10, 6712956198, 6712956204, 823000⟩,
      ⟨823009745, 439108060, 45080⟩, ⟨843411747, 430240146, 49923⟩⟩]

/-- Shared prime-power rows 97 through 112, with both endpoint values. -/
private def powerPairs6 : List (PowerShared × PowerLocal × PowerLocal) :=
  [⟨⟨827, 2, 10, 6717804692, 6717804698, 827000⟩,
      ⟨812343059, 443816957, 42511⟩, ⟨832745060, 434853946, 47152⟩⟩,
    ⟨⟨829, 2, 10, 6720220152, 6720220158, 829000⟩,
      ⟨807029047, 446181683, 41272⟩, ⟨827431048, 437170916, 45816⟩⟩,
    ⟨⟨839, 2, 10, 6732210703, 6732210709, 839000⟩,
      ⟨780649834, 458108220, 35524⟩, ⟨801051836, 448856592, 39599⟩⟩,
    ⟨⟨89, 3, 7, 4488636367, 4488636372, 839625⟩,
      ⟨779013367, 458858512, 23459⟩, ⟨799415368, 449591733, 26157⟩⟩,
    ⟨⟨29, 4, 5, 3367295828, 3367295832, 841000⟩,
      ⟨775411733, 460514133, 17229⟩, ⟨795813735, 451213916, 19222⟩⟩,
    ⟨⟨853, 2, 10, 6748759544, 6748759550, 853000⟩,
      ⟨744242384, 475094102, 28609⟩, ⟨764644386, 465499439, 32090⟩⟩,
    ⟨⟨857, 2, 10, 6753437915, 6753437921, 857000⟩,
      ⟨733949968, 480009219, 26853⟩, ⟨754351969, 470315294, 30177⟩⟩,
    ⟨⟨859, 2, 10, 6755768919, 6755768925, 859000⟩,
      ⟨728821759, 482477129, 26010⟩, ⟨749223761, 472733364, 29257⟩⟩,
    ⟨⟨863, 2, 10, 6760414688, 6760414694, 863000⟩,
      ⟨718601067, 487433666, 24389⟩, ⟨739003069, 477589802, 27487⟩⟩,
    ⟨⟨877, 2, 10, 6776506989, 6776506995, 877000⟩,
      ⟨683198005, 504999416, 19360⟩, ⟨703600007, 494800807, 21975⟩⟩,
    ⟨⟨881, 2, 10, 6781057623, 6781057629, 881000⟩,
      ⟨673186610, 510080557, 18093⟩, ⟨693588612, 499779332, 20582⟩⟩,
    ⟨⟨883, 2, 10, 6783325198, 6783325204, 883000⟩,
      ⟨668197945, 512631536, 17486⟩, ⟨688599947, 502278793, 19913⟩⟩,
    ⟨⟨887, 2, 10, 6787844979, 6787844985, 887000⟩,
      ⟨658254427, 517754324, 16322⟩, ⟨678656429, 507298125, 18629⟩⟩,
    ⟨⟨907, 2, 10, 6810142447, 6810142453, 907000⟩,
      ⟨609199998, 543785724, 11419⟩, ⟨629601999, 532803815, 13192⟩⟩,
    ⟨⟨7, 7, 3, 1945910148, 1945910150, 907493⟩,
      ⟨608005239, 544435805, 3233⟩, ⟨628407241, 533440767, 3736⟩⟩,
    ⟨⟨911, 2, 10, 6814542894, 6814542900, 911000⟩,
      ⟨599519014, 549075670, 10603⟩, ⟨619921016, 537986928, 12281⟩⟩]

/-- Shared prime-power rows 113 through 128, with both endpoint values. -/
private def powerPairs7 : List (PowerShared × PowerLocal × PowerLocal) :=
  [⟨⟨919, 2, 10, 6823286119, 6823286125, 919000⟩,
      ⟨580283919, 559739423, 9114⟩, ⟨600685921, 548435323, 10614⟩⟩,
    ⟨⟨929, 2, 10, 6834108736, 6834108742, 929000⟩,
      ⟨556474162, 573226609, 7500⟩, ⟨576876163, 561650132, 8798⟩⟩,
    ⟨⟨937, 2, 10, 6842683279, 6842683285, 937000⟩,
      ⟨537610167, 584142588, 6385⟩, ⟨558012169, 572345660, 7537⟩⟩,
    ⟨⟨941, 2, 10, 6846943136, 6846943142, 941000⟩,
      ⟨528238482, 589642721, 5881⟩, ⟨548640483, 577734716, 6965⟩⟩,
    ⟨⟨947, 2, 10, 6853299090, 6853299096, 947000⟩,
      ⟨514255383, 597945669, 5187⟩, ⟨534657384, 585869984, 6174⟩⟩,
    ⟨⟨953, 2, 10, 6859614901, 6859614907, 953000⟩,
      ⟨500360599, 606311984, 4562⟩, ⟨520762600, 594067339, 5459⟩⟩,
    ⟨⟨97, 3, 7, 4574710976, 4574710981, 955340⟩,
      ⟨494967157, 609590927, 2890⟩, ⟨515369158, 597280063, 3466⟩⟩,
    ⟨⟨31, 4, 5, 3433987203, 3433987206, 961000⟩,
      ⟨481969688, 617565781, 1913⟩, ⟨502371689, 605093862, 2306⟩⟩,
    ⟨⟨967, 2, 10, 6874198492, 6874198498, 967000⟩,
      ⟨468276699, 626080263, 3340⟩, ⟨488678700, 613436392, 4050⟩⟩,
    ⟨⟨971, 2, 10, 6878326465, 6878326471, 971000⟩,
      ⟨459195158, 631791933, 3045⟩, ⟨479597159, 619032713, 3708⟩⟩,
    ⟨⟨977, 2, 10, 6884486649, 6884486655, 977000⟩,
      ⟨445642753, 640412516, 2643⟩, ⟨466044755, 627479200, 3240⟩⟩,
    ⟨⟨983, 2, 10, 6890609117, 6890609123, 983000⟩,
      ⟨432173324, 649096862, 2286⟩, ⟨452575325, 635988164, 2821⟩⟩,
    ⟨⟨991, 2, 10, 6898714531, 6898714537, 991000⟩,
      ⟨414341413, 660775315, 1872⟩, ⟨434743414, 647430767, 2333⟩⟩,
    ⟨⟨997, 2, 10, 6904750767, 6904750773, 997000⟩,
      ⟨401061694, 669608748, 1604⟩, ⟨421463695, 656085807, 2014⟩⟩,
    ⟨⟨1009, 2, 10, 6916715017, 6916715023, 1009000⟩,
      ⟨374740344, 687467760, 1160⟩, ⟨395142345, 673584151, 1482⟩⟩,
    ⟨⟨1013, 2, 10, 6920671501, 6920671507, 1013000⟩,
      ⟨366036079, 693477780, 1037⟩, ⟨386438080, 679472797, 1333⟩⟩]

/-- Shared prime-power rows 129 through 144, with both endpoint values. -/
private def powerPairs8 : List (PowerShared × PowerLocal × PowerLocal) :=
  [⟨⟨101, 3, 7, 4615120515, 4615120519, 1015038⟩,
      ⟨361615681, 696550013, 652⟩, ⟨382017683, 682482984, 841⟩⟩,
    ⟨⟨1019, 2, 10, 6926577030, 6926577036, 1019000⟩,
      ⟨353043915, 702546340, 873⟩, ⟨373445916, 688358214, 1132⟩⟩,
    ⟨⟨1021, 2, 10, 6928537815, 6928537821, 1021000⟩,
      ⟨348730188, 705583479, 823⟩, ⟨369132189, 691334017, 1071⟩⟩,
    ⟨⟨2, 20, 1, 693147180, 693147181, 1024000⟩,
      ⟨342275412, 710152593, 75⟩, ⟨362677414, 695810856, 98⟩⟩,
    ⟨⟨1031, 2, 10, 6938284481, 6938284487, 1031000⟩,
      ⟨327287523, 720876444, 607⟩, ⟨347689524, 706318137, 805⟩⟩,
    ⟨⟨1033, 2, 10, 6940222466, 6940222472, 1033000⟩,
      ⟨323023956, 723956511, 570⟩, ⟨343425957, 709336000, 758⟩⟩,
    ⟨⟨1039, 2, 10, 6946013988, 6946013994, 1039000⟩,
      ⟨310282607, 733239708, 469⟩, ⟨330684609, 718431720, 633⟩⟩,
    ⟨⟨103, 3, 7, 4634728986, 4634728990, 1045336⟩,
      ⟨296907727, 743112578, 253⟩, ⟨317309729, 728105204, 346⟩⟩,
    ⟨⟨1049, 2, 10, 6955592605, 6955592611, 1049000⟩,
      ⟨289209650, 748855191, 334⟩, ⟨309611651, 733731844, 461⟩⟩,
    ⟨⟨1051, 2, 10, 6957497368, 6957497374, 1051000⟩,
      ⟨285019171, 751999837, 312⟩, ⟨305421173, 736812983, 432⟩⟩,
    ⟨⟨1061, 2, 10, 6966967136, 6966967142, 1061000⟩,
      ⟨264185682, 767830954, 216⟩, ⟨284587683, 752324386, 307⟩⟩,
    ⟨⟨1063, 2, 10, 6968850375, 6968850381, 1063000⟩,
      ⟨260042556, 771018773, 200⟩, ⟨280444557, 755447827, 286⟩⟩,
    ⟨⟨1069, 2, 10, 6974478908, 6974478914, 1069000⟩,
      ⟨247659783, 780625480, 158⟩, ⟨268061785, 764860522, 230⟩⟩,
    ⟨⟨1087, 2, 10, 6991176884, 6991176890, 1087000⟩,
      ⟨210924236, 809835420, 72⟩, ⟨231326238, 793480560, 112⟩⟩,
    ⟨⟨1091, 2, 10, 6994849983, 6994849989, 1091000⟩,
      ⟨202843418, 816406065, 59⟩, ⟨223245420, 799918509, 94⟩⟩,
    ⟨⟨1093, 2, 10, 6996681485, 6996681491, 1093000⟩,
      ⟨198814114, 819702250, 54⟩, ⟨219216115, 803148127, 86⟩⟩]

/-- Shared prime-power rows 145 through 160, with both endpoint values. -/
private def powerPairs9 : List (PowerShared × PowerLocal × PowerLocal) :=
  [⟨⟨1097, 2, 10, 7000334457, 7000334463, 1097000⟩,
      ⟨190777576, 826316360, 44⟩, ⟨211179577, 809628663, 72⟩⟩,
    ⟨⟨1103, 2, 10, 7005789016, 7005789022, 1103000⟩,
      ⟨178777546, 836291915, 32⟩, ⟨199179547, 819402758, 54⟩⟩,
    ⟨⟨107, 3, 7, 4672828832, 4672828837, 1106817⟩,
      ⟨171178232, 842671369, 17⟩, ⟨191580233, 825653377, 29⟩⟩,
    ⟨⟨1109, 2, 10, 7011213984, 7011213990, 1109000⟩,
      ⟨166842616, 846332800, 23⟩, ⟨187244618, 829240864, 40⟩⟩,
    ⟨⟨1117, 2, 10, 7018401796, 7018401802, 1117000⟩,
      ⟨151029430, 859822393, 14⟩, ⟨171431431, 842458032, 26⟩⟩,
    ⟨⟨1123, 2, 10, 7023758952, 7023758958, 1123000⟩,
      ⟨139243687, 870015991, 9⟩, ⟨159645688, 852445767, 18⟩⟩,
    ⟨⟨1129, 2, 10, 7029087561, 7029087567, 1129000⟩,
      ⟨127520747, 880275152, 6⟩, ⟨147922748, 862497742, 12⟩⟩,
    ⟨⟨109, 3, 7, 4691347880, 4691347884, 1137994⟩,
      ⟨110065377, 895775570, 1⟩, ⟨130467378, 877685124, 4⟩⟩,
    ⟨⟨1151, 2, 10, 7048386406, 7048386412, 1151000⟩,
      ⟨85063288, 918454155, 0⟩, ⟨105465289, 899905708, 2⟩⟩,
    ⟨⟨1153, 2, 10, 7050122517, 7050122523, 1153000⟩,
      ⟨81243844, 921968847, 0⟩, ⟨101645845, 903349420, 1⟩⟩,
    ⟨⟨1163, 2, 10, 7058758149, 7058758155, 1163000⟩,
      ⟨62245453, 939652218, 0⟩, ⟨82647455, 920675669, 0⟩⟩,
    ⟨⟨1171, 2, 10, 7065613360, 7065613366, 1171000⟩,
      ⟨47163989, 953930950, 0⟩, ⟨67565990, 934666039, 0⟩⟩,
    ⟨⟨1181, 2, 10, 7074116813, 7074116819, 1181000⟩,
      ⟨28456392, 971944677, 0⟩, ⟨48858394, 952315973, 0⟩⟩,
    ⟨⟨1187, 2, 10, 7079184392, 7079184398, 1187000⟩,
      ⟨17307719, 982841199, 0⟩, ⟨37709720, 962992437, 0⟩⟩,
    ⟨⟨17, 5, 4, 2833213343, 2833213346, 1191578⟩,
      ⟨8839991, 991198966, 0⟩, ⟨29241993, 971181416, 0⟩⟩,
    ⟨⟨1193, 2, 10, 7084226419, 7084226425, 1193000⟩,
      ⟨6215259, 993804015, 0⟩, ⟨26617261, 973733856, 0⟩⟩]

/-- Endpoint rows 1 through 16 at radius 322. -/
private def powerRows322_0 : List PowerRow656 :=
  powerPairs0.map fun row ↦ row.1.toRow row.2.1

/-- Endpoint rows 17 through 32 at radius 322. -/
private def powerRows322_1 : List PowerRow656 :=
  powerPairs1.map fun row ↦ row.1.toRow row.2.1

/-- Endpoint rows 33 through 48 at radius 322. -/
private def powerRows322_2 : List PowerRow656 :=
  powerPairs2.map fun row ↦ row.1.toRow row.2.1

/-- Endpoint rows 49 through 64 at radius 322. -/
private def powerRows322_3 : List PowerRow656 :=
  powerPairs3.map fun row ↦ row.1.toRow row.2.1

/-- Endpoint rows 65 through 80 at radius 322. -/
private def powerRows322_4 : List PowerRow656 :=
  powerPairs4.map fun row ↦ row.1.toRow row.2.1

/-- Endpoint rows 81 through 96 at radius 322. -/
private def powerRows322_5 : List PowerRow656 :=
  powerPairs5.map fun row ↦ row.1.toRow row.2.1

/-- Endpoint rows 97 through 112 at radius 322. -/
private def powerRows322_6 : List PowerRow656 :=
  powerPairs6.map fun row ↦ row.1.toRow row.2.1

/-- Endpoint rows 113 through 128 at radius 322. -/
private def powerRows322_7 : List PowerRow656 :=
  powerPairs7.map fun row ↦ row.1.toRow row.2.1

/-- Endpoint rows 129 through 144 at radius 322. -/
private def powerRows322_8 : List PowerRow656 :=
  powerPairs8.map fun row ↦ row.1.toRow row.2.1

/-- Endpoint rows 145 through 160 at radius 322. -/
private def powerRows322_9 : List PowerRow656 :=
  powerPairs9.map fun row ↦ row.1.toRow row.2.1

/-- All endpoint rows at radius 322, in increasing index order. -/
private def powerRows322 : List PowerRow656 :=
  powerRows322_0 ++ powerRows322_1 ++ powerRows322_2 ++ powerRows322_3 ++ powerRows322_4 ++
    powerRows322_5 ++
    powerRows322_6 ++
    powerRows322_7 ++
    powerRows322_8 ++
    powerRows322_9

/-- Endpoint rows 1 through 16 at radius 325. -/
private def powerRows325_0 : List PowerRow656 :=
  powerPairs0.map fun row ↦ row.1.toRow row.2.2

/-- Endpoint rows 17 through 32 at radius 325. -/
private def powerRows325_1 : List PowerRow656 :=
  powerPairs1.map fun row ↦ row.1.toRow row.2.2

/-- Endpoint rows 33 through 48 at radius 325. -/
private def powerRows325_2 : List PowerRow656 :=
  powerPairs2.map fun row ↦ row.1.toRow row.2.2

/-- Endpoint rows 49 through 64 at radius 325. -/
private def powerRows325_3 : List PowerRow656 :=
  powerPairs3.map fun row ↦ row.1.toRow row.2.2

/-- Endpoint rows 65 through 80 at radius 325. -/
private def powerRows325_4 : List PowerRow656 :=
  powerPairs4.map fun row ↦ row.1.toRow row.2.2

/-- Endpoint rows 81 through 96 at radius 325. -/
private def powerRows325_5 : List PowerRow656 :=
  powerPairs5.map fun row ↦ row.1.toRow row.2.2

/-- Endpoint rows 97 through 112 at radius 325. -/
private def powerRows325_6 : List PowerRow656 :=
  powerPairs6.map fun row ↦ row.1.toRow row.2.2

/-- Endpoint rows 113 through 128 at radius 325. -/
private def powerRows325_7 : List PowerRow656 :=
  powerPairs7.map fun row ↦ row.1.toRow row.2.2

/-- Endpoint rows 129 through 144 at radius 325. -/
private def powerRows325_8 : List PowerRow656 :=
  powerPairs8.map fun row ↦ row.1.toRow row.2.2

/-- Endpoint rows 145 through 160 at radius 325. -/
private def powerRows325_9 : List PowerRow656 :=
  powerPairs9.map fun row ↦ row.1.toRow row.2.2

/-- Endpoint rows 161 through 162 at radius 325. -/
private def powerRows325_10 : List PowerRow656 :=
  [⟨1201, 2, 10, 7090909819, 7090909825, 11913781, 988156907, 1201000, 0⟩,
    ⟨113, 3, 7, 4727387816, 4727387821, 11535586, 988530693, 1201207, 0⟩]

/-- All endpoint rows at radius 325, in increasing index order. -/
private def powerRows325 : List PowerRow656 :=
  powerRows325_0 ++ powerRows325_1 ++ powerRows325_2 ++ powerRows325_3 ++ powerRows325_4 ++
    powerRows325_5 ++
    powerRows325_6 ++
    powerRows325_7 ++
    powerRows325_8 ++
    powerRows325_9 ++
    powerRows325_10

/-- Sum the rounded contributions after verifying that the rows give
each index in the selected set exactly once. -/
private theorem power_rows_sum (right : Bool) (rows : Finset PowerRow656) {r : ℕ} {L : ℚ}
    (hr : 0 < (r : ℝ)) (hL : (L : ℝ) ≤ Real.log r) (hrows : ∀ a ∈ rows, a.Valid r L)
    (hset : rows.image (fun a ↦ a.p ^ a.k) ⊆ fixedPowers656 right)
    (hcard : (rows.image (fun a ↦ a.p ^ a.k)).card = rows.card) :
    ((∑ a ∈ rows, a.credit : ℕ) : ℝ) / 1000000000 ≤ fixedPowerGain656 right r := by
  have hinj := Finset.injOn_of_card_image_eq hcard
  have h := Finset.sum_le_sum (fun a ha ↦ PowerRow656.sound a hr hL (hrows a ha))
  rw [← Finset.sum_div, ← Nat.cast_sum] at h
  unfold fixedPowerGain656
  rw [Finset.mul_sum]
  have hb :=
    Finset.sum_le_sum_of_subset_of_nonneg hset (f := fun m ↦
      4 * (quarterKernel656.summand (1 : DirichletCharacter ℂ 1) ((r : ℝ) ^ 2) m).re)
      (fun m _ _ ↦
        mul_nonneg (by norm_num only)
          (quarterKernel656.principal_summand_re_nonneg (sq_pos_of_pos hr) m))
  rw [Finset.sum_image (fun _ ha _ hb he ↦ hinj ha hb he)] at hb
  exact h.trans hb

/-- Certify the common prime-power data in group 0. -/
private theorem powerPairs0_valid : ∀ a ∈ powerPairs0, a.1.valid := by
  decide +kernel

/-- Certify the endpoint-dependent conditions for this group. -/
private theorem powerLocal322_0_valid :
    ∀ a ∈ powerPairs0, a.1.localValid 322 (5774551543 / 1000000000) a.2.1 := by
  decide +kernel

/-- Transfer the certified data to the original endpoint row predicate. -/
private theorem powerRows322_0_valid :
    ∀ a ∈ powerRows322_0, a.Valid 322 (5774551543 / 1000000000) := by
  exact paired_power_rows_valid (fun row ↦ row.2.1) powerPairs0_valid powerLocal322_0_valid

/-- Certify the common prime-power data in group 1. -/
private theorem powerPairs1_valid : ∀ a ∈ powerPairs1, a.1.valid := by
  decide +kernel

/-- Certify the endpoint-dependent conditions for this group. -/
private theorem powerLocal322_1_valid :
    ∀ a ∈ powerPairs1, a.1.localValid 322 (5774551543 / 1000000000) a.2.1 := by
  decide +kernel

/-- Transfer the certified data to the original endpoint row predicate. -/
private theorem powerRows322_1_valid :
    ∀ a ∈ powerRows322_1, a.Valid 322 (5774551543 / 1000000000) := by
  exact paired_power_rows_valid (fun row ↦ row.2.1) powerPairs1_valid powerLocal322_1_valid

/-- Certify the common prime-power data in group 2. -/
private theorem powerPairs2_valid : ∀ a ∈ powerPairs2, a.1.valid := by
  decide +kernel

/-- Certify the endpoint-dependent conditions for this group. -/
private theorem powerLocal322_2_valid :
    ∀ a ∈ powerPairs2, a.1.localValid 322 (5774551543 / 1000000000) a.2.1 := by
  decide +kernel

/-- Transfer the certified data to the original endpoint row predicate. -/
private theorem powerRows322_2_valid :
    ∀ a ∈ powerRows322_2, a.Valid 322 (5774551543 / 1000000000) := by
  exact paired_power_rows_valid (fun row ↦ row.2.1) powerPairs2_valid powerLocal322_2_valid

/-- Certify the common prime-power data in group 3. -/
private theorem powerPairs3_valid : ∀ a ∈ powerPairs3, a.1.valid := by
  decide +kernel

/-- Certify the endpoint-dependent conditions for this group. -/
private theorem powerLocal322_3_valid :
    ∀ a ∈ powerPairs3, a.1.localValid 322 (5774551543 / 1000000000) a.2.1 := by
  decide +kernel

/-- Transfer the certified data to the original endpoint row predicate. -/
private theorem powerRows322_3_valid :
    ∀ a ∈ powerRows322_3, a.Valid 322 (5774551543 / 1000000000) := by
  exact paired_power_rows_valid (fun row ↦ row.2.1) powerPairs3_valid powerLocal322_3_valid

/-- Certify the common prime-power data in group 4. -/
private theorem powerPairs4_valid : ∀ a ∈ powerPairs4, a.1.valid := by
  decide +kernel

/-- Certify the endpoint-dependent conditions for this group. -/
private theorem powerLocal322_4_valid :
    ∀ a ∈ powerPairs4, a.1.localValid 322 (5774551543 / 1000000000) a.2.1 := by
  decide +kernel

/-- Transfer the certified data to the original endpoint row predicate. -/
private theorem powerRows322_4_valid :
    ∀ a ∈ powerRows322_4, a.Valid 322 (5774551543 / 1000000000) := by
  exact paired_power_rows_valid (fun row ↦ row.2.1) powerPairs4_valid powerLocal322_4_valid

/-- Certify the common prime-power data in group 5. -/
private theorem powerPairs5_valid : ∀ a ∈ powerPairs5, a.1.valid := by
  decide +kernel

/-- Certify the endpoint-dependent conditions for this group. -/
private theorem powerLocal322_5_valid :
    ∀ a ∈ powerPairs5, a.1.localValid 322 (5774551543 / 1000000000) a.2.1 := by
  decide +kernel

/-- Transfer the certified data to the original endpoint row predicate. -/
private theorem powerRows322_5_valid :
    ∀ a ∈ powerRows322_5, a.Valid 322 (5774551543 / 1000000000) := by
  exact paired_power_rows_valid (fun row ↦ row.2.1) powerPairs5_valid powerLocal322_5_valid

/-- Certify the common prime-power data in group 6. -/
private theorem powerPairs6_valid : ∀ a ∈ powerPairs6, a.1.valid := by
  decide +kernel

/-- Certify the endpoint-dependent conditions for this group. -/
private theorem powerLocal322_6_valid :
    ∀ a ∈ powerPairs6, a.1.localValid 322 (5774551543 / 1000000000) a.2.1 := by
  decide +kernel

/-- Transfer the certified data to the original endpoint row predicate. -/
private theorem powerRows322_6_valid :
    ∀ a ∈ powerRows322_6, a.Valid 322 (5774551543 / 1000000000) := by
  exact paired_power_rows_valid (fun row ↦ row.2.1) powerPairs6_valid powerLocal322_6_valid

/-- Certify the common prime-power data in group 7. -/
private theorem powerPairs7_valid : ∀ a ∈ powerPairs7, a.1.valid := by
  decide +kernel

/-- Certify the endpoint-dependent conditions for this group. -/
private theorem powerLocal322_7_valid :
    ∀ a ∈ powerPairs7, a.1.localValid 322 (5774551543 / 1000000000) a.2.1 := by
  decide +kernel

/-- Transfer the certified data to the original endpoint row predicate. -/
private theorem powerRows322_7_valid :
    ∀ a ∈ powerRows322_7, a.Valid 322 (5774551543 / 1000000000) := by
  exact paired_power_rows_valid (fun row ↦ row.2.1) powerPairs7_valid powerLocal322_7_valid

/-- Certify the common prime-power data in group 8. -/
private theorem powerPairs8_valid : ∀ a ∈ powerPairs8, a.1.valid := by
  decide +kernel

/-- Certify the endpoint-dependent conditions for this group. -/
private theorem powerLocal322_8_valid :
    ∀ a ∈ powerPairs8, a.1.localValid 322 (5774551543 / 1000000000) a.2.1 := by
  decide +kernel

/-- Transfer the certified data to the original endpoint row predicate. -/
private theorem powerRows322_8_valid :
    ∀ a ∈ powerRows322_8, a.Valid 322 (5774551543 / 1000000000) := by
  exact paired_power_rows_valid (fun row ↦ row.2.1) powerPairs8_valid powerLocal322_8_valid

/-- Certify the common prime-power data in group 9. -/
private theorem powerPairs9_valid : ∀ a ∈ powerPairs9, a.1.valid := by
  decide +kernel

/-- Certify the endpoint-dependent conditions for this group. -/
private theorem powerLocal322_9_valid :
    ∀ a ∈ powerPairs9, a.1.localValid 322 (5774551543 / 1000000000) a.2.1 := by
  decide +kernel

/-- Transfer the certified data to the original endpoint row predicate. -/
private theorem powerRows322_9_valid :
    ∀ a ∈ powerRows322_9, a.Valid 322 (5774551543 / 1000000000) := by
  exact paired_power_rows_valid (fun row ↦ row.2.1) powerPairs9_valid powerLocal322_9_valid

/-- The verified groups cover every row at radius 322. -/
private theorem power_rows_valid_322 :
    ∀ a ∈ powerRows322.toFinset, a.Valid 322 (5774551543 / 1000000000) := by
  intro a ha
  have hm := List.mem_toFinset.mp ha
  unfold powerRows322 at hm
  rcases List.mem_append.mp hm with hm | h
  rotate_left
  · exact powerRows322_9_valid a h
  rcases List.mem_append.mp hm with hm | h
  rotate_left
  · exact powerRows322_8_valid a h
  rcases List.mem_append.mp hm with hm | h
  rotate_left
  · exact powerRows322_7_valid a h
  rcases List.mem_append.mp hm with hm | h
  rotate_left
  · exact powerRows322_6_valid a h
  rcases List.mem_append.mp hm with hm | h
  rotate_left
  · exact powerRows322_5_valid a h
  rcases List.mem_append.mp hm with hm | h
  rotate_left
  · exact powerRows322_4_valid a h
  rcases List.mem_append.mp hm with hm | h
  rotate_left
  · exact powerRows322_3_valid a h
  rcases List.mem_append.mp hm with hm | h
  rotate_left
  · exact powerRows322_2_valid a h
  rcases List.mem_append.mp hm with hm | h
  rotate_left
  · exact powerRows322_1_valid a h
  exact powerRows322_0_valid a hm

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
-- The two finite sets are compared after enumerating the selected prime powers.
/-- The rounded endpoint sum at radius 322 bounds the fourfold
contribution of the fixed prime powers for every radius in [322,325]. -/
theorem fixed_power_gain_322_656 {r : ℝ} (hr : r ∈ Set.Icc 322 325) :
    139723189 / 1000000000 ≤ fixedPowerGain656 false r := by
  have hL :=
    (Analysis.rationalLogIntervalCheck_sound (N := 322) (j := 8) (n := 27) (lo :=
        5774551543 / 1000000000) (hi := 5774551548 / 1000000000) (by decide +kernel)).1
  simp only [Rat.cast_ofNat] at hL
  have h :=
    power_rows_sum false powerRows322.toFinset (by norm_num only) hL power_rows_valid_322
      (by decide +kernel) (by decide +kernel)
  have hc : (∑ a ∈ powerRows322.toFinset, a.credit) = 139723189 := by decide +kernel
  rw [hc, Nat.cast_ofNat] at h
  exact h.trans (fixed_power_gain_left_656 false hr)

/-- Certify the endpoint-dependent conditions for this group. -/
private theorem powerLocal325_0_valid :
    ∀ a ∈ powerPairs0, a.1.localValid 325 (5783825180 / 1000000000) a.2.2 := by
  decide +kernel

/-- Transfer the certified data to the original endpoint row predicate. -/
private theorem powerRows325_0_valid :
    ∀ a ∈ powerRows325_0, a.Valid 325 (5783825180 / 1000000000) := by
  exact paired_power_rows_valid (fun row ↦ row.2.2) powerPairs0_valid powerLocal325_0_valid

/-- Certify the endpoint-dependent conditions for this group. -/
private theorem powerLocal325_1_valid :
    ∀ a ∈ powerPairs1, a.1.localValid 325 (5783825180 / 1000000000) a.2.2 := by
  decide +kernel

/-- Transfer the certified data to the original endpoint row predicate. -/
private theorem powerRows325_1_valid :
    ∀ a ∈ powerRows325_1, a.Valid 325 (5783825180 / 1000000000) := by
  exact paired_power_rows_valid (fun row ↦ row.2.2) powerPairs1_valid powerLocal325_1_valid

/-- Certify the endpoint-dependent conditions for this group. -/
private theorem powerLocal325_2_valid :
    ∀ a ∈ powerPairs2, a.1.localValid 325 (5783825180 / 1000000000) a.2.2 := by
  decide +kernel

/-- Transfer the certified data to the original endpoint row predicate. -/
private theorem powerRows325_2_valid :
    ∀ a ∈ powerRows325_2, a.Valid 325 (5783825180 / 1000000000) := by
  exact paired_power_rows_valid (fun row ↦ row.2.2) powerPairs2_valid powerLocal325_2_valid

/-- Certify the endpoint-dependent conditions for this group. -/
private theorem powerLocal325_3_valid :
    ∀ a ∈ powerPairs3, a.1.localValid 325 (5783825180 / 1000000000) a.2.2 := by
  decide +kernel

/-- Transfer the certified data to the original endpoint row predicate. -/
private theorem powerRows325_3_valid :
    ∀ a ∈ powerRows325_3, a.Valid 325 (5783825180 / 1000000000) := by
  exact paired_power_rows_valid (fun row ↦ row.2.2) powerPairs3_valid powerLocal325_3_valid

/-- Certify the endpoint-dependent conditions for this group. -/
private theorem powerLocal325_4_valid :
    ∀ a ∈ powerPairs4, a.1.localValid 325 (5783825180 / 1000000000) a.2.2 := by
  decide +kernel

/-- Transfer the certified data to the original endpoint row predicate. -/
private theorem powerRows325_4_valid :
    ∀ a ∈ powerRows325_4, a.Valid 325 (5783825180 / 1000000000) := by
  exact paired_power_rows_valid (fun row ↦ row.2.2) powerPairs4_valid powerLocal325_4_valid

/-- Certify the endpoint-dependent conditions for this group. -/
private theorem powerLocal325_5_valid :
    ∀ a ∈ powerPairs5, a.1.localValid 325 (5783825180 / 1000000000) a.2.2 := by
  decide +kernel

/-- Transfer the certified data to the original endpoint row predicate. -/
private theorem powerRows325_5_valid :
    ∀ a ∈ powerRows325_5, a.Valid 325 (5783825180 / 1000000000) := by
  exact paired_power_rows_valid (fun row ↦ row.2.2) powerPairs5_valid powerLocal325_5_valid

/-- Certify the endpoint-dependent conditions for this group. -/
private theorem powerLocal325_6_valid :
    ∀ a ∈ powerPairs6, a.1.localValid 325 (5783825180 / 1000000000) a.2.2 := by
  decide +kernel

/-- Transfer the certified data to the original endpoint row predicate. -/
private theorem powerRows325_6_valid :
    ∀ a ∈ powerRows325_6, a.Valid 325 (5783825180 / 1000000000) := by
  exact paired_power_rows_valid (fun row ↦ row.2.2) powerPairs6_valid powerLocal325_6_valid

/-- Certify the endpoint-dependent conditions for this group. -/
private theorem powerLocal325_7_valid :
    ∀ a ∈ powerPairs7, a.1.localValid 325 (5783825180 / 1000000000) a.2.2 := by
  decide +kernel

/-- Transfer the certified data to the original endpoint row predicate. -/
private theorem powerRows325_7_valid :
    ∀ a ∈ powerRows325_7, a.Valid 325 (5783825180 / 1000000000) := by
  exact paired_power_rows_valid (fun row ↦ row.2.2) powerPairs7_valid powerLocal325_7_valid

/-- Certify the endpoint-dependent conditions for this group. -/
private theorem powerLocal325_8_valid :
    ∀ a ∈ powerPairs8, a.1.localValid 325 (5783825180 / 1000000000) a.2.2 := by
  decide +kernel

/-- Transfer the certified data to the original endpoint row predicate. -/
private theorem powerRows325_8_valid :
    ∀ a ∈ powerRows325_8, a.Valid 325 (5783825180 / 1000000000) := by
  exact paired_power_rows_valid (fun row ↦ row.2.2) powerPairs8_valid powerLocal325_8_valid

/-- Certify the endpoint-dependent conditions for this group. -/
private theorem powerLocal325_9_valid :
    ∀ a ∈ powerPairs9, a.1.localValid 325 (5783825180 / 1000000000) a.2.2 := by
  decide +kernel

/-- Transfer the certified data to the original endpoint row predicate. -/
private theorem powerRows325_9_valid :
    ∀ a ∈ powerRows325_9, a.Valid 325 (5783825180 / 1000000000) := by
  exact paired_power_rows_valid (fun row ↦ row.2.2) powerPairs9_valid powerLocal325_9_valid

/-- Check the final two rows at radius 325. -/
private theorem powerRows325_10_valid :
    ∀ a ∈ powerRows325_10, a.Valid 325 (5783825180 / 1000000000) := by
  decide +kernel

/-- The verified groups cover every row at radius 325. -/
private theorem power_rows_valid_325 :
    ∀ a ∈ powerRows325.toFinset, a.Valid 325 (5783825180 / 1000000000) := by
  intro a ha
  have hm := List.mem_toFinset.mp ha
  unfold powerRows325 at hm
  rcases List.mem_append.mp hm with hm | h
  rotate_left
  · exact powerRows325_10_valid a h
  rcases List.mem_append.mp hm with hm | h
  rotate_left
  · exact powerRows325_9_valid a h
  rcases List.mem_append.mp hm with hm | h
  rotate_left
  · exact powerRows325_8_valid a h
  rcases List.mem_append.mp hm with hm | h
  rotate_left
  · exact powerRows325_7_valid a h
  rcases List.mem_append.mp hm with hm | h
  rotate_left
  · exact powerRows325_6_valid a h
  rcases List.mem_append.mp hm with hm | h
  rotate_left
  · exact powerRows325_5_valid a h
  rcases List.mem_append.mp hm with hm | h
  rotate_left
  · exact powerRows325_4_valid a h
  rcases List.mem_append.mp hm with hm | h
  rotate_left
  · exact powerRows325_3_valid a h
  rcases List.mem_append.mp hm with hm | h
  rotate_left
  · exact powerRows325_2_valid a h
  rcases List.mem_append.mp hm with hm | h
  rotate_left
  · exact powerRows325_1_valid a h
  exact powerRows325_0_valid a hm

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
-- The two finite sets are compared after enumerating the selected prime powers.
/-- The rounded endpoint sum at radius 325 bounds the fourfold
contribution of the fixed prime powers for every radius in [325,328]. -/
theorem fixed_power_gain_325_656 {r : ℝ} (hr : r ∈ Set.Icc 325 328) :
    143458466 / 1000000000 ≤ fixedPowerGain656 true r := by
  have hL :=
    (Analysis.rationalLogIntervalCheck_sound (N := 325) (j := 8) (n := 27) (lo :=
        5783825180 / 1000000000) (hi := 5783825185 / 1000000000) (by decide +kernel)).1
  simp only [Rat.cast_ofNat] at hL
  have h :=
    power_rows_sum true powerRows325.toFinset (by norm_num only) hL power_rows_valid_325
      (by decide +kernel) (by decide +kernel)
  have hc : (∑ a ∈ powerRows325.toFinset, a.credit) = 143458466 := by decide +kernel
  rw [hc, Nat.cast_ofNat] at h
  exact h.trans (fixed_power_gain_left_656 true hr)

end PseudoPrime.PrimeTestBounds.MillerRabin
