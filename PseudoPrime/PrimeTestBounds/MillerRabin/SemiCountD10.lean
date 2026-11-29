/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.WeightedPrimeTable

/-! # Weighted count certificates at scale 10 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The empty supply gives one product for each budget. -/
private def row0 : Array ℕ := Array.replicate 123 1

/-- The base row agrees with the weighted count of the empty supply. -/
private theorem sound0 (h : ℕ) (hh : h ≤ 122) :
    row0.getD h 0 = weightedPrimeCount id [] h := by
  exact weightedPrimeTableCheck_sound 122 [] row0 [] (by decide +kernel) h hh

/-- The cumulative counts after including the prime 2. -/
private def row2 : Array ℕ :=
  #[1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4,
    5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8,
    9, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 12,
    12, 12, 12, 12, 12, 12, 13, 13, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 15,
    15, 15, 15, 15, 15, 15, 16, 16, 16, 16, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 18,
    18, 18, 18]

/-- The recurrence for the row at prime 2 gives the weighted count. -/
private theorem sound2 (h : ℕ) (hh : h ≤ 122) :
    row2.getD h 0 = weightedPrimeCount id
      [7] h := by
  exact weightedPrimeRow_correct 7 122 _ row0 row2 (by decide +kernel) sound0 h hh

/-- The cumulative counts after including the prime 3. -/
private def row3 : Array ℕ :=
  #[1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 6, 7, 7, 7, 8, 8, 8,
    9, 10, 10, 10, 11, 12, 12, 13, 14, 14, 14, 15, 16, 16, 17, 18, 19, 19, 20, 21, 21,
    22, 23, 24, 24, 25, 26, 27, 28, 29, 30, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40,
    41, 42, 43, 44, 45, 46, 47, 49, 50, 51, 52, 53, 54, 55, 57, 58, 59, 60, 62, 63, 64,
    66, 67, 68, 69, 71, 72, 73, 75, 77, 78, 79, 81, 82, 83, 85, 87, 88, 89, 91, 93, 94,
    96, 98, 99, 100, 102, 104, 105, 107, 109, 111, 112]

/-- The recurrence for the row at prime 3 gives the weighted count. -/
private theorem sound3 (h : ℕ) (hh : h ≤ 122) :
    row3.getD h 0 = weightedPrimeCount id
      [11, 7] h := by
  exact weightedPrimeRow_correct 11 122 _ row2 row3 (by decide +kernel) sound2 h hh

/-- The cumulative counts after including the prime 5. -/
private def row5 : Array ℕ :=
  #[1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4, 5, 6, 6, 6, 7, 8, 8, 9, 10, 10,
    10, 12, 13, 13, 14, 15, 16, 17, 19, 20, 20, 21, 23, 24, 25, 27, 28, 29, 31, 33, 34,
    35, 37, 39, 41, 43, 45, 46, 48, 51, 53, 55, 57, 59, 61, 64, 67, 69, 71, 74, 77, 80,
    83, 86, 88, 91, 95, 98, 101, 104, 108, 111, 115, 119, 122, 125, 129, 134, 138, 142,
    146, 150, 154, 159, 164, 168, 172, 177, 182, 187, 192, 197, 202, 207, 213, 219,
    224, 229, 235, 241, 247, 253, 259, 265, 271, 278, 285, 291, 297, 304, 311, 318,
    326, 333, 340, 347]

/-- The recurrence for the row at prime 5 gives the weighted count. -/
private theorem sound5 (h : ℕ) (hh : h ≤ 122) :
    row5.getD h 0 = weightedPrimeCount id
      [17, 11, 7] h := by
  exact weightedPrimeRow_correct 17 122 _ row3 row5 (by decide +kernel) sound3 h hh

/-- The cumulative counts after including the prime 7. -/
private def row7 : Array ℕ :=
  #[1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4, 5, 6, 6, 7, 8, 9, 9, 10, 11, 11,
    12, 14, 15, 15, 17, 18, 19, 21, 23, 24, 25, 27, 29, 31, 33, 36, 37, 39, 42, 44, 46,
    49, 52, 54, 58, 61, 64, 67, 71, 75, 78, 82, 86, 90, 94, 100, 104, 108, 113, 118,
    123, 129, 135, 140, 146, 152, 159, 165, 172, 179, 186, 193, 201, 209, 216, 225,
    233, 242, 251, 260, 269, 279, 289, 299, 310, 320, 331, 342, 354, 366, 378, 390,
    403, 416, 429, 444, 457, 471, 486, 501, 516, 532, 548, 564, 581, 598, 616, 633,
    651, 670, 689, 708, 729, 749, 769, 791]

/-- The recurrence for the row at prime 7 gives the weighted count. -/
private theorem sound7 (h : ℕ) (hh : h ≤ 122) :
    row7.getD h 0 = weightedPrimeCount id
      [20, 17, 11, 7] h := by
  exact weightedPrimeRow_correct 20 122 _ row5 row7 (by decide +kernel) sound5 h hh

/-- The cumulative counts after including the prime 11. -/
private def row11 : Array ℕ :=
  #[1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4, 5, 6, 6, 7, 8, 9, 9, 11, 12, 12,
    13, 15, 16, 16, 19, 20, 21, 23, 26, 27, 28, 31, 33, 35, 38, 42, 43, 46, 50, 53, 55,
    60, 64, 66, 71, 76, 80, 83, 90, 95, 99, 105, 112, 117, 122, 131, 137, 143, 151,
    160, 166, 175, 185, 193, 201, 212, 223, 231, 243, 255, 266, 276, 291, 304, 315,
    330, 345, 359, 373, 391, 406, 422, 440, 459, 476, 495, 516, 535, 555, 578, 601,
    621, 646, 671, 695, 720, 748, 775, 801, 831, 861, 891, 921, 955, 987, 1020, 1056,
    1092, 1127, 1165, 1205, 1243, 1284, 1327, 1370, 1412]

/-- The recurrence for the row at prime 11 gives the weighted count. -/
private theorem sound11 (h : ℕ) (hh : h ≤ 122) :
    row11.getD h 0 = weightedPrimeCount id
      [24, 20, 17, 11, 7] h := by
  exact weightedPrimeRow_correct 24 122 _ row7 row11 (by decide +kernel) sound7 h hh

/-- The cumulative counts after including the prime 13. -/
private def row13 : Array ℕ :=
  #[1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4, 5, 6, 6, 7, 8, 9, 9, 11, 12, 13,
    14, 16, 17, 17, 20, 21, 23, 25, 28, 29, 31, 34, 36, 39, 42, 46, 48, 52, 56, 60, 63,
    69, 73, 77, 83, 89, 94, 99, 107, 112, 119, 126, 135, 142, 150, 160, 168, 177, 187,
    199, 208, 221, 233, 245, 257, 272, 286, 300, 316, 332, 349, 365, 385, 403, 422,
    442, 464, 485, 508, 533, 556, 582, 608, 636, 663, 694, 724, 756, 788, 823, 858,
    893, 932, 971, 1011, 1052, 1097, 1140, 1186, 1234, 1283, 1333, 1385, 1440, 1495,
    1553, 1612, 1674, 1735, 1801, 1868, 1937, 2008, 2083, 2158, 2235]

/-- The recurrence for the row at prime 13 gives the weighted count. -/
private theorem sound13 (h : ℕ) (hh : h ≤ 122) :
    row13.getD h 0 = weightedPrimeCount id
      [26, 24, 20, 17, 11, 7] h := by
  exact weightedPrimeRow_correct 26 122 _ row11 row13 (by decide +kernel) sound11 h hh

/-- The cumulative counts after including the prime 17. -/
private def row17 : Array ℕ :=
  #[1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4, 5, 6, 6, 7, 8, 9, 9, 11, 12, 13,
    14, 16, 18, 18, 21, 22, 24, 26, 29, 31, 33, 36, 38, 42, 45, 49, 52, 56, 60, 65, 69,
    75, 80, 85, 92, 98, 105, 111, 120, 126, 135, 144, 153, 163, 172, 184, 194, 206,
    218, 232, 244, 259, 275, 290, 306, 324, 342, 360, 381, 401, 424, 445, 470, 495,
    520, 547, 575, 605, 634, 668, 700, 735, 771, 808, 847, 888, 930, 974, 1020, 1067,
    1117, 1168, 1222, 1277, 1335, 1394, 1457, 1521, 1587, 1658, 1728, 1803, 1880, 1960,
    2042, 2128, 2217, 2308, 2403, 2501, 2603, 2708, 2816, 2930, 3046, 3165]

/-- The recurrence for the row at prime 17 gives the weighted count. -/
private theorem sound17 (h : ℕ) (hh : h ≤ 122) :
    row17.getD h 0 = weightedPrimeCount id
      [29, 26, 24, 20, 17, 11, 7] h := by
  exact weightedPrimeRow_correct 29 122 _ row13 row17 (by decide +kernel) sound13 h hh

/-- The cumulative counts after including the prime 19. -/
private def row19 : Array ℕ :=
  #[1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4, 5, 6, 6, 7, 8, 9, 9, 11, 12, 13,
    14, 16, 18, 19, 22, 23, 25, 27, 30, 32, 35, 38, 40, 44, 48, 52, 55, 60, 64, 69, 74,
    81, 86, 92, 100, 107, 114, 122, 132, 139, 149, 160, 171, 182, 194, 207, 219, 233,
    248, 264, 279, 297, 315, 334, 354, 376, 397, 420, 445, 470, 498, 526, 556, 587,
    620, 654, 689, 727, 766, 807, 849, 895, 942, 990, 1041, 1095, 1149, 1207, 1268,
    1331, 1396, 1465, 1537, 1611, 1689, 1770, 1854, 1941, 2032, 2128, 2226, 2329, 2436,
    2547, 2662, 2782, 2906, 3035, 3169, 3308, 3452, 3603, 3758, 3920, 4087, 4260]

/-- The recurrence for the row at prime 19 gives the weighted count. -/
private theorem sound19 (h : ℕ) (hh : h ≤ 122) :
    row19.getD h 0 = weightedPrimeCount id
      [30, 29, 26, 24, 20, 17, 11, 7] h := by
  exact weightedPrimeRow_correct 30 122 _ row17 row19 (by decide +kernel) sound17 h hh

/-- The cumulative counts after including the prime 23. -/
private def row23 : Array ℕ :=
  #[1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4, 5, 6, 6, 7, 8, 9, 9, 11, 12, 13,
    14, 16, 18, 19, 22, 24, 26, 28, 31, 33, 36, 39, 42, 46, 50, 54, 58, 63, 67, 73, 78,
    85, 91, 98, 106, 114, 122, 131, 141, 150, 161, 173, 185, 198, 212, 226, 241, 257,
    274, 292, 310, 330, 351, 373, 396, 422, 447, 474, 503, 533, 565, 599, 634, 672,
    711, 752, 795, 841, 888, 938, 990, 1045, 1103, 1163, 1226, 1293, 1361, 1433, 1509,
    1588, 1670, 1757, 1847, 1941, 2040, 2143, 2250, 2363, 2479, 2602, 2729, 2862, 3001,
    3146, 3296, 3454, 3617, 3787, 3964, 4149, 4340, 4541, 4748, 4965, 5190, 5423]

/-- The recurrence for the row at prime 23 gives the weighted count. -/
private theorem sound23 (h : ℕ) (hh : h ≤ 122) :
    row23.getD h 0 = weightedPrimeCount id
      [32, 30, 29, 26, 24, 20, 17, 11, 7] h := by
  exact weightedPrimeRow_correct 32 122 _ row19 row23 (by decide +kernel) sound19 h hh

/-- The cumulative counts after including the prime 29. -/
private def row29 : Array ℕ :=
  #[1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4, 5, 6, 6, 7, 8, 9, 9, 11, 12, 13,
    14, 16, 18, 19, 22, 24, 26, 29, 32, 34, 37, 40, 43, 47, 52, 56, 60, 65, 70, 76, 81,
    89, 95, 102, 111, 120, 128, 138, 149, 159, 170, 184, 197, 211, 226, 242, 259, 276,
    296, 316, 336, 359, 383, 407, 433, 462, 490, 521, 555, 589, 625, 664, 704, 748,
    792, 841, 890, 943, 999, 1058, 1118, 1183, 1252, 1322, 1396, 1477, 1558, 1644,
    1735, 1830, 1929, 2033, 2143, 2257, 2376, 2502, 2633, 2770, 2912, 3064, 3219, 3383,
    3556, 3735, 3921, 4118, 4321, 4535, 4756, 4990, 5230, 5484, 5747, 6023, 6308, 6606]

/-- The recurrence for the row at prime 29 gives the weighted count. -/
private theorem sound29 (h : ℕ) (hh : h ≤ 122) :
    row29.getD h 0 = weightedPrimeCount id
      [34, 32, 30, 29, 26, 24, 20, 17, 11, 7] h := by
  exact weightedPrimeRow_correct 34 122 _ row23 row29 (by decide +kernel) sound23 h hh

/-- The cumulative counts after including the prime 31. -/
private def row31 : Array ℕ :=
  #[1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4, 5, 6, 6, 7, 8, 9, 9, 11, 12, 13,
    14, 16, 18, 19, 22, 24, 26, 29, 33, 35, 38, 41, 44, 48, 53, 58, 62, 67, 72, 79, 84,
    92, 99, 106, 115, 125, 134, 144, 156, 167, 179, 193, 208, 223, 239, 256, 275, 294,
    315, 338, 360, 385, 412, 440, 468, 500, 531, 565, 603, 642, 683, 726, 771, 820,
    871, 925, 982, 1042, 1105, 1173, 1243, 1317, 1396, 1478, 1563, 1656, 1751, 1852,
    1958, 2069, 2185, 2308, 2437, 2572, 2714, 2862, 3018, 3182, 3352, 3532, 3719, 3914,
    4121, 4338, 4563, 4801, 5047, 5306, 5576, 5861, 6155, 6466, 6789, 7128, 7481, 7849]

/-- The recurrence for the row at prime 31 gives the weighted count. -/
private theorem sound31 (h : ℕ) (hh : h ≤ 122) :
    row31.getD h 0 = weightedPrimeCount id
      [35, 34, 32, 30, 29, 26, 24, 20, 17, 11, 7] h := by
  exact weightedPrimeRow_correct 35 122 _ row29 row31 (by decide +kernel) sound29 h hh

/-- The cumulative counts after including the prime 37. -/
private def row37 : Array ℕ :=
  #[1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4, 5, 6, 6, 7, 8, 9, 9, 11, 12, 13,
    14, 16, 18, 19, 22, 24, 26, 29, 33, 35, 39, 42, 45, 49, 54, 59, 63, 69, 74, 81, 86,
    95, 102, 109, 119, 129, 138, 149, 162, 173, 186, 201, 217, 232, 250, 268, 288, 308,
    331, 356, 379, 407, 436, 466, 497, 533, 566, 604, 645, 687, 732, 780, 830, 883,
    940, 999, 1063, 1128, 1200, 1275, 1352, 1436, 1525, 1616, 1712, 1818, 1924, 2038,
    2159, 2286, 2417, 2558, 2705, 2860, 3022, 3193, 3374, 3561, 3759, 3968, 4185, 4411,
    4654, 4904, 5167, 5446, 5734, 6038, 6356, 6691, 7038, 7406, 7788, 8191, 8609, 9049]

/-- The recurrence for the row at prime 37 gives the weighted count. -/
private theorem sound37 (h : ℕ) (hh : h ≤ 122) :
    row37.getD h 0 = weightedPrimeCount id
      [37, 35, 34, 32, 30, 29, 26, 24, 20, 17, 11, 7] h := by
  exact weightedPrimeRow_correct 37 122 _ row31 row37 (by decide +kernel) sound31 h hh

/-- The cumulative counts after including the prime 41. -/
private def row41 : Array ℕ :=
  #[1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4, 5, 6, 6, 7, 8, 9, 9, 11, 12, 13,
    14, 16, 18, 19, 22, 24, 26, 29, 33, 35, 39, 43, 46, 50, 55, 60, 64, 70, 76, 83, 88,
    97, 105, 112, 122, 133, 142, 153, 167, 179, 192, 208, 225, 241, 259, 279, 300, 321,
    345, 372, 397, 426, 458, 490, 523, 562, 599, 639, 684, 730, 778, 830, 885, 943,
    1004, 1069, 1139, 1211, 1288, 1372, 1457, 1548, 1647, 1749, 1854, 1971, 2091, 2217,
    2351, 2494, 2642, 2799, 2964, 3139, 3322, 3514, 3719, 3933, 4156, 4394, 4643, 4901,
    5177, 5466, 5766, 6085, 6418, 6768, 7134, 7521, 7923, 8349, 8792, 9260, 9748,
    10260]

/-- The recurrence for the row at prime 41 gives the weighted count. -/
private theorem sound41 (h : ℕ) (hh : h ≤ 122) :
    row41.getD h 0 = weightedPrimeCount id
      [38, 37, 35, 34, 32, 30, 29, 26, 24, 20, 17, 11, 7] h := by
  exact weightedPrimeRow_correct 38 122 _ row37 row41 (by decide +kernel) sound37 h hh

/-- The cumulative counts after including the prime 43. -/
private def row43 : Array ℕ :=
  #[1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4, 5, 6, 6, 7, 8, 9, 9, 11, 12, 13,
    14, 16, 18, 19, 22, 24, 26, 29, 33, 35, 39, 44, 47, 51, 56, 61, 65, 71, 78, 85, 90,
    99, 108, 115, 125, 137, 146, 157, 172, 185, 198, 215, 233, 250, 268, 290, 312, 334,
    359, 388, 415, 445, 480, 514, 549, 591, 632, 674, 723, 774, 825, 881, 941, 1004,
    1069, 1140, 1217, 1296, 1378, 1471, 1565, 1663, 1772, 1886, 2000, 2128, 2263, 2402,
    2549, 2709, 2875, 3049, 3232, 3429, 3634, 3848, 4078, 4321, 4571, 4839, 5123, 5415,
    5726, 6057, 6398, 6759, 7141, 7542, 7959, 8402, 8864, 9353, 9861, 10400, 10965,
    11556]

/-- The recurrence for the row at prime 43 gives the weighted count. -/
private theorem sound43 (h : ℕ) (hh : h ≤ 122) :
    row43.getD h 0 = weightedPrimeCount id
      [38, 38, 37, 35, 34, 32, 30, 29, 26, 24, 20, 17, 11, 7] h := by
  exact weightedPrimeRow_correct 38 122 _ row41 row43 (by decide +kernel) sound41 h hh

/-- The cumulative counts after including the prime 47. -/
private def row47 : Array ℕ :=
  #[1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4, 5, 6, 6, 7, 8, 9, 9, 11, 12, 13,
    14, 16, 18, 19, 22, 24, 26, 29, 33, 35, 39, 44, 48, 52, 57, 62, 66, 72, 79, 87, 92,
    101, 110, 118, 128, 140, 150, 161, 176, 190, 204, 221, 240, 258, 277, 299, 323,
    346, 372, 402, 431, 463, 499, 536, 573, 617, 661, 707, 758, 813, 869, 929, 993,
    1061, 1131, 1206, 1289, 1375, 1465, 1563, 1666, 1773, 1890, 2014, 2140, 2278, 2424,
    2578, 2739, 2913, 3096, 3289, 3490, 3706, 3933, 4171, 4424, 4693, 4973, 5270, 5586,
    5914, 6262, 6630, 7015, 7420, 7848, 8300, 8772, 9271, 9793, 10346, 10922, 11531,
    12171, 12845]

/-- The recurrence for the row at prime 47 gives the weighted count. -/
private theorem sound47 (h : ℕ) (hh : h ≤ 122) :
    row47.getD h 0 = weightedPrimeCount id
      [39, 38, 38, 37, 35, 34, 32, 30, 29, 26, 24, 20, 17, 11, 7] h := by
  exact weightedPrimeRow_correct 39 122 _ row43 row47 (by decide +kernel) sound43 h hh

/-- The cumulative counts after including the prime 53. -/
private def row53 : Array ℕ :=
  #[1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4, 5, 6, 6, 7, 8, 9, 9, 11, 12, 13,
    14, 16, 18, 19, 22, 24, 26, 29, 33, 35, 39, 44, 48, 53, 58, 63, 67, 73, 80, 88, 94,
    103, 112, 120, 131, 143, 153, 165, 180, 194, 209, 227, 246, 265, 285, 308, 332,
    357, 384, 415, 445, 479, 517, 555, 595, 641, 687, 736, 791, 848, 908, 973, 1041,
    1114, 1189, 1269, 1356, 1448, 1545, 1651, 1760, 1876, 2002, 2134, 2271, 2421, 2577,
    2743, 2919, 3107, 3305, 3516, 3736, 3971, 4218, 4479, 4756, 5050, 5357, 5685, 6031,
    6393, 6779, 7185, 7610, 8061, 8535, 9036, 9563, 10119, 10701, 11319, 11963, 12645,
    13360, 14114]

/-- The recurrence for the row at prime 53 gives the weighted count. -/
private theorem sound53 (h : ℕ) (hh : h ≤ 122) :
    row53.getD h 0 = weightedPrimeCount id
      [40, 39, 38, 38, 37, 35, 34, 32, 30, 29, 26, 24, 20, 17, 11, 7] h := by
  exact weightedPrimeRow_correct 40 122 _ row47 row53 (by decide +kernel) sound47 h hh

/-- The cumulative counts after including the prime 59. -/
private def row59 : Array ℕ :=
  #[1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4, 5, 6, 6, 7, 8, 9, 9, 11, 12, 13,
    14, 16, 18, 19, 22, 24, 26, 29, 33, 35, 39, 44, 48, 53, 59, 64, 68, 74, 81, 89, 95,
    105, 114, 122, 133, 146, 156, 168, 184, 198, 213, 232, 252, 271, 292, 316, 341,
    366, 395, 427, 458, 493, 533, 573, 614, 663, 711, 762, 820, 881, 943, 1012, 1085,
    1162, 1242, 1328, 1420, 1516, 1619, 1732, 1849, 1971, 2107, 2248, 2393, 2554, 2723,
    2899, 3087, 3291, 3503, 3729, 3968, 4223, 4489, 4771, 5072, 5391, 5723, 6080, 6458,
    6851, 7272, 7718, 8183, 8675, 9198, 9747, 10325, 10939, 11582, 12262, 12975, 13730,
    14522, 15356]

/-- The recurrence for the row at prime 59 gives the weighted count. -/
private theorem sound59 (h : ℕ) (hh : h ≤ 122) :
    row59.getD h 0 = weightedPrimeCount id
      [41, 40, 39, 38, 38, 37, 35, 34, 32, 30, 29, 26, 24, 20, 17, 11, 7] h := by
  exact weightedPrimeRow_correct 41 122 _ row53 row59 (by decide +kernel) sound53 h hh

/-- The cumulative counts after including the prime 61. -/
private def row61 : Array ℕ :=
  #[1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4, 5, 6, 6, 7, 8, 9, 9, 11, 12, 13,
    14, 16, 18, 19, 22, 24, 26, 29, 33, 35, 39, 44, 48, 53, 59, 65, 69, 75, 82, 90, 96,
    106, 116, 124, 135, 148, 159, 171, 187, 202, 217, 236, 257, 277, 298, 323, 349,
    375, 404, 438, 470, 506, 547, 589, 632, 682, 733, 786, 846, 910, 976, 1047, 1124,
    1206, 1290, 1381, 1479, 1581, 1688, 1807, 1931, 2061, 2203, 2354, 2509, 2678, 2858,
    3047, 3246, 3462, 3690, 3931, 4185, 4459, 4746, 5048, 5370, 5714, 6072, 6455, 6862,
    7289, 7742, 8224, 8730, 9264, 9830, 10429, 11058, 11725, 12428, 13172, 13951,
    14777, 15646, 16562]

/-- The recurrence for the row at prime 61 gives the weighted count. -/
private theorem sound61 (h : ℕ) (hh : h ≤ 122) :
    row61.getD h 0 = weightedPrimeCount id
      [42, 41, 40, 39, 38, 38, 37, 35, 34, 32, 30, 29, 26, 24, 20, 17, 11, 7] h := by
  exact weightedPrimeRow_correct 42 122 _ row59 row61 (by decide +kernel) sound59 h hh

/-- The cumulative counts after including the prime 67. -/
private def row67 : Array ℕ :=
  #[1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4, 5, 6, 6, 7, 8, 9, 9, 11, 12, 13,
    14, 16, 18, 19, 22, 24, 26, 29, 33, 35, 39, 44, 48, 53, 59, 65, 70, 76, 83, 91, 97,
    107, 117, 126, 137, 150, 161, 174, 190, 205, 221, 240, 261, 282, 304, 329, 356,
    383, 413, 447, 481, 518, 560, 603, 648, 700, 752, 808, 870, 936, 1005, 1080, 1159,
    1245, 1334, 1429, 1532, 1640, 1753, 1877, 2007, 2144, 2294, 2451, 2616, 2795, 2984,
    3184, 3396, 3623, 3864, 4121, 4390, 4680, 4986, 5309, 5652, 6018, 6401, 6811, 7245,
    7702, 8189, 8705, 9248, 9824, 10433, 11077, 11758, 12477, 13236, 14042, 14887,
    15782, 16726, 17721]

/-- The recurrence for the row at prime 67 gives the weighted count. -/
private theorem sound67 (h : ℕ) (hh : h ≤ 122) :
    row67.getD h 0 = weightedPrimeCount id
      [43, 42, 41, 40, 39, 38, 38, 37, 35, 34, 32, 30, 29, 26, 24, 20, 17, 11, 7] h := by
  exact weightedPrimeRow_correct 43 122 _ row61 row67 (by decide +kernel) sound61 h hh

/-- The checked supply through 67 gives 8705 products at budget 110. -/
public theorem semi_count_67_110 : weightedPrimeCount id
    [43, 42, 41, 40, 39, 38, 38, 37, 35, 34, 32, 30, 29, 26, 24, 20, 17, 11, 7] 110 = 8705 := by
  exact (sound67 110 (by decide)).symm.trans (by decide +kernel)

/-- The cumulative counts after including the prime 71. -/
private def row71 : Array ℕ :=
  #[1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4, 5, 6, 6, 7, 8, 9, 9, 11, 12, 13,
    14, 16, 18, 19, 22, 24, 26, 29, 33, 35, 39, 44, 48, 53, 59, 65, 71, 77, 84, 92, 98,
    108, 118, 128, 139, 152, 163, 177, 193, 208, 225, 244, 265, 287, 310, 335, 363,
    391, 422, 456, 492, 530, 573, 617, 664, 718, 771, 830, 894, 962, 1034, 1113, 1194,
    1284, 1378, 1477, 1585, 1699, 1818, 1948, 2084, 2228, 2386, 2549, 2724, 2913, 3112,
    3323, 3548, 3786, 4041, 4314, 4598, 4905, 5230, 5574, 5939, 6328, 6736, 7174, 7636,
    8124, 8645, 9197, 9778, 10397, 11050, 11741, 12476, 13248, 14066, 14936, 15849,
    16816, 17839, 18915]

/-- The recurrence for the row at prime 71 gives the weighted count. -/
private theorem sound71 (h : ℕ) (hh : h ≤ 122) :
    row71.getD h 0 = weightedPrimeCount id
      [43, 43, 42, 41, 40, 39, 38, 38, 37, 35, 34, 32, 30, 29, 26, 24, 20, 17, 11, 7] h := by
  exact weightedPrimeRow_correct 43 122 _ row67 row71 (by decide +kernel) sound67 h hh

/-- The checked supply through 71 gives 10397 products at budget 112. -/
public theorem semi_count_71_112 : weightedPrimeCount id
    [43, 43, 42, 41, 40, 39, 38, 38, 37, 35, 34, 32, 30, 29, 26, 24, 20, 17, 11,
      7] 112 = 10397 := by
  exact (sound71 112 (by decide)).symm.trans (by decide +kernel)

/-- The cumulative counts after including the prime 73. -/
private def row73 : Array ℕ :=
  #[1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4, 5, 6, 6, 7, 8, 9, 9, 11, 12, 13,
    14, 16, 18, 19, 22, 24, 26, 29, 33, 35, 39, 44, 48, 53, 59, 65, 72, 78, 85, 93, 99,
    109, 119, 130, 141, 154, 165, 180, 196, 211, 229, 248, 269, 292, 316, 341, 370,
    399, 431, 465, 503, 542, 586, 631, 680, 736, 790, 852, 918, 988, 1063, 1146, 1229,
    1323, 1422, 1525, 1638, 1758, 1883, 2020, 2162, 2313, 2479, 2648, 2833, 3032, 3242,
    3464, 3702, 3951, 4221, 4510, 4809, 5134, 5478, 5843, 6231, 6644, 7077, 7544, 8035,
    8555, 9110, 9700, 10320, 10983, 11681, 12421, 13212, 14038, 14918, 15854, 16837,
    17879, 18985, 20144]

/-- The recurrence for the row at prime 73 gives the weighted count. -/
private theorem sound73 (h : ℕ) (hh : h ≤ 122) :
    row73.getD h 0 = weightedPrimeCount id
      [43, 43, 43, 42, 41, 40, 39, 38, 38, 37, 35, 34, 32, 30, 29, 26, 24, 20, 17, 11, 7] h := by
  exact weightedPrimeRow_correct 43 122 _ row71 row73 (by decide +kernel) sound71 h hh

/-- The checked supply through 73 gives 14038 products at budget 116. -/
public theorem semi_count_73_116 : weightedPrimeCount id
    [43, 43, 43, 42, 41, 40, 39, 38, 38, 37, 35, 34, 32, 30, 29, 26, 24, 20, 17,
      11, 7] 116 = 14038 := by
  exact (sound73 116 (by decide)).symm.trans (by decide +kernel)

/-- The cumulative counts after including the prime 79. -/
private def row79 : Array ℕ :=
  #[1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4, 5, 6, 6, 7, 8, 9, 9, 11, 12, 13,
    14, 16, 18, 19, 22, 24, 26, 29, 33, 35, 39, 44, 48, 53, 59, 65, 72, 79, 86, 94,
    100, 110, 120, 131, 143, 156, 167, 182, 199, 214, 232, 252, 273, 296, 321, 347,
    376, 406, 439, 474, 512, 553, 598, 644, 694, 752, 808, 871, 940, 1012, 1089, 1175,
    1262, 1358, 1461, 1569, 1686, 1811, 1942, 2085, 2234, 2392, 2565, 2742, 2933, 3142,
    3362, 3595, 3845, 4107, 4388, 4692, 5008, 5348, 5710, 6095, 6504, 6940, 7398, 7891,
    8411, 8961, 9549, 10174, 10832, 11536, 12279, 13065, 13906, 14790, 15726, 16725,
    17777, 18891, 20074, 21319]

/-- The recurrence for the row at prime 79 gives the weighted count. -/
private theorem sound79 (h : ℕ) (hh : h ≤ 122) :
    row79.getD h 0 = weightedPrimeCount id
      [44, 43, 43, 43, 42, 41, 40, 39, 38, 38, 37, 35, 34, 32, 30, 29, 26, 24, 20,
        17, 11, 7] h := by
  exact weightedPrimeRow_correct 44 122 _ row73 row79 (by decide +kernel) sound73 h hh

/-- The checked supply through 79 gives 16725 products at budget 118. -/
public theorem semi_count_79_118 : weightedPrimeCount id
    [44, 43, 43, 43, 42, 41, 40, 39, 38, 38, 37, 35, 34, 32, 30, 29, 26, 24, 20,
        17, 11, 7] 118 = 16725 := by
  exact (sound79 118 (by decide)).symm.trans (by decide +kernel)

/-- The cumulative counts after including the prime 83. -/
private def row83 : Array ℕ :=
  #[1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4, 5, 6, 6, 7, 8, 9, 9, 11, 12, 13,
    14, 16, 18, 19, 22, 24, 26, 29, 33, 35, 39, 44, 48, 53, 59, 65, 72, 79, 87, 95,
    101, 111, 121, 132, 144, 158, 169, 184, 201, 217, 235, 255, 277, 300, 325, 352,
    382, 412, 446, 482, 521, 562, 609, 656, 707, 766, 824, 889, 959, 1034, 1113, 1201,
    1291, 1391, 1496, 1608, 1730, 1859, 1995, 2144, 2299, 2464, 2644, 2829, 3028, 3243,
    3473, 3716, 3977, 4251, 4546, 4861, 5192, 5549, 5927, 6330, 6759, 7217, 7698, 8216,
    8763, 9343, 9961, 10620, 11314, 12057, 12841, 13674, 14562, 15497, 16492, 17549,
    18666, 19850, 21108, 22432]

/-- The recurrence for the row at prime 83 gives the weighted count. -/
private theorem sound83 (h : ℕ) (hh : h ≤ 122) :
    row83.getD h 0 = weightedPrimeCount id
      [45, 44, 43, 43, 43, 42, 41, 40, 39, 38, 38, 37, 35, 34, 32, 30, 29, 26, 24,
        20, 17, 11, 7] h := by
  exact weightedPrimeRow_correct 45 122 _ row79 row83 (by decide +kernel) sound79 h hh

/-- The checked supply through 83 gives 22432 products at budget 122. -/
public theorem semi_count_83_122 : weightedPrimeCount id
    [45, 44, 43, 43, 43, 42, 41, 40, 39, 38, 38, 37, 35, 34, 32, 30, 29, 26, 24,
        20, 17, 11, 7] 122 = 22432 := by
  exact (sound83 122 (by decide)).symm.trans (by decide +kernel)

end PseudoPrime.PrimeTestBounds.MillerRabin
