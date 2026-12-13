/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.DirectThetaSegment
import all PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaPackedBasis4096

/-! # Direct theta estimate up to 8096000 -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal

private theorem cell4000000 :
    ThetaLowerSegment 4000000 4004096 (39965831043 / 10000) (100018709869 / 25000) := by
  exact
    packedTile4096 4000000 4004096 9 274 2000 _ _ (1520179 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4004096 :
    ThetaLowerSegment 4004096 4008192 (100018709869 / 25000) (40049139647 / 10000) := by
  exact
    packedTile4096 4004096 4008192 9 274 2001 _ _ (1520281 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4008192 :
    ThetaLowerSegment 4008192 4012288 (40049139647 / 10000) (200453990843 / 50000) := by
  exact
    packedTile4096 4008192 4012288 9 274 2002 _ _ (47512 / 3125) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cell4012288 :
    ThetaLowerSegment 4012288 4016384 (200453990843 / 50000) (25082502087 / 6250) := by
  exact
    packedTile4096 4012288 4016384 9 271 2003 _ _ (760243 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4016384 :
    ThetaLowerSegment 4016384 4020480 (25082502087 / 6250) (100426945833 / 25000) := by
  exact
    packedTile4096 4016384 4020480 9 255 2004 _ _ (380147 / 25000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4020480 :
    ThetaLowerSegment 4020480 4024576 (100426945833 / 25000) (201066027921 / 50000) := by
  exact
    packedTile4096 4020480 4024576 9 279 2005 _ _ (152069 / 10000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4024576 :
    ThetaLowerSegment 4024576 4028672 (201066027921 / 50000) (40254114889 / 10000) := by
  exact
    packedTile4096 4024576 4028672 9 269 2006 _ _ (190099 / 12500) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4028672 :
    ThetaLowerSegment 4028672 4032768 (40254114889 / 10000) (40295179 / 10) := by
  exact
    packedTile4096 4028672 4032768 9 270 2007 _ _ (1520893 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4032768 :
    ThetaLowerSegment 4032768 4036864 (40295179 / 10) (40338679457 / 10000) := by
  exact
    packedTile4096 4032768 4036864 9 286 2008 _ _ (304199 / 20000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4036864 :
    ThetaLowerSegment 4036864 4040960 (40338679457 / 10000) (201905590177 / 50000) := by
  exact
    packedTile4096 4036864 4040960 9 279 2009 _ _ (190137 / 12500) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4040960 :
    ThetaLowerSegment 4040960 4045056 (201905590177 / 50000) (12632457406 / 3125) := by
  exact
    packedTile4096 4040960 4045056 9 281 2010 _ _ (760599 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4045056 :
    ThetaLowerSegment 4045056 4049152 (12632457406 / 3125) (50583075089 / 12500) := by
  exact
    packedTile4096 4045056 4049152 9 280 2011 _ _ (1521299 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4049152 :
    ThetaLowerSegment 4049152 4053248 (50583075089 / 12500) (12658177691 / 3125) := by
  exact
    packedTile4096 4049152 4053248 9 261 2012 _ _ (7607 / 500) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cell4053248 :
    ThetaLowerSegment 4053248 4057344 (12658177691 / 3125) (101361276091 / 25000) := by
  exact
    packedTile4096 4053248 4057344 9 252 2013 _ _ (1521501 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4057344 :
    ThetaLowerSegment 4057344 4061440 (101361276091 / 25000) (202933294059 / 50000) := by
  exact
    packedTile4096 4057344 4061440 9 277 2014 _ _ (760801 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4061440 :
    ThetaLowerSegment 4061440 4065536 (202933294059 / 50000) (40626831771 / 10000) := by
  exact
    packedTile4096 4061440 4065536 9 264 2015 _ _ (1521703 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4065536 :
    ThetaLowerSegment 4065536 4069632 (40626831771 / 10000) (203340363297 / 50000) := by
  exact
    packedTile4096 4065536 4069632 9 271 2016 _ _ (380451 / 25000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4069632 :
    ThetaLowerSegment 4069632 4073728 (203340363297 / 50000) (407093162849 / 100000) := by
  exact
    packedTile4096 4069632 4073728 9 271 2017 _ _ (304381 / 20000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4073728 :
    ThetaLowerSegment 4073728 4077824 (407093162849 / 100000) (203757379117 / 50000) := by
  exact
    packedTile4096 4073728 4077824 9 277 2018 _ _ (304401 / 20000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4077824 :
    ThetaLowerSegment 4077824 4081920 (203757379117 / 50000) (2549545306 / 625) := by
  exact
    packedTile4096 4077824 4081920 9 271 2019 _ _ (761053 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4081920 :
    ThetaLowerSegment 4081920 4086016 (2549545306 / 625) (102081516733 / 25000) := by
  exact
    packedTile4096 4081920 4086016 9 262 2020 _ _ (761103 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4086016 :
    ThetaLowerSegment 4086016 4090112 (102081516733 / 25000) (408741656743 / 100000) := by
  exact
    packedTile4096 4086016 4090112 9 273 2021 _ _ (1522307 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4090112 :
    ThetaLowerSegment 4090112 4094208 (408741656743 / 100000) (102290079667 / 25000) := by
  exact
    packedTile4096 4090112 4094208 9 275 2022 _ _ (1522407 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4094208 :
    ThetaLowerSegment 4094208 4098304 (102290079667 / 25000) (409566828037 / 100000) := by
  exact
    packedTile4096 4094208 4098304 9 267 2023 _ _ (1522507 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4098304 :
    ThetaLowerSegment 4098304 4102400 (409566828037 / 100000) (204983636839 / 50000) := by
  exact
    packedTile4096 4098304 4102400 9 263 2024 _ _ (1522607 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4102400 :
    ThetaLowerSegment 4102400 4106496 (204983636839 / 50000) (41038754081 / 10000) := by
  exact
    packedTile4096 4102400 4106496 9 276 2025 _ _ (1522707 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4106496 :
    ThetaLowerSegment 4106496 4110592 (41038754081 / 10000) (410815449577 / 100000) := by
  exact
    packedTile4096 4106496 4110592 9 281 2026 _ _ (1522807 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4110592 :
    ThetaLowerSegment 4110592 4114688 (410815449577 / 100000) (411196176077 / 100000) := by
  exact
    packedTile4096 4110592 4114688 9 250 2027 _ _ (761453 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4114688 :
    ThetaLowerSegment 4114688 4118784 (411196176077 / 100000) (411590634631 / 100000) := by
  exact
    packedTile4096 4114688 4118784 9 259 2028 _ _ (761503 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4118784 :
    ThetaLowerSegment 4118784 4122880 (411590634631 / 100000) (205992559413 / 50000) := by
  exact
    packedTile4096 4118784 4122880 9 259 2029 _ _ (304621 / 20000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4122880 :
    ThetaLowerSegment 4122880 4126976 (205992559413 / 50000) (412397907381 / 100000) := by
  exact
    packedTile4096 4122880 4126976 9 271 2030 _ _ (304641 / 20000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4126976 :
    ThetaLowerSegment 4126976 4131072 (412397907381 / 100000) (412801582941 / 100000) := by
  exact
    packedTile4096 4126976 4131072 9 265 2031 _ _ (190413 / 12500) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4131072 :
    ThetaLowerSegment 4131072 4135168 (412801582941 / 100000) (413185480497 / 100000) := by
  exact
    packedTile4096 4131072 4135168 9 252 2032 _ _ (1523403 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4135168 :
    ThetaLowerSegment 4135168 4139264 (413185480497 / 100000) (413584638021 / 100000) := by
  exact
    packedTile4096 4135168 4139264 9 262 2033 _ _ (761751 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4139264 :
    ThetaLowerSegment 4139264 4143360 (413584638021 / 100000) (413999057493 / 100000) := by
  exact
    packedTile4096 4139264 4143360 9 272 2034 _ _ (1523601 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4143360 :
    ThetaLowerSegment 4143360 4147456 (413999057493 / 100000) (414396743193 / 100000) := by
  exact
    packedTile4096 4143360 4147456 9 261 2035 _ _ (15237 / 1000) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cell4147456 :
    ThetaLowerSegment 4147456 4151552 (414396743193 / 100000) (82967119461 / 20000) := by
  exact
    packedTile4096 4147456 4151552 9 288 2036 _ _ (1523799 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4151552 :
    ThetaLowerSegment 4151552 4155648 (82967119461 / 20000) (415240954173 / 100000) := by
  exact
    packedTile4096 4151552 4155648 9 266 2037 _ _ (761949 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4155648 :
    ThetaLowerSegment 4155648 4159744 (415240954173 / 100000) (415661577069 / 100000) := by
  exact
    packedTile4096 4155648 4159744 9 276 2038 _ _ (380999 / 25000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4159744 :
    ThetaLowerSegment 4159744 4163840 (415661577069 / 100000) (208049496167 / 50000) := by
  exact
    packedTile4096 4159744 4163840 9 287 2039 _ _ (304819 / 20000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4163840 :
    ThetaLowerSegment 4163840 4167936 (208049496167 / 50000) (104127631111 / 25000) := by
  exact
    packedTile4096 4163840 4167936 9 270 2040 _ _ (1524193 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4167936 :
    ThetaLowerSegment 4167936 4172032 (104127631111 / 25000) (52112402363 / 12500) := by
  exact
    packedTile4096 4167936 4172032 9 255 2041 _ _ (381073 / 25000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4172032 :
    ThetaLowerSegment 4172032 4176128 (52112402363 / 12500) (104326176661 / 25000) := by
  exact
    packedTile4096 4172032 4176128 9 266 2042 _ _ (152439 / 10000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4176128 :
    ThetaLowerSegment 4176128 4180224 (104326176661 / 25000) (20885587247 / 5000) := by
  exact
    packedTile4096 4176128 4180224 9 267 2043 _ _ (190561 / 12500) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4180224 :
    ThetaLowerSegment 4180224 4184320 (20885587247 / 5000) (209067027631 / 50000) := by
  exact
    packedTile4096 4180224 4184320 9 277 2044 _ _ (762293 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4184320 :
    ThetaLowerSegment 4184320 4188416 (209067027631 / 50000) (209276671681 / 50000) := by
  exact
    packedTile4096 4184320 4188416 9 275 2045 _ _ (381171 / 25000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4188416 :
    ThetaLowerSegment 4188416 4192512 (209276671681 / 50000) (104746214167 / 25000) := by
  exact
    packedTile4096 4188416 4192512 9 283 2046 _ _ (762391 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4192512 :
    ThetaLowerSegment 4192512 4196608 (104746214167 / 25000) (104844950147 / 25000) := by
  exact
    packedTile4096 4192512 4196608 9 259 2047 _ _ (19061 / 1250) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cell4196608 :
    ThetaLowerSegment 4196608 4200704 (104844950147 / 25000) (41978544447 / 10000) := by
  exact
    packedTile4096 4196608 4200704 9 266 2048 _ _ (1524977 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4200704 :
    ThetaLowerSegment 4200704 4204800 (41978544447 / 10000) (84039137929 / 20000) := by
  exact
    packedTile4096 4200704 4204800 9 269 2049 _ _ (61003 / 4000) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cell4204800 :
    ThetaLowerSegment 4204800 4208896 (84039137929 / 20000) (420619687461 / 100000) := by
  exact
    packedTile4096 4204800 4208896 9 278 2050 _ _ (381293 / 25000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4208896 :
    ThetaLowerSegment 4208896 4212992 (420619687461 / 100000) (421037611441 / 100000) := by
  exact
    packedTile4096 4208896 4212992 9 274 2051 _ _ (152527 / 10000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4212992 :
    ThetaLowerSegment 4212992 4217088 (421037611441 / 100000) (210713290013 / 50000) := by
  exact
    packedTile4096 4212992 4217088 9 255 2052 _ _ (1525367 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4217088 :
    ThetaLowerSegment 4217088 4221184 (210713290013 / 50000) (8436647069 / 2000) := by
  exact
    packedTile4096 4217088 4221184 9 266 2053 _ _ (190683 / 12500) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4221184 :
    ThetaLowerSegment 4221184 4225280 (8436647069 / 2000) (42225951053 / 10000) := by
  exact
    packedTile4096 4221184 4225280 9 280 2054 _ _ (1525561 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4225280 :
    ThetaLowerSegment 4225280 4229376 (42225951053 / 10000) (26415915997 / 6250) := by
  exact
    packedTile4096 4225280 4229376 9 259 2055 _ _ (762829 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4229376 :
    ThetaLowerSegment 4229376 4233472 (26415915997 / 6250) (423052878007 / 100000) := by
  exact
    packedTile4096 4229376 4233472 9 261 2056 _ _ (305151 / 20000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4233472 :
    ThetaLowerSegment 4233472 4237568 (423052878007 / 100000) (423445021971 / 100000) := by
  exact
    packedTile4096 4233472 4237568 9 257 2057 _ _ (381463 / 25000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4237568 :
    ThetaLowerSegment 4237568 4241664 (423445021971 / 100000) (84773236779 / 20000) := by
  exact
    packedTile4096 4237568 4241664 9 276 2058 _ _ (1525949 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4241664 :
    ThetaLowerSegment 4241664 4245760 (84773236779 / 20000) (16970762391 / 4000) := by
  exact
    packedTile4096 4241664 4245760 9 264 2059 _ _ (305209 / 20000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4245760 :
    ThetaLowerSegment 4245760 4249856 (16970762391 / 4000) (424678065831 / 100000) := by
  exact
    packedTile4096 4245760 4249856 9 268 2060 _ _ (763071 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4249856 :
    ThetaLowerSegment 4249856 4253952 (424678065831 / 100000) (425114569899 / 100000) := by
  exact
    packedTile4096 4249856 4253952 9 286 2061 _ _ (763119 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4253952 :
    ThetaLowerSegment 4253952 4258048 (425114569899 / 100000) (425508364071 / 100000) := by
  exact
    packedTile4096 4253952 4258048 9 258 2062 _ _ (763167 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4258048 :
    ThetaLowerSegment 4258048 4262144 (425508364071 / 100000) (425914394717 / 100000) := by
  exact
    packedTile4096 4258048 4262144 9 266 2063 _ _ (1526431 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4262144 :
    ThetaLowerSegment 4262144 4266240 (425914394717 / 100000) (426326557007 / 100000) := by
  exact
    packedTile4096 4262144 4266240 9 270 2064 _ _ (1526527 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4266240 :
    ThetaLowerSegment 4266240 4270336 (426326557007 / 100000) (426720425741 / 100000) := by
  exact
    packedTile4096 4266240 4270336 9 258 2065 _ _ (1526623 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4270336 :
    ThetaLowerSegment 4270336 4274432 (426720425741 / 100000) (85428360037 / 20000) := by
  exact
    packedTile4096 4270336 4274432 9 276 2066 _ _ (1526719 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4274432 :
    ThetaLowerSegment 4274432 4278528 (85428360037 / 20000) (10688354791 / 2500) := by
  exact
    packedTile4096 4274432 4278528 9 257 2067 _ _ (305363 / 20000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4278528 :
    ThetaLowerSegment 4278528 4282624 (10688354791 / 2500) (1711791937 / 400) := by
  exact
    packedTile4096 4278528 4282624 9 271 2068 _ _ (152691 / 10000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4282624 :
    ThetaLowerSegment 4282624 4286720 (1711791937 / 400) (21416868539 / 5000) := by
  exact
    packedTile4096 4282624 4286720 9 255 2069 _ _ (763503 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4286720 :
    ThetaLowerSegment 4286720 4290816 (21416868539 / 5000) (42872678179 / 10000) := by
  exact
    packedTile4096 4286720 4290816 9 255 2070 _ _ (763551 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4290816 :
    ThetaLowerSegment 4290816 4294912 (42872678179 / 10000) (429137597783 / 100000) := by
  exact
    packedTile4096 4290816 4294912 9 269 2071 _ _ (1527197 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4294912 :
    ThetaLowerSegment 4294912 4299008 (429137597783 / 100000) (1073871099 / 250) := by
  exact
    packedTile4096 4294912 4299008 9 269 2072 _ _ (1527293 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4299008 :
    ThetaLowerSegment 4299008 4303104 (1073871099 / 250) (107490590437 / 25000) := by
  exact
    packedTile4096 4299008 4303104 9 271 2073 _ _ (381847 / 25000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4303104 :
    ThetaLowerSegment 4303104 4307200 (107490590437 / 25000) (215184336113 / 50000) := by
  exact
    packedTile4096 4303104 4307200 9 266 2074 _ _ (1527483 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4307200 :
    ThetaLowerSegment 4307200 4311296 (215184336113 / 50000) (10769260631 / 2500) := by
  exact
    packedTile4096 4307200 4311296 9 263 2075 _ _ (763789 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4311296 :
    ThetaLowerSegment 4311296 4315392 (10769260631 / 2500) (431184424623 / 100000) := by
  exact
    packedTile4096 4311296 4315392 9 271 2076 _ _ (1527673 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4315392 :
    ThetaLowerSegment 4315392 4319488 (431184424623 / 100000) (431613727431 / 100000) := by
  exact
    packedTile4096 4315392 4319488 9 281 2077 _ _ (190971 / 12500) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4319488 :
    ThetaLowerSegment 4319488 4323584 (431613727431 / 100000) (431989581729 / 100000) := by
  exact
    packedTile4096 4319488 4323584 9 246 2078 _ _ (1527863 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4323584 :
    ThetaLowerSegment 4323584 4327680 (431989581729 / 100000) (86484093177 / 20000) := by
  exact
    packedTile4096 4323584 4327680 9 282 2079 _ _ (763979 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4327680 :
    ThetaLowerSegment 4327680 4331776 (86484093177 / 20000) (432814703559 / 100000) := by
  exact
    packedTile4096 4327680 4331776 9 258 2080 _ _ (1528053 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4331776 :
    ThetaLowerSegment 4331776 4335872 (432814703559 / 100000) (21660830311 / 5000) := by
  exact
    packedTile4096 4331776 4335872 9 263 2081 _ _ (1528147 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4335872 :
    ThetaLowerSegment 4335872 4339968 (21660830311 / 5000) (54206710429 / 12500) := by
  exact
    packedTile4096 4335872 4339968 9 286 2082 _ _ (764121 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4339968 :
    ThetaLowerSegment 4339968 4344064 (54206710429 / 12500) (10851199853 / 2500) := by
  exact
    packedTile4096 4339968 4344064 9 258 2083 _ _ (95521 / 6250) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cell4344064 :
    ThetaLowerSegment 4344064 4348160 (10851199853 / 2500) (434440800887 / 100000) := by
  exact
    packedTile4096 4344064 4348160 9 257 2084 _ _ (1528431 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4348160 :
    ThetaLowerSegment 4348160 4352256 (434440800887 / 100000) (434847388537 / 100000) := by
  exact
    packedTile4096 4348160 4352256 9 266 2085 _ _ (61141 / 4000) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cell4352256 :
    ThetaLowerSegment 4352256 4356352 (434847388537 / 100000) (435254001191 / 100000) := by
  exact
    packedTile4096 4352256 4356352 9 266 2086 _ _ (1528619 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4356352 :
    ThetaLowerSegment 4356352 4360448 (435254001191 / 100000) (435651466571 / 100000) := by
  exact
    packedTile4096 4356352 4360448 9 260 2087 _ _ (1528713 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4360448 :
    ThetaLowerSegment 4360448 4364544 (435651466571 / 100000) (436058129233 / 100000) := by
  exact
    packedTile4096 4360448 4364544 9 266 2088 _ _ (1528807 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4364544 :
    ThetaLowerSegment 4364544 4368640 (436058129233 / 100000) (218234701801 / 50000) := by
  exact
    packedTile4096 4364544 4368640 9 269 2089 _ _ (1528901 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4368640 :
    ThetaLowerSegment 4368640 4372736 (218234701801 / 50000) (54611043529 / 12500) := by
  exact
    packedTile4096 4368640 4372736 9 274 2090 _ _ (305799 / 20000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4372736 :
    ThetaLowerSegment 4372736 4376832 (54611043529 / 12500) (54662267977 / 12500) := by
  exact
    packedTile4096 4372736 4376832 9 268 2091 _ _ (47784 / 3125) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cell4376832 :
    ThetaLowerSegment 4376832 4380928 (54662267977 / 12500) (218854746887 / 50000) := by
  exact
    packedTile4096 4376832 4380928 9 269 2092 _ _ (764591 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4380928 :
    ThetaLowerSegment 4380928 4385024 (218854746887 / 50000) (219068845527 / 50000) := by
  exact
    packedTile4096 4380928 4385024 9 280 2093 _ _ (382319 / 25000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4385024 :
    ThetaLowerSegment 4385024 4389120 (219068845527 / 50000) (54815004163 / 12500) := by
  exact
    packedTile4096 4385024 4389120 9 250 2094 _ _ (1529369 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4389120 :
    ThetaLowerSegment 4389120 4393216 (54815004163 / 12500) (219470317677 / 50000) := by
  exact
    packedTile4096 4389120 4393216 9 275 2095 _ _ (764731 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4393216 :
    ThetaLowerSegment 4393216 4397312 (219470317677 / 50000) (219670689513 / 50000) := by
  exact
    packedTile4096 4393216 4397312 9 262 2096 _ _ (382389 / 25000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4397312 :
    ThetaLowerSegment 4397312 4401408 (219670689513 / 50000) (439728380223 / 100000) := by
  exact
    packedTile4096 4397312 4401408 9 253 2096 _ _ (1529649 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4401408 :
    ThetaLowerSegment 4401408 4405504 (439728380223 / 100000) (440152118757 / 100000) := by
  exact
    packedTile4096 4401408 4405504 9 277 2097 _ _ (764871 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4405504 :
    ThetaLowerSegment 4405504 4409600 (440152118757 / 100000) (220268053671 / 50000) := by
  exact
    packedTile4096 4405504 4409600 9 251 2098 _ _ (305967 / 20000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4409600 :
    ThetaLowerSegment 4409600 4413696 (220268053671 / 50000) (220484538483 / 50000) := by
  exact
    packedTile4096 4409600 4413696 9 283 2099 _ _ (191241 / 12500) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4413696 :
    ThetaLowerSegment 4413696 4417792 (220484538483 / 50000) (110345545659 / 25000) := by
  exact
    packedTile4096 4413696 4417792 9 270 2100 _ _ (1530021 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4417792 :
    ThetaLowerSegment 4417792 4421888 (110345545659 / 25000) (220904542221 / 50000) := by
  exact
    packedTile4096 4417792 4421888 9 279 2101 _ _ (765057 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4421888 :
    ThetaLowerSegment 4421888 4425984 (220904542221 / 50000) (110559002979 / 25000) := by
  exact
    packedTile4096 4421888 4425984 9 279 2102 _ _ (765103 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4425984 :
    ThetaLowerSegment 4425984 4430080 (110559002979 / 25000) (88533205187 / 20000) := by
  exact
    packedTile4096 4425984 4430080 9 281 2103 _ _ (1530299 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4430080 :
    ThetaLowerSegment 4430080 4434176 (88533205187 / 20000) (88612785519 / 20000) := by
  exact
    packedTile4096 4430080 4434176 9 260 2104 _ _ (1530391 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4434176 :
    ThetaLowerSegment 4434176 4438272 (88612785519 / 20000) (443489402147 / 100000) := by
  exact
    packedTile4096 4434176 4438272 9 278 2105 _ _ (382621 / 25000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4438272 :
    ThetaLowerSegment 4438272 4442368 (443489402147 / 100000) (88784511031 / 20000) := by
  exact
    packedTile4096 4438272 4442368 9 283 2106 _ _ (95661 / 6250) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cell4442368 :
    ThetaLowerSegment 4442368 4446464 (88784511031 / 20000) (444338896851 / 100000) := by
  exact
    packedTile4096 4442368 4446464 9 272 2107 _ _ (382667 / 25000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4446464 :
    ThetaLowerSegment 4446464 4450560 (444338896851 / 100000) (444746079011 / 100000) := by
  exact
    packedTile4096 4446464 4450560 9 266 2108 _ _ (38269 / 2500) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cell4450560 :
    ThetaLowerSegment 4450560 4454656 (444746079011 / 100000) (445162471027 / 100000) := by
  exact
    packedTile4096 4450560 4454656 9 272 2109 _ _ (1530853 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4454656 :
    ThetaLowerSegment 4454656 4458752 (445162471027 / 100000) (445569702397 / 100000) := by
  exact
    packedTile4096 4454656 4458752 9 266 2110 _ _ (306189 / 20000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4458752 :
    ThetaLowerSegment 4458752 4462848 (445569702397 / 100000) (445989206261 / 100000) := by
  exact
    packedTile4096 4458752 4462848 9 274 2111 _ _ (382759 / 25000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4462848 :
    ThetaLowerSegment 4462848 4466944 (445989206261 / 100000) (446388830669 / 100000) := by
  exact
    packedTile4096 4462848 4466944 9 261 2112 _ _ (191391 / 12500) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4466944 :
    ThetaLowerSegment 4466944 4471040 (446388830669 / 100000) (446811447389 / 100000) := by
  exact
    packedTile4096 4466944 4471040 9 276 2113 _ _ (76561 / 5000) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cell4471040 :
    ThetaLowerSegment 4471040 4475136 (446811447389 / 100000) (447208057197 / 100000) := by
  exact
    packedTile4096 4471040 4475136 9 259 2114 _ _ (95707 / 6250) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cell4475136 :
    ThetaLowerSegment 4475136 4479232 (447208057197 / 100000) (111908063957 / 25000) := by
  exact
    packedTile4096 4475136 4479232 9 277 2115 _ _ (1531403 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4479232 :
    ThetaLowerSegment 4479232 4483328 (111908063957 / 25000) (224016753759 / 50000) := by
  exact
    packedTile4096 4479232 4483328 9 262 2116 _ _ (306299 / 20000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4483328 :
    ThetaLowerSegment 4483328 4487424 (224016753759 / 50000) (56060282777 / 12500) := by
  exact
    packedTile4096 4483328 4487424 9 293 2117 _ _ (765793 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4487424 :
    ThetaLowerSegment 4487424 4491520 (56060282777 / 12500) (448882029913 / 100000) := by
  exact
    packedTile4096 4487424 4491520 9 261 2118 _ _ (1531677 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4491520 :
    ThetaLowerSegment 4491520 4495616 (448882029913 / 100000) (449286416929 / 100000) := by
  exact
    packedTile4096 4491520 4495616 9 264 2119 _ _ (1531769 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4495616 :
    ThetaLowerSegment 4495616 4499712 (449286416929 / 100000) (449687764249 / 100000) := by
  exact
    packedTile4096 4495616 4499712 9 262 2120 _ _ (76593 / 5000) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cell4499712 :
    ThetaLowerSegment 4499712 4503808 (449687764249 / 100000) (450107518823 / 100000) := by
  exact
    packedTile4096 4499712 4503808 9 274 2121 _ _ (1531951 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4503808 :
    ThetaLowerSegment 4503808 4507904 (450107518823 / 100000) (450521170163 / 100000) := by
  exact
    packedTile4096 4503808 4507904 9 270 2122 _ _ (766021 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4507904 :
    ThetaLowerSegment 4507904 4512000 (450521170163 / 100000) (112727199953 / 25000) := by
  exact
    packedTile4096 4507904 4512000 9 253 2123 _ _ (1532133 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4512000 :
    ThetaLowerSegment 4512000 4516096 (112727199953 / 25000) (112826028401 / 25000) := by
  exact
    packedTile4096 4512000 4516096 9 258 2124 _ _ (47882 / 3125) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cell4516096 :
    ThetaLowerSegment 4516096 4520192 (112826028401 / 25000) (112930225753 / 25000) := by
  exact
    packedTile4096 4516096 4520192 9 272 2125 _ _ (766157 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4520192 :
    ThetaLowerSegment 4520192 4524288 (112930225753 / 25000) (452108601477 / 100000) := by
  exact
    packedTile4096 4520192 4524288 9 253 2126 _ _ (306481 / 20000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4524288 :
    ThetaLowerSegment 4524288 4528384 (452108601477 / 100000) (452520842901 / 100000) := by
  exact
    packedTile4096 4524288 4528384 9 269 2127 _ _ (95781 / 6250) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cell4528384 :
    ThetaLowerSegment 4528384 4532480 (452520842901 / 100000) (452923913019 / 100000) := by
  exact
    packedTile4096 4528384 4532480 9 263 2128 _ _ (766293 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4532480 :
    ThetaLowerSegment 4532480 4536576 (452923913019 / 100000) (453320876103 / 100000) := by
  exact
    packedTile4096 4532480 4536576 9 259 2128 _ _ (383169 / 25000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4536576 :
    ThetaLowerSegment 4536576 4540672 (453320876103 / 100000) (226863529679 / 50000) := by
  exact
    packedTile4096 4536576 4540672 9 265 2129 _ _ (1532767 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4540672 :
    ThetaLowerSegment 4540672 4544768 (226863529679 / 50000) (11353369983 / 2500) := by
  exact
    packedTile4096 4540672 4544768 9 266 2130 _ _ (1532857 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4544768 :
    ThetaLowerSegment 4544768 4548864 (11353369983 / 2500) (454544096169 / 100000) := by
  exact
    packedTile4096 4544768 4548864 9 267 2131 _ _ (1532947 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4548864 :
    ThetaLowerSegment 4548864 4552960 (454544096169 / 100000) (454951884011 / 100000) := by
  exact
    packedTile4096 4548864 4552960 9 266 2132 _ _ (1533037 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4552960 :
    ThetaLowerSegment 4552960 4557056 (454951884011 / 100000) (455387292079 / 100000) := by
  exact
    packedTile4096 4552960 4557056 9 284 2133 _ _ (1533127 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4557056 :
    ThetaLowerSegment 4557056 4561152 (455387292079 / 100000) (455761397027 / 100000) := by
  exact
    packedTile4096 4557056 4561152 9 244 2134 _ _ (1533217 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4561152 :
    ThetaLowerSegment 4561152 4565248 (455761397027 / 100000) (456206056057 / 100000) := by
  exact
    packedTile4096 4561152 4565248 9 290 2135 _ _ (1533307 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4565248 :
    ThetaLowerSegment 4565248 4569344 (456206056057 / 100000) (57078467529 / 12500) := by
  exact
    packedTile4096 4565248 4569344 9 275 2136 _ _ (1533397 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4569344 :
    ThetaLowerSegment 4569344 4573440 (57078467529 / 12500) (457000377573 / 100000) := by
  exact
    packedTile4096 4569344 4573440 9 243 2137 _ _ (1533487 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4573440 :
    ThetaLowerSegment 4573440 4577536 (457000377573 / 100000) (146376057 / 32) := by
  exact
    packedTile4096 4573440 4577536 9 277 2138 _ _ (191697 / 12500) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4577536 :
    ThetaLowerSegment 4577536 4581632 (146376057 / 32) (457842335277 / 100000) := by
  exact
    packedTile4096 4577536 4581632 9 272 2139 _ _ (766833 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4581632 :
    ThetaLowerSegment 4581632 4585728 (457842335277 / 100000) (458253381617 / 100000) := by
  exact
    packedTile4096 4581632 4585728 9 268 2140 _ _ (306751 / 20000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4585728 :
    ThetaLowerSegment 4585728 4589824 (458253381617 / 100000) (458652181057 / 100000) := by
  exact
    packedTile4096 4585728 4589824 9 260 2141 _ _ (383461 / 25000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4589824 :
    ThetaLowerSegment 4589824 4593920 (458652181057 / 100000) (459074012907 / 100000) := by
  exact
    packedTile4096 4589824 4593920 9 275 2142 _ _ (766967 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4593920 :
    ThetaLowerSegment 4593920 4598016 (459074012907 / 100000) (459488199117 / 100000) := by
  exact
    packedTile4096 4593920 4598016 9 270 2143 _ _ (1534023 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4598016 :
    ThetaLowerSegment 4598016 4602112 (459488199117 / 100000) (459876329453 / 100000) := by
  exact
    packedTile4096 4598016 4602112 9 253 2144 _ _ (47941 / 3125) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cell4602112 :
    ThetaLowerSegment 4602112 4606208 (459876329453 / 100000) (460287495321 / 100000) := by
  exact
    packedTile4096 4602112 4606208 9 268 2145 _ _ (1534201 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4606208 :
    ThetaLowerSegment 4606208 4610304 (460287495321 / 100000) (460714027941 / 100000) := by
  exact
    packedTile4096 4606208 4610304 9 278 2146 _ _ (153429 / 10000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4610304 :
    ThetaLowerSegment 4610304 4614400 (460714027941 / 100000) (461131379029 / 100000) := by
  exact
    packedTile4096 4610304 4614400 9 272 2147 _ _ (1534379 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4614400 :
    ThetaLowerSegment 4614400 4618496 (461131379029 / 100000) (461534944113 / 100000) := by
  exact
    packedTile4096 4614400 4618496 9 263 2148 _ _ (383617 / 25000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4618496 :
    ThetaLowerSegment 4618496 4622592 (461534944113 / 100000) (461933928673 / 100000) := by
  exact
    packedTile4096 4618496 4622592 9 260 2149 _ _ (383639 / 25000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4622592 :
    ThetaLowerSegment 4622592 4626688 (461933928673 / 100000) (462366698563 / 100000) := by
  exact
    packedTile4096 4622592 4626688 9 282 2150 _ _ (306929 / 20000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4626688 :
    ThetaLowerSegment 4626688 4630784 (462366698563 / 100000) (462767264137 / 100000) := by
  exact
    packedTile4096 4626688 4630784 9 261 2150 _ _ (767367 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4630784 :
    ThetaLowerSegment 4630784 4634880 (462767264137 / 100000) (463161713391 / 100000) := by
  exact
    packedTile4096 4630784 4634880 9 257 2151 _ _ (767411 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4634880 :
    ThetaLowerSegment 4634880 4638976 (463161713391 / 100000) (9271492089 / 2000) := by
  exact
    packedTile4096 4634880 4638976 9 269 2152 _ _ (1534911 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4638976 :
    ThetaLowerSegment 4638976 4643072 (9271492089 / 2000) (463978309187 / 100000) := by
  exact
    packedTile4096 4638976 4643072 9 263 2153 _ _ (1534999 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4643072 :
    ThetaLowerSegment 4643072 4647168 (463978309187 / 100000) (58048522177 / 12500) := by
  exact
    packedTile4096 4643072 4647168 9 267 2154 _ _ (1535087 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4647168 :
    ThetaLowerSegment 4647168 4651264 (58048522177 / 12500) (464801139491 / 100000) := by
  exact
    packedTile4096 4647168 4651264 9 269 2155 _ _ (61407 / 4000) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cell4651264 :
    ThetaLowerSegment 4651264 4655360 (464801139491 / 100000) (232591709989 / 50000) := by
  exact
    packedTile4096 4651264 4655360 9 249 2156 _ _ (1535263 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4655360 :
    ThetaLowerSegment 4655360 4659456 (232591709989 / 50000) (465574934483 / 100000) := by
  exact
    packedTile4096 4655360 4659456 9 255 2157 _ _ (1535351 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4659456 :
    ThetaLowerSegment 4659456 4663552 (465574934483 / 100000) (116497759613 / 25000) := by
  exact
    packedTile4096 4659456 4663552 9 271 2158 _ _ (1535439 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4663552 :
    ThetaLowerSegment 4663552 4667648 (116497759613 / 25000) (233199744317 / 50000) := by
  exact
    packedTile4096 4663552 4667648 9 266 2159 _ _ (1535527 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4667648 :
    ThetaLowerSegment 4667648 4671744 (233199744317 / 50000) (58352530893 / 12500) := by
  exact
    packedTile4096 4667648 4671744 9 274 2160 _ _ (307123 / 20000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4671744 :
    ThetaLowerSegment 4671744 4675840 (58352530893 / 12500) (747593019 / 160) := by
  exact
    packedTile4096 4671744 4675840 9 277 2161 _ _ (1535703 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4675840 :
    ThetaLowerSegment 4675840 4679936 (747593019 / 160) (3741343833 / 800) := by
  exact
    packedTile4096 4675840 4679936 9 275 2162 _ _ (153579 / 10000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4679936 :
    ThetaLowerSegment 4679936 4684032 (3741343833 / 800) (18723613823 / 4000) := by
  exact
    packedTile4096 4679936 4684032 9 275 2163 _ _ (767939 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4684032 :
    ThetaLowerSegment 4684032 4688128 (18723613823 / 4000) (93703468769 / 20000) := by
  exact
    packedTile4096 4684032 4688128 9 278 2164 _ _ (307193 / 20000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4688128 :
    ThetaLowerSegment 4688128 4692224 (93703468769 / 20000) (234449910521 / 50000) := by
  exact
    packedTile4096 4688128 4692224 9 249 2165 _ _ (1536053 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4692224 :
    ThetaLowerSegment 4692224 4696320 (234449910521 / 50000) (234663433981 / 50000) := by
  exact
    packedTile4096 4692224 4696320 9 278 2166 _ _ (76807 / 5000) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cell4696320 :
    ThetaLowerSegment 4696320 4700416 (234663433981 / 50000) (469737040571 / 100000) := by
  exact
    packedTile4096 4696320 4700416 9 267 2167 _ _ (1536227 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4700416 :
    ThetaLowerSegment 4700416 4704512 (469737040571 / 100000) (235078227283 / 50000) := by
  exact
    packedTile4096 4700416 4704512 9 273 2168 _ _ (307263 / 20000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4704512 :
    ThetaLowerSegment 4704512 4708608 (235078227283 / 50000) (235273350337 / 50000) := by
  exact
    packedTile4096 4704512 4708608 9 254 2168 _ _ (768201 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4708608 :
    ThetaLowerSegment 4708608 4712704 (235273350337 / 50000) (470950797281 / 100000) := by
  exact
    packedTile4096 4708608 4712704 9 263 2169 _ _ (1536489 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4712704 :
    ThetaLowerSegment 4712704 4716800 (470950797281 / 100000) (94271290669 / 20000) := by
  exact
    packedTile4096 4712704 4716800 9 264 2170 _ _ (48018 / 3125) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cell4716800 :
    ThetaLowerSegment 4716800 4720896 (94271290669 / 20000) (235892591161 / 50000) := by
  exact
    packedTile4096 4716800 4720896 9 279 2171 _ _ (1536663 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4720896 :
    ThetaLowerSegment 4720896 4724992 (235892591161 / 50000) (236089295033 / 50000) := by
  exact
    packedTile4096 4720896 4724992 9 256 2172 _ _ (1536749 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4724992 :
    ThetaLowerSegment 4724992 4729088 (236089295033 / 50000) (236292925803 / 50000) := by
  exact
    packedTile4096 4724992 4729088 9 265 2173 _ _ (384209 / 25000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4729088 :
    ThetaLowerSegment 4729088 4733184 (236292925803 / 50000) (473008505431 / 100000) := by
  exact
    packedTile4096 4729088 4733184 9 275 2174 _ _ (1536923 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4733184 :
    ThetaLowerSegment 4733184 4737280 (473008505431 / 100000) (2959002531 / 625) := by
  exact
    packedTile4096 4733184 4737280 9 281 2175 _ _ (1537009 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4737280 :
    ThetaLowerSegment 4737280 4741376 (2959002531 / 625) (59229429829 / 12500) := by
  exact
    packedTile4096 4737280 4741376 9 257 2176 _ _ (192137 / 12500) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4741376 :
    ThetaLowerSegment 4741376 4745472 (59229429829 / 12500) (11856031367 / 2500) := by
  exact
    packedTile4096 4741376 4745472 9 264 2177 _ _ (768591 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4745472 :
    ThetaLowerSegment 4745472 4749568 (11856031367 / 2500) (474645556427 / 100000) := by
  exact
    packedTile4096 4745472 4749568 9 263 2178 _ _ (1537269 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4749568 :
    ThetaLowerSegment 4749568 4753664 (474645556427 / 100000) (237514178911 / 50000) := by
  exact
    packedTile4096 4749568 4753664 9 249 2179 _ _ (307471 / 20000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4753664 :
    ThetaLowerSegment 4753664 4757760 (237514178911 / 50000) (29715601041 / 6250) := by
  exact
    packedTile4096 4753664 4757760 9 274 2180 _ _ (1537441 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4757760 :
    ThetaLowerSegment 4757760 4761856 (29715601041 / 6250) (237935449527 / 50000) := by
  exact
    packedTile4096 4757760 4761856 9 274 2181 _ _ (1537527 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4761856 :
    ThetaLowerSegment 4761856 4765952 (237935449527 / 50000) (238141489669 / 50000) := by
  exact
    packedTile4096 4761856 4765952 9 268 2182 _ _ (1537613 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4765952 :
    ThetaLowerSegment 4765952 4770048 (238141489669 / 50000) (476690469573 / 100000) := by
  exact
    packedTile4096 4765952 4770048 9 265 2183 _ _ (1537699 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4770048 :
    ThetaLowerSegment 4770048 4774144 (476690469573 / 100000) (477059537973 / 100000) := by
  exact
    packedTile4096 4770048 4774144 9 240 2184 _ _ (307557 / 20000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4774144 :
    ThetaLowerSegment 4774144 4778240 (477059537973 / 100000) (5968569103 / 1250) := by
  exact
    packedTile4096 4774144 4778240 9 277 2184 _ _ (1537871 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4778240 :
    ThetaLowerSegment 4778240 4782336 (5968569103 / 1250) (119474425179 / 25000) := by
  exact
    packedTile4096 4778240 4782336 9 268 2185 _ _ (1537957 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4782336 :
    ThetaLowerSegment 4782336 4786432 (119474425179 / 25000) (239148026797 / 50000) := by
  exact
    packedTile4096 4782336 4786432 9 259 2186 _ _ (769021 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4786432 :
    ThetaLowerSegment 4786432 4790528 (239148026797 / 50000) (239352597821 / 50000) := by
  exact
    packedTile4096 4786432 4790528 9 266 2187 _ _ (96133 / 6250) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cell4790528 :
    ThetaLowerSegment 4790528 4794624 (239352597821 / 50000) (47909282557 / 10000) := by
  exact
    packedTile4096 4790528 4794624 9 252 2188 _ _ (769107 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4794624 :
    ThetaLowerSegment 4794624 4798720 (47909282557 / 10000) (479506628001 / 100000) := by
  exact
    packedTile4096 4794624 4798720 9 269 2189 _ _ (1538299 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4798720 :
    ThetaLowerSegment 4798720 4802816 (479506628001 / 100000) (479928145217 / 100000) := by
  exact
    packedTile4096 4798720 4802816 9 274 2190 _ _ (96149 / 6250) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cell4802816 :
    ThetaLowerSegment 4802816 4806912 (479928145217 / 100000) (480360455287 / 100000) := by
  exact
    packedTile4096 4802816 4806912 9 281 2191 _ _ (153847 / 10000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4806912 :
    ThetaLowerSegment 4806912 4811008 (480360455287 / 100000) (240374854851 / 50000) := by
  exact
    packedTile4096 4806912 4811008 9 253 2192 _ _ (307711 / 20000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4811008 :
    ThetaLowerSegment 4811008 4815104 (240374854851 / 50000) (240577186011 / 50000) := by
  exact
    packedTile4096 4811008 4815104 9 263 2193 _ _ (19233 / 1250) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cell4815104 :
    ThetaLowerSegment 4815104 4819200 (240577186011 / 50000) (481577521397 / 100000) := by
  exact
    packedTile4096 4815104 4819200 9 275 2194 _ _ (61549 / 4000) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cell4819200 :
    ThetaLowerSegment 4819200 4823296 (481577521397 / 100000) (481991461287 / 100000) := by
  exact
    packedTile4096 4819200 4823296 9 269 2195 _ _ (153881 / 10000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4823296 :
    ThetaLowerSegment 4823296 4827392 (481991461287 / 100000) (482363873877 / 100000) := by
  exact
    packedTile4096 4823296 4827392 9 242 2196 _ _ (307779 / 20000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4827392 :
    ThetaLowerSegment 4827392 4831488 (482363873877 / 100000) (482762469697 / 100000) := by
  exact
    packedTile4096 4827392 4831488 9 259 2197 _ _ (76949 / 5000) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cell4831488 :
    ThetaLowerSegment 4831488 4835584 (482762469697 / 100000) (120799506273 / 25000) := by
  exact
    packedTile4096 4831488 4835584 9 283 2198 _ _ (307813 / 20000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4835584 :
    ThetaLowerSegment 4835584 4839680 (120799506273 / 25000) (60454777749 / 12500) := by
  exact
    packedTile4096 4835584 4839680 9 286 2198 _ _ (30783 / 2000) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cell4839680 :
    ThetaLowerSegment 4839680 4843776 (60454777749 / 12500) (60504033237 / 12500) := by
  exact
    packedTile4096 4839680 4843776 9 256 2199 _ _ (769617 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4843776 :
    ThetaLowerSegment 4843776 4847872 (60504033237 / 12500) (96886805631 / 20000) := by
  exact
    packedTile4096 4843776 4847872 9 261 2200 _ _ (1539319 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4847872 :
    ThetaLowerSegment 4847872 4851968 (96886805631 / 20000) (96971472851 / 20000) := by
  exact
    packedTile4096 4847872 4851968 9 275 2201 _ _ (384851 / 25000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4851968 :
    ThetaLowerSegment 4851968 4856064 (96971472851 / 20000) (97051526227 / 20000) := by
  exact
    packedTile4096 4851968 4856064 9 260 2202 _ _ (48109 / 3125) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cell4856064 :
    ThetaLowerSegment 4856064 4860160 (97051526227 / 20000) (485664078143 / 100000) := by
  exact
    packedTile4096 4856064 4860160 9 264 2203 _ _ (384893 / 25000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4860160 :
    ThetaLowerSegment 4860160 4864256 (485664078143 / 100000) (60760550563 / 12500) := by
  exact
    packedTile4096 4860160 4864256 9 273 2204 _ _ (1539657 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4864256 :
    ThetaLowerSegment 4864256 4868352 (60760550563 / 12500) (486504753797 / 100000) := by
  exact
    packedTile4096 4864256 4868352 9 273 2205 _ _ (1539741 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4868352 :
    ThetaLowerSegment 4868352 4872448 (486504753797 / 100000) (486920506547 / 100000) := by
  exact
    packedTile4096 4868352 4872448 9 270 2206 _ _ (61593 / 4000) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cell4872448 :
    ThetaLowerSegment 4872448 4876544 (486920506547 / 100000) (30456496493 / 6250) := by
  exact
    packedTile4096 4872448 4876544 9 249 2207 _ _ (1539909 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4876544 :
    ThetaLowerSegment 4876544 4880640 (30456496493 / 6250) (487721281991 / 100000) := by
  exact
    packedTile4096 4876544 4880640 9 271 2208 _ _ (1539993 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4880640 :
    ThetaLowerSegment 4880640 4884736 (487721281991 / 100000) (244069321429 / 50000) := by
  exact
    packedTile4096 4880640 4884736 9 271 2209 _ _ (1540077 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4884736 :
    ThetaLowerSegment 4884736 4888832 (244069321429 / 50000) (488559106811 / 100000) := by
  exact
    packedTile4096 4884736 4888832 9 273 2210 _ _ (1540161 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4888832 :
    ThetaLowerSegment 4888832 4892928 (488559106811 / 100000) (122246438669 / 25000) := by
  exact
    packedTile4096 4888832 4892928 9 277 2211 _ _ (308049 / 20000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4892928 :
    ThetaLowerSegment 4892928 4897024 (122246438669 / 25000) (30588950507 / 6250) := by
  exact
    packedTile4096 4892928 4897024 9 284 2211 _ _ (1540329 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4897024 :
    ThetaLowerSegment 4897024 4905216 (30588950507 / 6250) (122561061927 / 25000) := by
  exact
    packedTile4096 4897024 4905216 10 533 2212 _ _ (385103 / 25000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4905216 :
    ThetaLowerSegment 4905216 4913408 (122561061927 / 25000) (491059213999 / 100000) := by
  exact
    packedTile4096 4905216 4913408 10 529 2214 _ _ (1540579 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4913408 :
    ThetaLowerSegment 4913408 4921600 (491059213999 / 100000) (491881972363 / 100000) := by
  exact
    packedTile4096 4913408 4921600 10 534 2216 _ _ (770373 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4921600 :
    ThetaLowerSegment 4921600 4929792 (491881972363 / 100000) (246347016757 / 50000) := by
  exact
    packedTile4096 4921600 4929792 10 527 2218 _ _ (1540913 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4929792 :
    ThetaLowerSegment 4929792 4937984 (246347016757 / 50000) (98701852861 / 20000) := by
  exact
    packedTile4096 4929792 4937984 10 529 2220 _ _ (1541079 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4937984 :
    ThetaLowerSegment 4937984 4946176 (98701852861 / 20000) (98870773313 / 20000) := by
  exact
    packedTile4096 4937984 4946176 10 548 2222 _ _ (308249 / 20000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4946176 :
    ThetaLowerSegment 4946176 4954368 (98870773313 / 20000) (247586177903 / 50000) := by
  exact
    packedTile4096 4946176 4954368 10 531 2224 _ _ (1541411 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4954368 :
    ThetaLowerSegment 4954368 4962560 (247586177903 / 50000) (49599247477 / 10000) := by
  exact
    packedTile4096 4954368 4962560 10 532 2225 _ _ (1541577 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4962560 :
    ThetaLowerSegment 4962560 4970752 (49599247477 / 10000) (62103319649 / 12500) := by
  exact
    packedTile4096 4962560 4970752 10 541 2227 _ _ (770871 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4970752 :
    ThetaLowerSegment 4970752 4978944 (62103319649 / 12500) (2488326773 / 500) := by
  exact
    packedTile4096 4970752 4978944 10 544 2229 _ _ (1541907 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4978944 :
    ThetaLowerSegment 4978944 4987136 (2488326773 / 500) (24924903647 / 5000) := by
  exact
    packedTile4096 4978944 4987136 10 540 2231 _ _ (1542071 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4987136 :
    ThetaLowerSegment 4987136 4995328 (24924903647 / 5000) (124830406741 / 25000) := by
  exact
    packedTile4096 4987136 4995328 10 534 2233 _ _ (385559 / 25000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell4995328 :
    ThetaLowerSegment 4995328 5003520 (124830406741 / 25000) (125029376341 / 25000) := by
  exact
    packedTile4096 4995328 5003520 10 516 2235 _ _ (1928 / 125) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cell5003520 :
    ThetaLowerSegment 5003520 5011712 (125029376341 / 25000) (62615918933 / 12500) := by
  exact
    packedTile4096 5003520 5011712 10 525 2236 _ _ (385641 / 25000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell5011712 :
    ThetaLowerSegment 5011712 5019904 (62615918933 / 12500) (250869412933 / 50000) := by
  exact
    packedTile4096 5011712 5019904 10 526 2238 _ _ (1542727 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell5019904 :
    ThetaLowerSegment 5019904 5028096 (250869412933 / 50000) (502576615679 / 100000) := by
  exact
    packedTile4096 5019904 5028096 10 543 2240 _ _ (1542891 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell5028096 :
    ThetaLowerSegment 5028096 5036288 (502576615679 / 100000) (503383632921 / 100000) := by
  exact
    packedTile4096 5028096 5036288 10 523 2242 _ _ (771527 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell5036288 :
    ThetaLowerSegment 5036288 5044480 (503383632921 / 100000) (504195364537 / 100000) := by
  exact
    packedTile4096 5036288 5044480 10 526 2244 _ _ (96451 / 6250) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell5044480 :
    ThetaLowerSegment 5044480 5052672 (504195364537 / 100000) (252498189119 / 50000) := by
  exact
    packedTile4096 5044480 5052672 10 519 2245 _ _ (1543379 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell5052672 :
    ThetaLowerSegment 5052672 5060864 (252498189119 / 50000) (505843782247 / 100000) := by
  exact
    packedTile4096 5052672 5060864 10 549 2247 _ _ (1543541 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell5060864 :
    ThetaLowerSegment 5060864 5069056 (505843782247 / 100000) (101328066599 / 20000) := by
  exact
    packedTile4096 5060864 5069056 10 516 2249 _ _ (1543703 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell5069056 :
    ThetaLowerSegment 5069056 5077248 (101328066599 / 20000) (6343290163 / 1250) := by
  exact
    packedTile4096 5069056 5077248 10 533 2251 _ _ (308773 / 20000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell5077248 :
    ThetaLowerSegment 5077248 5085440 (6343290163 / 1250) (127073474757 / 25000) := by
  exact
    packedTile4096 5077248 5085440 10 538 2253 _ _ (772013 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell5085440 :
    ThetaLowerSegment 5085440 5093632 (127073474757 / 25000) (15909904726 / 3125) := by
  exact
    packedTile4096 5085440 5093632 10 533 2255 _ _ (386047 / 25000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell5093632 :
    ThetaLowerSegment 5093632 5101824 (15909904726 / 3125) (509943177947 / 100000) := by
  exact
    packedTile4096 5093632 5101824 10 535 2256 _ _ (1544349 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell5101824 :
    ThetaLowerSegment 5101824 5110016 (509943177947 / 100000) (31920197187 / 6250) := by
  exact
    packedTile4096 5101824 5110016 10 505 2258 _ _ (1544509 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell5110016 :
    ThetaLowerSegment 5110016 5118208 (31920197187 / 6250) (255770142711 / 50000) := by
  exact
    packedTile4096 5110016 5118208 10 529 2260 _ _ (154467 / 10000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell5118208 :
    ThetaLowerSegment 5118208 5126400 (255770142711 / 50000) (128095554443 / 25000) := by
  exact
    packedTile4096 5118208 5126400 10 545 2262 _ _ (154483 / 10000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell5126400 :
    ThetaLowerSegment 5126400 5134592 (128095554443 / 25000) (64150132809 / 12500) := by
  exact
    packedTile4096 5126400 5134592 10 530 2264 _ _ (154499 / 10000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell5134592 :
    ThetaLowerSegment 5134592 5142784 (64150132809 / 12500) (257010768561 / 50000) := by
  exact
    packedTile4096 5134592 5142784 10 531 2265 _ _ (30903 / 2000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell5142784 :
    ThetaLowerSegment 5142784 5150976 (257010768561 / 50000) (514823552493 / 100000) := by
  exact
    packedTile4096 5142784 5150976 10 519 2267 _ _ (1545309 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell5150976 :
    ThetaLowerSegment 5150976 5159168 (514823552493 / 100000) (515644196001 / 100000) := by
  exact
    packedTile4096 5150976 5159168 10 531 2269 _ _ (386367 / 25000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell5159168 :
    ThetaLowerSegment 5159168 5167360 (515644196001 / 100000) (258226279461 / 50000) := by
  exact
    packedTile4096 5159168 5167360 10 523 2271 _ _ (1545627 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell5167360 :
    ThetaLowerSegment 5167360 5175552 (258226279461 / 50000) (51728419179 / 10000) := by
  exact
    packedTile4096 5167360 5175552 10 538 2273 _ _ (772893 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell5175552 :
    ThetaLowerSegment 5175552 5183744 (51728419179 / 10000) (259033992699 / 50000) := by
  exact
    packedTile4096 5175552 5183744 10 507 2274 _ _ (193243 / 12500) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell5183744 :
    ThetaLowerSegment 5183744 5191936 (259033992699 / 50000) (259443709729 / 50000) := by
  exact
    packedTile4096 5183744 5191936 10 530 2276 _ _ (773051 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell5191936 :
    ThetaLowerSegment 5191936 5200128 (259443709729 / 50000) (259853468629 / 50000) := by
  exact
    packedTile4096 5191936 5200128 10 530 2278 _ _ (77313 / 5000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell5200128 :
    ThetaLowerSegment 5200128 5208320 (259853468629 / 50000) (26027796037 / 5000) := by
  exact
    packedTile4096 5200128 5208320 10 549 2280 _ _ (773209 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell5208320 :
    ThetaLowerSegment 5208320 5216512 (26027796037 / 5000) (52137560549 / 10000) := by
  exact
    packedTile4096 5208320 5216512 10 530 2282 _ _ (61863 / 4000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell5216512 :
    ThetaLowerSegment 5216512 5224704 (52137560549 / 10000) (52218763979 / 10000) := by
  exact
    packedTile4096 5216512 5224704 10 525 2283 _ _ (386683 / 25000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell5224704 :
    ThetaLowerSegment 5224704 5232896 (52218763979 / 10000) (6537593637 / 1250) := by
  exact
    packedTile4096 5224704 5232896 10 530 2285 _ _ (1546889 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell5232896 :
    ThetaLowerSegment 5232896 5241088 (6537593637 / 1250) (16369897113 / 3125) := by
  exact
    packedTile4096 5232896 5241088 10 536 2287 _ _ (773523 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell5241088 :
    ThetaLowerSegment 5241088 5249280 (16369897113 / 3125) (262336871949 / 50000) := by
  exact
    packedTile4096 5241088 5249280 10 541 2289 _ _ (773601 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell5249280 :
    ThetaLowerSegment 5249280 5257472 (262336871949 / 50000) (65686730521 / 12500) := by
  exact
    packedTile4096 5249280 5257472 10 530 2291 _ _ (1547359 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell5257472 :
    ThetaLowerSegment 5257472 5265664 (65686730521 / 12500) (263160108589 / 50000) := by
  exact
    packedTile4096 5257472 5265664 10 534 2292 _ _ (309503 / 20000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell5265664 :
    ThetaLowerSegment 5265664 5273856 (263160108589 / 50000) (263576431819 / 50000) := by
  exact
    packedTile4096 5265664 5273856 10 538 2294 _ _ (154767 / 10000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell5273856 :
    ThetaLowerSegment 5273856 5282048 (263576431819 / 50000) (263974223101 / 50000) := by
  exact
    packedTile4096 5273856 5282048 10 514 2296 _ _ (773913 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell5282048 :
    ThetaLowerSegment 5282048 5290240 (263974223101 / 50000) (528761136227 / 100000) := by
  exact
    packedTile4096 5282048 5290240 10 525 2298 _ _ (1547981 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell5290240 :
    ThetaLowerSegment 5290240 5298432 (528761136227 / 100000) (529590937123 / 100000) := by
  exact
    packedTile4096 5290240 5298432 10 536 2300 _ _ (193517 / 12500) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell5298432 :
    ThetaLowerSegment 5298432 5306624 (529590937123 / 100000) (132606366493 / 25000) := by
  exact
    packedTile4096 5298432 5306624 10 539 2301 _ _ (1548291 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell5306624 :
    ThetaLowerSegment 5306624 5314816 (132606366493 / 25000) (531222915147 / 100000) := by
  exact
    packedTile4096 5306624 5314816 10 515 2303 _ _ (309689 / 20000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell5314816 :
    ThetaLowerSegment 5314816 5323008 (531222915147 / 100000) (266014867613 / 50000) := by
  exact
    packedTile4096 5314816 5323008 10 521 2305 _ _ (1548599 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell5323008 :
    ThetaLowerSegment 5323008 5331200 (266014867613 / 50000) (532858318081 / 100000) := by
  exact
    packedTile4096 5323008 5331200 10 535 2307 _ _ (1548753 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell5331200 :
    ThetaLowerSegment 5331200 5339392 (532858318081 / 100000) (266840393849 / 50000) := by
  exact
    packedTile4096 5331200 5339392 10 531 2308 _ _ (1548907 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell5339392 :
    ThetaLowerSegment 5339392 5347584 (266840393849 / 50000) (534518829699 / 100000) := by
  exact
    packedTile4096 5339392 5347584 10 541 2310 _ _ (1549061 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell5347584 :
    ThetaLowerSegment 5347584 5355776 (534518829699 / 100000) (107063025139 / 20000) := by
  exact
    packedTile4096 5347584 5355776 10 514 2312 _ _ (774607 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell5355776 :
    ThetaLowerSegment 5355776 5363968 (107063025139 / 20000) (268067370419 / 50000) := by
  exact
    packedTile4096 5355776 5363968 10 529 2314 _ _ (1549367 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell5363968 :
    ThetaLowerSegment 5363968 5372160 (268067370419 / 50000) (268462498019 / 50000) := by
  exact
    packedTile4096 5363968 5372160 10 510 2316 _ _ (19369 / 1250) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell5372160 :
    ThetaLowerSegment 5372160 5380352 (268462498019 / 50000) (268890207767 / 50000) := by
  exact
    packedTile4096 5372160 5380352 10 552 2317 _ _ (1549673 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell5380352 :
    ThetaLowerSegment 5380352 5388544 (268890207767 / 50000) (538618870859 / 100000) := by
  exact
    packedTile4096 5380352 5388544 10 541 2319 _ _ (61993 / 4000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell5388544 :
    ThetaLowerSegment 5388544 5396736 (538618870859 / 100000) (269711654461 / 50000) := by
  exact
    packedTile4096 5388544 5396736 10 519 2321 _ _ (1549977 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell5396736 :
    ThetaLowerSegment 5396736 5404928 (269711654461 / 50000) (540221625357 / 100000) := by
  exact
    packedTile4096 5396736 5404928 10 515 2323 _ _ (1550129 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell5404928 :
    ThetaLowerSegment 5404928 5413120 (540221625357 / 100000) (21641606949 / 4000) := by
  exact
    packedTile4096 5404928 5413120 10 528 2324 _ _ (1550281 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell5413120 :
    ThetaLowerSegment 5413120 5421312 (21641606949 / 4000) (541852600093 / 100000) := by
  exact
    packedTile4096 5413120 5421312 10 524 2326 _ _ (48451 / 3125) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell5421312 :
    ThetaLowerSegment 5421312 5429504 (541852600093 / 100000) (542686813747 / 100000) := by
  exact
    packedTile4096 5421312 5429504 10 538 2328 _ _ (1550583 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell5429504 :
    ThetaLowerSegment 5429504 5437696 (542686813747 / 100000) (543505601299 / 100000) := by
  exact
    packedTile4096 5429504 5437696 10 528 2330 _ _ (775367 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell5437696 :
    ThetaLowerSegment 5437696 5445888 (543505601299 / 100000) (136079953981 / 25000) := by
  exact
    packedTile4096 5437696 5445888 10 525 2331 _ _ (310177 / 20000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell5445888 :
    ThetaLowerSegment 5445888 5454080 (136079953981 / 25000) (136289343841 / 25000) := by
  exact
    packedTile4096 5445888 5454080 10 540 2333 _ _ (387759 / 25000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell5454080 :
    ThetaLowerSegment 5454080 5462272 (136289343841 / 25000) (27299440553 / 5000) := by
  exact
    packedTile4096 5454080 5462272 10 536 2335 _ _ (775593 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell5462272 :
    ThetaLowerSegment 5462272 5470464 (27299440553 / 5000) (136697325109 / 25000) := by
  exact
    packedTile4096 5462272 5470464 10 516 2337 _ _ (193917 / 12500) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell5470464 :
    ThetaLowerSegment 5470464 5478656 (136697325109 / 25000) (54759452167 / 10000) := by
  exact
    packedTile4096 5470464 5478656 10 519 2338 _ _ (775743 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell5478656 :
    ThetaLowerSegment 5478656 5486848 (54759452167 / 10000) (438733511 / 80) := by
  exact
    packedTile4096 5478656 5486848 10 530 2340 _ _ (387909 / 25000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell5486848 :
    ThetaLowerSegment 5486848 5495040 (438733511 / 80) (13730673013 / 2500) := by
  exact
    packedTile4096 5486848 5495040 10 522 2342 _ _ (310357 / 20000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell5495040 :
    ThetaLowerSegment 5495040 5503232 (13730673013 / 2500) (275027050671 / 50000) := by
  exact
    packedTile4096 5495040 5503232 10 533 2344 _ _ (775967 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell5503232 :
    ThetaLowerSegment 5503232 5511424 (275027050671 / 50000) (550865840751 / 100000) := by
  exact
    packedTile4096 5503232 5511424 10 523 2345 _ _ (1552083 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell5511424 :
    ThetaLowerSegment 5511424 5519616 (550865840751 / 100000) (551657479071 / 100000) := by
  exact
    packedTile4096 5511424 5519616 10 510 2347 _ _ (194029 / 12500) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell5519616 :
    ThetaLowerSegment 5519616 5527808 (551657479071 / 100000) (552460059531 / 100000) := by
  exact
    packedTile4096 5519616 5527808 10 517 2349 _ _ (77619 / 5000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell5527808 :
    ThetaLowerSegment 5527808 5536000 (552460059531 / 100000) (276654646447 / 50000) := by
  exact
    packedTile4096 5527808 5536000 10 547 2351 _ _ (1552529 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell5536000 :
    ThetaLowerSegment 5536000 5544192 (276654646447 / 50000) (138525289541 / 25000) := by
  exact
    packedTile4096 5536000 5544192 10 510 2352 _ _ (1552677 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell5544192 :
    ThetaLowerSegment 5544192 5552384 (138525289541 / 25000) (138727156791 / 25000) := by
  exact
    packedTile4096 5544192 5552384 10 520 2354 _ _ (62113 / 4000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell5552384 :
    ThetaLowerSegment 5552384 5560576 (138727156791 / 25000) (138930596123 / 25000) := by
  exact
    packedTile4096 5552384 5560576 10 524 2356 _ _ (388243 / 25000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell5560576 :
    ThetaLowerSegment 5560576 5568768 (138930596123 / 25000) (139136384523 / 25000) := by
  exact
    packedTile4096 5560576 5568768 10 530 2358 _ _ (9707 / 625) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cell5568768 :
    ThetaLowerSegment 5568768 5576960 (139136384523 / 25000) (557376535937 / 100000) := by
  exact
    packedTile4096 5568768 5576960 10 535 2359 _ _ (1553267 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell5576960 :
    ThetaLowerSegment 5576960 5585152 (557376535937 / 100000) (558196738529 / 100000) := by
  exact
    packedTile4096 5576960 5585152 10 528 2361 _ _ (776707 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell5585152 :
    ThetaLowerSegment 5585152 5593344 (558196738529 / 100000) (139749205611 / 25000) := by
  exact
    packedTile4096 5585152 5593344 10 515 2363 _ _ (1553561 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell5593344 :
    ThetaLowerSegment 5593344 5601536 (139749205611 / 25000) (22392997931 / 4000) := by
  exact
    packedTile4096 5593344 5601536 10 533 2365 _ _ (1553707 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell5601536 :
    ThetaLowerSegment 5601536 5609728 (22392997931 / 4000) (560631398501 / 100000) := by
  exact
    packedTile4096 5601536 5609728 10 519 2366 _ _ (776927 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell5609728 :
    ThetaLowerSegment 5609728 5617920 (560631398501 / 100000) (561448802501 / 100000) := by
  exact
    packedTile4096 5609728 5617920 10 526 2368 _ _ (777 / 50) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cell5617920 :
    ThetaLowerSegment 5617920 5626112 (561448802501 / 100000) (562238308669 / 100000) := by
  exact
    packedTile4096 5617920 5626112 10 508 2370 _ _ (777073 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell5626112 :
    ThetaLowerSegment 5626112 5630208 (562238308669 / 100000) (562661075821 / 100000) := by
  exact
    packedTile4096 5626112 5630208 9 272 2371 _ _ (1554291 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell5630208 :
    ThetaLowerSegment 5630208 5638400 (562661075821 / 100000) (112700397349 / 20000) := by
  exact
    packedTile4096 5630208 5638400 10 541 2372 _ _ (388591 / 25000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell5638400 :
    ThetaLowerSegment 5638400 5646592 (112700397349 / 20000) (112853982937 / 20000) := by
  exact
    packedTile4096 5638400 5646592 10 494 2374 _ _ (155451 / 10000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell5646592 :
    ThetaLowerSegment 5646592 5650688 (112853982937 / 20000) (22587462489 / 4000) := by
  exact
    packedTile4096 5646592 5650688 9 268 2376 _ _ (310931 / 20000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell5650688 :
    ThetaLowerSegment 5650688 5654784 (22587462489 / 4000) (282547727713 / 50000) := by
  exact
    packedTile4096 5650688 5654784 9 263 2377 _ _ (1554727 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell5654784 :
    ThetaLowerSegment 5654784 5658880 (282547727713 / 50000) (282745964713 / 50000) := by
  exact
    packedTile4096 5654784 5658880 9 255 2377 _ _ (3887 / 250) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cell5658880 :
    ThetaLowerSegment 5658880 5662976 (282745964713 / 50000) (56591485461 / 10000) := by
  exact
    packedTile4096 5658880 5662976 9 272 2378 _ _ (194359 / 12500) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell5662976 :
    ThetaLowerSegment 5662976 5667072 (56591485461 / 10000) (113262273117 / 20000) := by
  exact
    packedTile4096 5662976 5667072 9 255 2379 _ _ (310989 / 20000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell5667072 :
    ThetaLowerSegment 5667072 5671168 (113262273117 / 20000) (283355502477 / 50000) := by
  exact
    packedTile4096 5667072 5671168 9 257 2380 _ _ (1555017 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell5671168 :
    ThetaLowerSegment 5671168 5675264 (283355502477 / 50000) (17722451196 / 3125) := by
  exact
    packedTile4096 5671168 5675264 9 262 2381 _ _ (1555089 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell5675264 :
    ThetaLowerSegment 5675264 5679360 (17722451196 / 3125) (113505489123 / 20000) := by
  exact
    packedTile4096 5675264 5679360 9 263 2382 _ _ (1555161 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell5679360 :
    ThetaLowerSegment 5679360 5683456 (113505489123 / 20000) (567922474797 / 100000) := by
  exact
    packedTile4096 5679360 5683456 9 254 2383 _ _ (1555233 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell5683456 :
    ThetaLowerSegment 5683456 5687552 (567922474797 / 100000) (568345518029 / 100000) := by
  exact
    packedTile4096 5683456 5687552 9 272 2384 _ _ (777653 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell5687552 :
    ThetaLowerSegment 5687552 5691648 (568345518029 / 100000) (113755271547 / 20000) := by
  exact
    packedTile4096 5687552 5691648 9 277 2384 _ _ (777689 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell5691648 :
    ThetaLowerSegment 5691648 5695744 (113755271547 / 20000) (113834288407 / 20000) := by
  exact
    packedTile4096 5691648 5695744 9 254 2385 _ _ (31109 / 2000) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cell5695744 :
    ThetaLowerSegment 5695744 5699840 (113834288407 / 20000) (569613209999 / 100000) := by
  exact
    packedTile4096 5695744 5699840 9 284 2386 _ _ (1555521 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell5699840 :
    ThetaLowerSegment 5699840 5708032 (569613209999 / 100000) (570431451917 / 100000) := by
  exact
    packedTile4096 5699840 5708032 10 526 2387 _ _ (1555593 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell5708032 :
    ThetaLowerSegment 5708032 5716224 (570431451917 / 100000) (22850488619 / 4000) := by
  exact
    packedTile4096 5708032 5716224 10 534 2389 _ _ (1555737 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell5716224 :
    ThetaLowerSegment 5716224 5724416 (22850488619 / 4000) (22883784451 / 4000) := by
  exact
    packedTile4096 5716224 5724416 10 535 2390 _ _ (38897 / 2500) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell5724416 :
    ThetaLowerSegment 5724416 5732608 (22883784451 / 4000) (572925528091 / 100000) := by
  exact
    packedTile4096 5724416 5732608 10 534 2392 _ _ (194503 / 12500) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell5732608 :
    ThetaLowerSegment 5732608 5740800 (572925528091 / 100000) (14342862619 / 2500) := by
  exact
    packedTile4096 5732608 5740800 10 507 2394 _ _ (1556167 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell5740800 :
    ThetaLowerSegment 5740800 5748992 (14342862619 / 2500) (71817029489 / 12500) := by
  exact
    packedTile4096 5740800 5748992 10 528 2395 _ _ (1556309 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell5748992 :
    ThetaLowerSegment 5748992 5757184 (71817029489 / 12500) (71919755321 / 12500) := by
  exact
    packedTile4096 5748992 5757184 10 528 2397 _ _ (389113 / 25000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell5757184 :
    ThetaLowerSegment 5757184 5765376 (71919755321 / 12500) (144039532971 / 25000) := by
  exact
    packedTile4096 5757184 5765376 10 514 2399 _ _ (778297 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell5765376 :
    ThetaLowerSegment 5765376 5773568 (144039532971 / 25000) (72121732759 / 12500) := by
  exact
    packedTile4096 5765376 5773568 10 524 2401 _ _ (1556737 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell5773568 :
    ThetaLowerSegment 5773568 5777664 (72121732759 / 12500) (18042499002 / 3125) := by
  exact
    packedTile4096 5773568 5777664 9 248 2402 _ _ (1556879 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell5777664 :
    ThetaLowerSegment 5777664 5781760 (18042499002 / 3125) (144440415291 / 25000) := by
  exact
    packedTile4096 5777664 5781760 9 258 2403 _ _ (31139 / 2000) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cell5781760 :
    ThetaLowerSegment 5781760 5785856 (144440415291 / 25000) (144541621591 / 25000) := by
  exact
    packedTile4096 5781760 5785856 9 260 2404 _ _ (77851 / 5000) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cell5785856 :
    ThetaLowerSegment 5785856 5789952 (144541621591 / 25000) (72321416253 / 12500) := by
  exact
    packedTile4096 5785856 5789952 9 260 2405 _ _ (1557091 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell5789952 :
    ThetaLowerSegment 5789952 5794048 (72321416253 / 12500) (144746383779 / 25000) := by
  exact
    packedTile4096 5789952 5794048 9 266 2406 _ _ (778581 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell5794048 :
    ThetaLowerSegment 5794048 5798144 (144746383779 / 25000) (579385743997 / 100000) := by
  exact
    packedTile4096 5794048 5798144 9 257 2407 _ _ (1557233 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell5798144 :
    ThetaLowerSegment 5798144 5802240 (579385743997 / 100000) (144949607323 / 25000) := by
  exact
    packedTile4096 5798144 5802240 9 265 2407 _ _ (1557303 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell5802240 :
    ThetaLowerSegment 5802240 5806336 (144949607323 / 25000) (36263682517 / 6250) := by
  exact
    packedTile4096 5802240 5806336 9 270 2408 _ _ (778687 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell5806336 :
    ThetaLowerSegment 5806336 5810432 (36263682517 / 6250) (580644102757 / 100000) := by
  exact
    packedTile4096 5806336 5810432 9 273 2409 _ _ (311489 / 20000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell5810432 :
    ThetaLowerSegment 5810432 5814528 (580644102757 / 100000) (290517519511 / 50000) := by
  exact
    packedTile4096 5810432 5814528 9 251 2410 _ _ (311503 / 20000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell5814528 :
    ThetaLowerSegment 5814528 5818624 (290517519511 / 50000) (290720005691 / 50000) := by
  exact
    packedTile4096 5814528 5818624 9 260 2411 _ _ (778793 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell5818624 :
    ThetaLowerSegment 5818624 5822720 (290720005691 / 50000) (290926395111 / 50000) := by
  exact
    packedTile4096 5818624 5822720 9 265 2412 _ _ (194707 / 12500) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell5822720 :
    ThetaLowerSegment 5822720 5826816 (290926395111 / 50000) (291117995409 / 50000) := by
  exact
    packedTile4096 5822720 5826816 9 246 2413 _ _ (778863 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell5826816 :
    ThetaLowerSegment 5826816 5830912 (291117995409 / 50000) (72832074501 / 12500) := by
  exact
    packedTile4096 5826816 5830912 9 270 2413 _ _ (1557797 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell5830912 :
    ThetaLowerSegment 5830912 5835008 (72832074501 / 12500) (291532378581 / 50000) := by
  exact
    packedTile4096 5830912 5835008 9 262 2414 _ _ (1557867 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell5835008 :
    ThetaLowerSegment 5835008 5839104 (291532378581 / 50000) (583458915223 / 100000) := by
  exact
    packedTile4096 5835008 5839104 9 253 2415 _ _ (1557937 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell5839104 :
    ThetaLowerSegment 5839104 5843200 (583458915223 / 100000) (291939009553 / 50000) := by
  exact
    packedTile4096 5839104 5843200 9 269 2416 _ _ (1558007 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell5843200 :
    ThetaLowerSegment 5843200 5847296 (291939009553 / 50000) (73037337487 / 12500) := by
  exact
    packedTile4096 5843200 5847296 9 270 2417 _ _ (1558077 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell5847296 :
    ThetaLowerSegment 5847296 5851392 (73037337487 / 12500) (584705376263 / 100000) := by
  exact
    packedTile4096 5847296 5851392 9 261 2418 _ _ (1558147 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell5851392 :
    ThetaLowerSegment 5851392 5855488 (584705376263 / 100000) (117024907381 / 20000) := by
  exact
    packedTile4096 5851392 5855488 9 269 2418 _ _ (779109 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell5855488 :
    ThetaLowerSegment 5855488 5859584 (117024907381 / 20000) (117102821731 / 20000) := by
  exact
    packedTile4096 5855488 5859584 9 250 2419 _ _ (1558287 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell5859584 :
    ThetaLowerSegment 5859584 5863680 (117102821731 / 20000) (585909931333 / 100000) := by
  exact
    packedTile4096 5859584 5863680 9 254 2420 _ _ (1558357 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell5863680 :
    ThetaLowerSegment 5863680 5867776 (585909931333 / 100000) (586330706623 / 100000) := by
  exact
    packedTile4096 5863680 5867776 9 270 2421 _ _ (1558427 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell5867776 :
    ThetaLowerSegment 5867776 5871872 (586330706623 / 100000) (29336873717 / 5000) := by
  exact
    packedTile4096 5867776 5871872 9 261 2422 _ _ (1558497 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell5871872 :
    ThetaLowerSegment 5871872 5875968 (29336873717 / 5000) (587144260327 / 100000) := by
  exact
    packedTile4096 5871872 5875968 9 261 2423 _ _ (1558567 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell5875968 :
    ThetaLowerSegment 5875968 5880064 (587144260327 / 100000) (587552623221 / 100000) := by
  exact
    packedTile4096 5875968 5880064 9 262 2424 _ _ (1558637 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell5880064 :
    ThetaLowerSegment 5880064 5884160 (587552623221 / 100000) (587999971843 / 100000) := by
  exact
    packedTile4096 5880064 5884160 9 287 2424 _ _ (779353 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell5884160 :
    ThetaLowerSegment 5884160 5888256 (587999971843 / 100000) (588430194019 / 100000) := by
  exact
    packedTile4096 5884160 5888256 9 276 2425 _ _ (194847 / 12500) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell5888256 :
    ThetaLowerSegment 5888256 5892352 (588430194019 / 100000) (117764292873 / 20000) := by
  exact
    packedTile4096 5888256 5892352 9 251 2426 _ _ (779423 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell5892352 :
    ThetaLowerSegment 5892352 5896448 (117764292873 / 20000) (11785128033 / 2000) := by
  exact
    packedTile4096 5892352 5896448 9 279 2427 _ _ (311783 / 20000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell5896448 :
    ThetaLowerSegment 5896448 5904640 (11785128033 / 2000) (118014350161 / 20000) := by
  exact
    packedTile4096 5896448 5904640 10 523 2428 _ _ (311797 / 20000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell5904640 :
    ThetaLowerSegment 5904640 5912832 (118014350161 / 20000) (590907440733 / 100000) := by
  exact
    packedTile4096 5904640 5912832 10 536 2429 _ _ (1559123 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell5912832 :
    ThetaLowerSegment 5912832 5921024 (590907440733 / 100000) (591763475571 / 100000) := by
  exact
    packedTile4096 5912832 5921024 10 549 2431 _ _ (779631 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell5921024 :
    ThetaLowerSegment 5921024 5929216 (591763475571 / 100000) (592583719971 / 100000) := by
  exact
    packedTile4096 5921024 5929216 10 526 2433 _ _ (7797 / 500) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cell5929216 :
    ThetaLowerSegment 5929216 5937408 (592583719971 / 100000) (18543924907 / 3125) := by
  exact
    packedTile4096 5929216 5937408 10 527 2434 _ _ (1559539 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell5937408 :
    ThetaLowerSegment 5937408 5945600 (18543924907 / 3125) (297116112917 / 50000) := by
  exact
    packedTile4096 5937408 5945600 10 530 2436 _ _ (1559677 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell5945600 :
    ThetaLowerSegment 5945600 5953792 (297116112917 / 50000) (297518545187 / 50000) := by
  exact
    packedTile4096 5945600 5953792 10 516 2438 _ _ (311963 / 20000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell5953792 :
    ThetaLowerSegment 5953792 5961984 (297518545187 / 50000) (297931152491 / 50000) := by
  exact
    packedTile4096 5953792 5961984 10 529 2440 _ _ (97497 / 6250) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell5961984 :
    ThetaLowerSegment 5961984 5970176 (297931152491 / 50000) (149166437833 / 25000) := by
  exact
    packedTile4096 5961984 5970176 10 515 2441 _ _ (156009 / 10000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell5970176 :
    ThetaLowerSegment 5970176 5978368 (149166437833 / 25000) (37341926779 / 6250) := by
  exact
    packedTile4096 5970176 5978368 10 516 2443 _ _ (1560227 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell5978368 :
    ThetaLowerSegment 5978368 5986560 (37341926779 / 6250) (37392638609 / 6250) := by
  exact
    packedTile4096 5978368 5986560 10 520 2445 _ _ (390091 / 25000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell5986560 :
    ThetaLowerSegment 5986560 5994752 (37392638609 / 6250) (599104601771 / 100000) := by
  exact
    packedTile4096 5986560 5994752 10 527 2446 _ _ (1560501 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell5994752 :
    ThetaLowerSegment 5994752 6002944 (599104601771 / 100000) (599906769703 / 100000) := by
  exact
    packedTile4096 5994752 6002944 10 514 2448 _ _ (780319 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell6002944 :
    ThetaLowerSegment 6002944 6011136 (599906769703 / 100000) (300381817589 / 50000) := by
  exact
    packedTile4096 6002944 6011136 10 549 2450 _ _ (62431 / 4000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell6011136 :
    ThetaLowerSegment 6011136 6019328 (300381817589 / 50000) (150393046769 / 25000) := by
  exact
    packedTile4096 6011136 6019328 10 518 2451 _ _ (1560911 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell6019328 :
    ThetaLowerSegment 6019328 6027520 (150393046769 / 25000) (602422957691 / 100000) := by
  exact
    packedTile4096 6019328 6027520 10 545 2453 _ _ (1561047 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell6027520 :
    ThetaLowerSegment 6027520 6035712 (602422957691 / 100000) (150798935819 / 25000) := by
  exact
    packedTile4096 6027520 6035712 10 495 2455 _ _ (1561183 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell6035712 :
    ThetaLowerSegment 6035712 6043904 (150798935819 / 25000) (151005029927 / 25000) := by
  exact
    packedTile4096 6035712 6043904 10 528 2456 _ _ (1561319 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell6043904 :
    ThetaLowerSegment 6043904 6052096 (151005029927 / 25000) (302414476699 / 50000) := by
  exact
    packedTile4096 6043904 6052096 10 518 2458 _ _ (312291 / 20000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell6052096 :
    ThetaLowerSegment 6052096 6060288 (302414476699 / 50000) (151415320217 / 25000) := by
  exact
    packedTile4096 6052096 6060288 10 533 2460 _ _ (156159 / 10000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell6060288 :
    ThetaLowerSegment 6060288 6068480 (151415320217 / 25000) (75805267921 / 12500) := by
  exact
    packedTile4096 6060288 6068480 10 500 2461 _ _ (62469 / 4000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell6068480 :
    ThetaLowerSegment 6068480 6076672 (75805267921 / 12500) (75911474401 / 12500) := by
  exact
    packedTile4096 6068480 6076672 10 544 2463 _ _ (78093 / 5000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell6076672 :
    ThetaLowerSegment 6076672 6084864 (75911474401 / 12500) (38004940043 / 6250) := by
  exact
    packedTile4096 6076672 6084864 10 504 2465 _ _ (312399 / 20000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell6084864 :
    ThetaLowerSegment 6084864 6093056 (38004940043 / 6250) (76113761731 / 12500) := by
  exact
    packedTile4096 6084864 6093056 10 532 2466 _ _ (156213 / 10000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell6093056 :
    ThetaLowerSegment 6093056 6101248 (76113761731 / 12500) (152435304707 / 25000) := by
  exact
    packedTile4096 6093056 6101248 10 532 2468 _ _ (312453 / 20000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell6101248 :
    ThetaLowerSegment 6101248 6109440 (152435304707 / 25000) (1221132331 / 200) := by
  exact
    packedTile4096 6101248 6109440 10 528 2470 _ _ (1562399 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell6109440 :
    ThetaLowerSegment 6109440 6117632 (1221132331 / 200) (24455459813 / 4000) := by
  exact
    packedTile4096 6109440 6117632 10 525 2471 _ _ (1562533 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell6117632 :
    ThetaLowerSegment 6117632 6125824 (24455459813 / 4000) (612192831497 / 100000) := by
  exact
    packedTile4096 6117632 6125824 10 516 2473 _ _ (1562667 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell6125824 :
    ThetaLowerSegment 6125824 6134016 (612192831497 / 100000) (306503525409 / 50000) := by
  exact
    packedTile4096 6125824 6134016 10 521 2475 _ _ (1562801 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell6134016 :
    ThetaLowerSegment 6134016 6142208 (306503525409 / 50000) (153457288657 / 25000) := by
  exact
    packedTile4096 6134016 6142208 10 526 2476 _ _ (312587 / 20000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell6142208 :
    ThetaLowerSegment 6142208 6150400 (153457288657 / 25000) (76832392967 / 12500) := by
  exact
    packedTile4096 6142208 6150400 10 531 2478 _ _ (390767 / 25000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell6150400 :
    ThetaLowerSegment 6150400 6158592 (76832392967 / 12500) (307740693731 / 50000) := by
  exact
    packedTile4096 6150400 6158592 10 526 2480 _ _ (1563201 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell6158592 :
    ThetaLowerSegment 6158592 6166784 (307740693731 / 50000) (154073971119 / 25000) := by
  exact
    packedTile4096 6158592 6166784 10 521 2481 _ _ (781667 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell6166784 :
    ThetaLowerSegment 6166784 6174976 (154073971119 / 25000) (617122958519 / 100000) := by
  exact
    packedTile4096 6166784 6174976 10 529 2483 _ _ (1563467 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell6174976 :
    ThetaLowerSegment 6174976 6183168 (617122958519 / 100000) (617929776119 / 100000) := by
  exact
    packedTile4096 6174976 6183168 10 516 2484 _ _ (3909 / 250) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cell6183168 :
    ThetaLowerSegment 6183168 6191360 (617929776119 / 100000) (154679865321 / 25000) := by
  exact
    packedTile4096 6183168 6191360 10 505 2486 _ _ (1563733 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell6191360 :
    ThetaLowerSegment 6191360 6199552 (154679865321 / 25000) (19361373387 / 3125) := by
  exact
    packedTile4096 6191360 6199552 10 540 2488 _ _ (312773 / 20000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell6199552 :
    ThetaLowerSegment 6199552 6207744 (19361373387 / 3125) (620385046809 / 100000) := by
  exact
    packedTile4096 6199552 6207744 10 525 2489 _ _ (1563997 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell6207744 :
    ThetaLowerSegment 6207744 6215936 (620385046809 / 100000) (124237801823 / 20000) := by
  exact
    packedTile4096 6207744 6215936 10 514 2491 _ _ (1564129 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell6215936 :
    ThetaLowerSegment 6215936 6224128 (124237801823 / 20000) (310994173243 / 50000) := by
  exact
    packedTile4096 6215936 6224128 10 511 2493 _ _ (1564261 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell6224128 :
    ThetaLowerSegment 6224128 6232320 (310994173243 / 50000) (124558176019 / 20000) := by
  exact
    packedTile4096 6224128 6232320 10 513 2494 _ _ (1564393 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell6232320 :
    ThetaLowerSegment 6232320 6236416 (124558176019 / 20000) (124645789363 / 20000) := by
  exact
    packedTile4096 6232320 6236416 9 280 2496 _ _ (391131 / 25000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell6236416 :
    ThetaLowerSegment 6236416 6244608 (124645789363 / 20000) (124806942133 / 20000) := by
  exact
    packedTile4096 6236416 6244608 10 515 2497 _ _ (156459 / 10000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell6244608 :
    ThetaLowerSegment 6244608 6252800 (124806942133 / 20000) (19526462527 / 3125) := by
  exact
    packedTile4096 6244608 6252800 10 519 2498 _ _ (1564721 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell6252800 :
    ThetaLowerSegment 6252800 6256896 (19526462527 / 3125) (1563165453 / 250) := by
  exact
    packedTile4096 6252800 6256896 9 268 2500 _ _ (391213 / 25000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell6256896 :
    ThetaLowerSegment 6256896 6265088 (1563165453 / 250) (313054836001 / 50000) := by
  exact
    packedTile4096 6256896 6265088 10 539 2501 _ _ (782459 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell6265088 :
    ThetaLowerSegment 6265088 6273280 (313054836001 / 50000) (626946973217 / 100000) := by
  exact
    packedTile4096 6265088 6273280 10 535 2503 _ _ (1565049 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell6273280 :
    ThetaLowerSegment 6273280 6281472 (626946973217 / 100000) (313879650559 / 50000) := by
  exact
    packedTile4096 6273280 6281472 10 519 2504 _ _ (1565179 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell6281472 :
    ThetaLowerSegment 6281472 6289664 (313879650559 / 50000) (314297588329 / 50000) := by
  exact
    packedTile4096 6281472 6289664 10 534 2506 _ _ (156531 / 10000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell6289664 :
    ThetaLowerSegment 6289664 6297856 (314297588329 / 50000) (314719474409 / 50000) := by
  exact
    packedTile4096 6289664 6297856 10 539 2507 _ _ (9784 / 625) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cell6297856 :
    ThetaLowerSegment 6297856 6306048 (314719474409 / 50000) (78786914451 / 12500) := by
  exact
    packedTile4096 6297856 6306048 10 547 2509 _ _ (156557 / 10000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell6306048 :
    ThetaLowerSegment 6306048 6314240 (78786914451 / 12500) (157770715677 / 25000) := by
  exact
    packedTile4096 6306048 6314240 10 503 2511 _ _ (15657 / 1000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell6314240 :
    ThetaLowerSegment 6314240 6322432 (157770715677 / 25000) (315955593389 / 50000) := by
  exact
    packedTile4096 6314240 6322432 10 529 2512 _ _ (156583 / 10000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell6322432 :
    ThetaLowerSegment 6322432 6330624 (315955593389 / 50000) (316382317489 / 50000) := by
  exact
    packedTile4096 6322432 6330624 10 545 2514 _ _ (39149 / 2500) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell6330624 :
    ThetaLowerSegment 6330624 6338816 (316382317489 / 50000) (316786368451 / 50000) := by
  exact
    packedTile4096 6330624 6338816 10 516 2516 _ _ (1566089 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell6338816 :
    ThetaLowerSegment 6338816 6347008 (316786368451 / 50000) (39648219287 / 6250) := by
  exact
    packedTile4096 6338816 6347008 10 510 2517 _ _ (1566219 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell6347008 :
    ThetaLowerSegment 6347008 6355200 (39648219287 / 6250) (39699125597 / 6250) := by
  exact
    packedTile4096 6347008 6355200 10 520 2519 _ _ (391587 / 25000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell6355200 :
    ThetaLowerSegment 6355200 6363392 (39699125597 / 6250) (127196669269 / 20000) := by
  exact
    packedTile4096 6355200 6363392 10 509 2520 _ _ (1566477 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell6363392 :
    ThetaLowerSegment 6363392 6371584 (127196669269 / 20000) (127356463081 / 20000) := by
  exact
    packedTile4096 6363392 6371584 10 510 2522 _ _ (783303 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell6371584 :
    ThetaLowerSegment 6371584 6379776 (127356463081 / 20000) (637568815873 / 100000) := by
  exact
    packedTile4096 6371584 6379776 10 502 2524 _ _ (783367 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell6379776 :
    ThetaLowerSegment 6379776 6387968 (637568815873 / 100000) (319187875159 / 50000) := by
  exact
    packedTile4096 6379776 6387968 10 515 2525 _ _ (1566863 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell6387968 :
    ThetaLowerSegment 6387968 6396160 (319187875159 / 50000) (319595292819 / 50000) := by
  exact
    packedTile4096 6387968 6396160 10 520 2527 _ _ (1566991 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell6396160 :
    ThetaLowerSegment 6396160 6404352 (319595292819 / 50000) (640016457351 / 100000) := by
  exact
    packedTile4096 6396160 6404352 10 527 2529 _ _ (1567119 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell6404352 :
    ThetaLowerSegment 6404352 6412544 (640016457351 / 100000) (640837694779 / 100000) := by
  exact
    packedTile4096 6404352 6412544 10 524 2530 _ _ (1567247 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell6412544 :
    ThetaLowerSegment 6412544 6420736 (640837694779 / 100000) (641643325529 / 100000) := by
  exact
    packedTile4096 6412544 6420736 10 514 2532 _ _ (12539 / 800) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cell6420736 :
    ThetaLowerSegment 6420736 6428928 (641643325529 / 100000) (80309066827 / 12500) := by
  exact
    packedTile4096 6420736 6428928 10 529 2533 _ _ (1567503 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell6428928 :
    ThetaLowerSegment 6428928 6437120 (80309066827 / 12500) (321630526253 / 50000) := by
  exact
    packedTile4096 6428928 6437120 10 503 2535 _ _ (156763 / 10000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell6437120 :
    ThetaLowerSegment 6437120 6441216 (321630526253 / 50000) (160916775457 / 25000) := by
  exact
    packedTile4096 6437120 6441216 9 259 2537 _ _ (783879 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell6441216 :
    ThetaLowerSegment 6441216 6445312 (160916775457 / 25000) (161020251643 / 25000) := by
  exact
    packedTile4096 6441216 6445312 9 264 2537 _ _ (1567821 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell6445312 :
    ThetaLowerSegment 6445312 6449408 (161020251643 / 25000) (644477681477 / 100000) := by
  exact
    packedTile4096 6445312 6449408 9 253 2538 _ _ (313577 / 20000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell6449408 :
    ThetaLowerSegment 6449408 6453504 (644477681477 / 100000) (644915138969 / 100000) := by
  exact
    packedTile4096 6449408 6453504 9 279 2539 _ _ (391987 / 25000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell6453504 :
    ThetaLowerSegment 6453504 6461696 (644915138969 / 100000) (129147041849 / 20000) := by
  exact
    packedTile4096 6453504 6461696 10 523 2540 _ _ (392003 / 25000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell6461696 :
    ThetaLowerSegment 6461696 6469888 (129147041849 / 20000) (64654280083 / 10000) := by
  exact
    packedTile4096 6461696 6469888 10 515 2541 _ _ (1568139 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell6469888 :
    ThetaLowerSegment 6469888 6478080 (64654280083 / 10000) (25894520137 / 4000) := by
  exact
    packedTile4096 6469888 6478080 10 523 2543 _ _ (313653 / 20000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell6478080 :
    ThetaLowerSegment 6478080 6486272 (25894520137 / 4000) (648175430481 / 100000) := by
  exact
    packedTile4096 6478080 6486272 10 518 2545 _ _ (196049 / 12500) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell6486272 :
    ThetaLowerSegment 6486272 6494464 (648175430481 / 100000) (648981648733 / 100000) := by
  exact
    packedTile4096 6486272 6494464 10 514 2546 _ _ (784259 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell6494464 :
    ThetaLowerSegment 6494464 6498560 (648981648733 / 100000) (324698669829 / 50000) := by
  exact
    packedTile4096 6494464 6498560 9 265 2548 _ _ (313729 / 20000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell6498560 :
    ThetaLowerSegment 6498560 6502656 (324698669829 / 50000) (324916720241 / 50000) := by
  exact
    packedTile4096 6498560 6502656 9 278 2549 _ _ (392177 / 25000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell6502656 :
    ThetaLowerSegment 6502656 6510848 (324916720241 / 50000) (325321463159 / 50000) := by
  exact
    packedTile4096 6502656 6510848 10 516 2550 _ _ (1568771 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell6510848 :
    ThetaLowerSegment 6510848 6519040 (325321463159 / 50000) (651466597243 / 100000) := by
  exact
    packedTile4096 6510848 6519040 10 525 2551 _ _ (1568897 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell6519040 :
    ThetaLowerSegment 6519040 6527232 (651466597243 / 100000) (130455242519 / 20000) := by
  exact
    packedTile4096 6519040 6527232 10 516 2553 _ _ (784511 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell6527232 :
    ThetaLowerSegment 6527232 6535424 (130455242519 / 20000) (653087462111 / 100000) := by
  exact
    packedTile4096 6527232 6535424 10 517 2554 _ _ (392287 / 25000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell6535424 :
    ThetaLowerSegment 6535424 6543616 (653087462111 / 100000) (653925453893 / 100000) := by
  exact
    packedTile4096 6535424 6543616 10 534 2556 _ _ (1569273 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell6543616 :
    ThetaLowerSegment 6543616 6551808 (653925453893 / 100000) (327360569593 / 50000) := by
  exact
    packedTile4096 6543616 6551808 10 507 2558 _ _ (1569399 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell6551808 :
    ThetaLowerSegment 6551808 6560000 (327360569593 / 50000) (327782771549 / 50000) := by
  exact
    packedTile4096 6551808 6560000 10 538 2559 _ _ (392381 / 25000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell6560000 :
    ThetaLowerSegment 6560000 6568192 (327782771549 / 50000) (328190880289 / 50000) := by
  exact
    packedTile4096 6560000 6568192 10 520 2561 _ _ (1569649 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell6568192 :
    ThetaLowerSegment 6568192 6576384 (328190880289 / 50000) (131442434099 / 20000) := by
  exact
    packedTile4096 6568192 6576384 10 529 2562 _ _ (1569773 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell6576384 :
    ThetaLowerSegment 6576384 6584576 (131442434099 / 20000) (658058345517 / 100000) := by
  exact
    packedTile4096 6576384 6584576 10 539 2564 _ _ (784949 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell6584576 :
    ThetaLowerSegment 6584576 6592768 (658058345517 / 100000) (658865337339 / 100000) := by
  exact
    packedTile4096 6584576 6592768 10 514 2566 _ _ (1570023 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell6592768 :
    ThetaLowerSegment 6592768 6600960 (658865337339 / 100000) (329841691963 / 50000) := by
  exact
    packedTile4096 6592768 6600960 10 521 2567 _ _ (1570147 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell6600960 :
    ThetaLowerSegment 6600960 6609152 (329841691963 / 50000) (165128906889 / 25000) := by
  exact
    packedTile4096 6600960 6609152 10 530 2569 _ _ (1570271 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell6609152 :
    ThetaLowerSegment 6609152 6617344 (165128906889 / 25000) (330680250033 / 50000) := by
  exact
    packedTile4096 6609152 6617344 10 538 2570 _ _ (314079 / 20000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell6617344 :
    ThetaLowerSegment 6617344 6625536 (330680250033 / 50000) (165540366189 / 25000) := by
  exact
    packedTile4096 6617344 6625536 10 510 2572 _ _ (1570519 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell6625536 :
    ThetaLowerSegment 6625536 6633728 (165540366189 / 25000) (20717872392 / 3125) := by
  exact
    packedTile4096 6625536 6633728 10 516 2574 _ _ (1570643 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell6633728 :
    ThetaLowerSegment 6633728 6641920 (20717872392 / 3125) (165947964099 / 25000) := by
  exact
    packedTile4096 6633728 6641920 10 522 2575 _ _ (785383 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell6641920 :
    ThetaLowerSegment 6641920 6650112 (165947964099 / 25000) (83074126287 / 12500) := by
  exact
    packedTile4096 6641920 6650112 10 510 2577 _ _ (157089 / 10000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell6650112 :
    ThetaLowerSegment 6650112 6658304 (83074126287 / 12500) (665395797939 / 100000) := by
  exact
    packedTile4096 6650112 6658304 10 511 2578 _ _ (1571013 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell6658304 :
    ThetaLowerSegment 6658304 6666496 (665395797939 / 100000) (666204932979 / 100000) := by
  exact
    packedTile4096 6658304 6666496 10 515 2580 _ _ (49098 / 3125) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell6666496 :
    ThetaLowerSegment 6666496 6674688 (666204932979 / 100000) (667034557731 / 100000) := by
  exact
    packedTile4096 6666496 6674688 10 528 2581 _ _ (1571259 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell6674688 :
    ThetaLowerSegment 6674688 6682880 (667034557731 / 100000) (667834391169 / 100000) := by
  exact
    packedTile4096 6674688 6682880 10 509 2583 _ _ (785691 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell6682880 :
    ThetaLowerSegment 6682880 6691072 (667834391169 / 100000) (668635858209 / 100000) := by
  exact
    packedTile4096 6682880 6691072 10 510 2585 _ _ (98219 / 6250) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell6691072 :
    ThetaLowerSegment 6691072 6699264 (668635858209 / 100000) (669471963773 / 100000) := by
  exact
    packedTile4096 6691072 6699264 10 532 2586 _ _ (1571627 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell6699264 :
    ThetaLowerSegment 6699264 6707456 (669471963773 / 100000) (670308134241 / 100000) := by
  exact
    packedTile4096 6699264 6707456 10 532 2588 _ _ (1571749 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell6707456 :
    ThetaLowerSegment 6707456 6715648 (670308134241 / 100000) (671150657633 / 100000) := by
  exact
    packedTile4096 6707456 6715648 10 536 2589 _ _ (49121 / 3125) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell6715648 :
    ThetaLowerSegment 6715648 6723840 (671150657633 / 100000) (671982242459 / 100000) := by
  exact
    packedTile4096 6715648 6723840 10 529 2591 _ _ (785997 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell6723840 :
    ThetaLowerSegment 6723840 6732032 (671982242459 / 100000) (168197970421 / 25000) := by
  exact
    packedTile4096 6723840 6732032 10 515 2593 _ _ (314423 / 20000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell6732032 :
    ThetaLowerSegment 6732032 6740224 (168197970421 / 25000) (673611017161 / 100000) := by
  exact
    packedTile4096 6732032 6740224 10 521 2594 _ _ (1572237 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell6740224 :
    ThetaLowerSegment 6740224 6748416 (673611017161 / 100000) (674444367431 / 100000) := by
  exact
    packedTile4096 6740224 6748416 10 530 2596 _ _ (1572359 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell6748416 :
    ThetaLowerSegment 6748416 6756608 (674444367431 / 100000) (675274636871 / 100000) := by
  exact
    packedTile4096 6748416 6756608 10 528 2597 _ _ (9828 / 625) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cell6756608 :
    ThetaLowerSegment 6756608 6764800 (675274636871 / 100000) (676100252921 / 100000) := by
  exact
    packedTile4096 6756608 6764800 10 525 2599 _ _ (786301 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell6764800 :
    ThetaLowerSegment 6764800 6772992 (676100252921 / 100000) (21153149029 / 3125) := by
  exact
    packedTile4096 6764800 6772992 10 509 2600 _ _ (1572723 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell6772992 :
    ThetaLowerSegment 6772992 6781184 (21153149029 / 3125) (169432414429 / 25000) := by
  exact
    packedTile4096 6772992 6781184 10 527 2602 _ _ (393211 / 25000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell6781184 :
    ThetaLowerSegment 6781184 6789376 (169432414429 / 25000) (678527150971 / 100000) := by
  exact
    packedTile4096 6781184 6789376 10 507 2604 _ _ (314593 / 20000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell6789376 :
    ThetaLowerSegment 6789376 6797568 (678527150971 / 100000) (679316839641 / 100000) := by
  exact
    packedTile4096 6789376 6797568 10 502 2605 _ _ (314617 / 20000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell6797568 :
    ThetaLowerSegment 6797568 6805760 (679316839641 / 100000) (680160078057 / 100000) := by
  exact
    packedTile4096 6797568 6805760 10 536 2607 _ _ (786603 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell6805760 :
    ThetaLowerSegment 6805760 6813952 (680160078057 / 100000) (680978207577 / 100000) := by
  exact
    packedTile4096 6805760 6813952 10 520 2608 _ _ (786663 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell6813952 :
    ThetaLowerSegment 6813952 6822144 (680978207577 / 100000) (681824722063 / 100000) := by
  exact
    packedTile4096 6813952 6822144 10 538 2610 _ _ (1573447 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell6822144 :
    ThetaLowerSegment 6822144 6830336 (681824722063 / 100000) (170655630133 / 25000) := by
  exact
    packedTile4096 6822144 6830336 10 507 2611 _ _ (1573567 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell6830336 :
    ThetaLowerSegment 6830336 6838528 (170655630133 / 25000) (683442411459 / 100000) := by
  exact
    packedTile4096 6830336 6838528 10 521 2613 _ _ (1573687 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell6838528 :
    ThetaLowerSegment 6838528 6846720 (683442411459 / 100000) (21383690718 / 3125) := by
  exact
    packedTile4096 6838528 6846720 10 531 2615 _ _ (1573807 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell6846720 :
    ThetaLowerSegment 6846720 6854912 (21383690718 / 3125) (137018364647 / 20000) := by
  exact
    packedTile4096 6846720 6854912 10 517 2616 _ _ (1573927 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell6854912 :
    ThetaLowerSegment 6854912 6863104 (137018364647 / 20000) (137189935661 / 20000) := by
  exact
    packedTile4096 6854912 6863104 10 545 2618 _ _ (787023 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell6863104 :
    ThetaLowerSegment 6863104 6871296 (137189935661 / 20000) (686782412119 / 100000) := by
  exact
    packedTile4096 6863104 6871296 10 529 2619 _ _ (787083 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell6871296 :
    ThetaLowerSegment 6871296 6879488 (686782412119 / 100000) (171900653651 / 25000) := by
  exact
    packedTile4096 6871296 6879488 10 521 2621 _ _ (314857 / 20000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell6879488 :
    ThetaLowerSegment 6879488 6887680 (171900653651 / 25000) (21513411772 / 3125) := by
  exact
    packedTile4096 6879488 6887680 10 525 2622 _ _ (393601 / 25000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell6887680 :
    ThetaLowerSegment 6887680 6895872 (21513411772 / 3125) (689265248417 / 100000) := by
  exact
    packedTile4096 6887680 6895872 10 531 2624 _ _ (1574523 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell6895872 :
    ThetaLowerSegment 6895872 6904064 (689265248417 / 100000) (690047845491 / 100000) := by
  exact
    packedTile4096 6895872 6904064 10 497 2625 _ _ (787321 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell6904064 :
    ThetaLowerSegment 6904064 6912256 (690047845491 / 100000) (690885618343 / 100000) := by
  exact
    packedTile4096 6904064 6912256 10 532 2627 _ _ (1574761 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell6912256 :
    ThetaLowerSegment 6912256 6920448 (690885618343 / 100000) (138343430891 / 20000) := by
  exact
    packedTile4096 6912256 6920448 10 528 2629 _ _ (1574879 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell6920448 :
    ThetaLowerSegment 6920448 6928640 (138343430891 / 20000) (692499928461 / 100000) := by
  exact
    packedTile4096 6920448 6928640 10 497 2630 _ _ (787499 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell6928640 :
    ThetaLowerSegment 6928640 6936832 (692499928461 / 100000) (693345765753 / 100000) := by
  exact
    packedTile4096 6928640 6936832 10 537 2632 _ _ (393779 / 25000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell6936832 :
    ThetaLowerSegment 6936832 6945024 (693345765753 / 100000) (138832347393 / 20000) := by
  exact
    packedTile4096 6936832 6945024 10 518 2633 _ _ (787617 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell6945024 :
    ThetaLowerSegment 6945024 6953216 (138832347393 / 20000) (695032906621 / 100000) := by
  exact
    packedTile4096 6945024 6953216 10 553 2635 _ _ (196919 / 12500) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell6953216 :
    ThetaLowerSegment 6953216 6961408 (695032906621 / 100000) (695828518971 / 100000) := by
  exact
    packedTile4096 6953216 6961408 10 505 2636 _ _ (157547 / 10000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell6961408 :
    ThetaLowerSegment 6961408 6969600 (695828518971 / 100000) (139330510299 / 20000) := by
  exact
    packedTile4096 6961408 6969600 10 523 2638 _ _ (393897 / 25000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell6969600 :
    ThetaLowerSegment 6969600 6977792 (139330510299 / 20000) (34873989831 / 5000) := by
  exact
    packedTile4096 6969600 6977792 10 525 2640 _ _ (315141 / 20000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell6977792 :
    ThetaLowerSegment 6977792 6985984 (34873989831 / 5000) (698272435589 / 100000) := by
  exact
    packedTile4096 6977792 6985984 10 503 2641 _ _ (1575823 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell6985984 :
    ThetaLowerSegment 6985984 6994176 (698272435589 / 100000) (699085620629 / 100000) := by
  exact
    packedTile4096 6985984 6994176 10 516 2643 _ _ (78797 / 5000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell6994176 :
    ThetaLowerSegment 6994176 7002368 (699085620629 / 100000) (699914626611 / 100000) := by
  exact
    packedTile4096 6994176 7002368 10 526 2644 _ _ (1576057 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell7002368 :
    ThetaLowerSegment 7002368 7010560 (699914626611 / 100000) (140147162653 / 20000) := by
  exact
    packedTile4096 7002368 7010560 10 521 2646 _ _ (788087 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell7010560 :
    ThetaLowerSegment 7010560 7018752 (140147162653 / 20000) (701552332003 / 100000) := by
  exact
    packedTile4096 7010560 7018752 10 518 2647 _ _ (1576291 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell7018752 :
    ThetaLowerSegment 7018752 7026944 (701552332003 / 100000) (140475673959 / 20000) := by
  exact
    packedTile4096 7018752 7026944 10 524 2649 _ _ (197051 / 12500) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell7026944 :
    ThetaLowerSegment 7026944 7035136 (140475673959 / 20000) (17580624093 / 2500) := by
  exact
    packedTile4096 7026944 7035136 10 537 2650 _ _ (63061 / 4000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell7035136 :
    ThetaLowerSegment 7035136 7043328 (17580624093 / 2500) (704071619937 / 100000) := by
  exact
    packedTile4096 7035136 7043328 10 537 2652 _ _ (1576641 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell7043328 :
    ThetaLowerSegment 7043328 7051520 (704071619937 / 100000) (704915185467 / 100000) := by
  exact
    packedTile4096 7043328 7051520 10 535 2653 _ _ (788379 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell7051520 :
    ThetaLowerSegment 7051520 7059712 (704915185467 / 100000) (705725698703 / 100000) := by
  exact
    packedTile4096 7051520 7059712 10 514 2655 _ _ (788437 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell7059712 :
    ThetaLowerSegment 7059712 7067904 (705725698703 / 100000) (706495269823 / 100000) := by
  exact
    packedTile4096 7059712 7067904 10 488 2657 _ _ (157699 / 10000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell7067904 :
    ThetaLowerSegment 7067904 7076096 (706495269823 / 100000) (707332713109 / 100000) := by
  exact
    packedTile4096 7067904 7076096 10 531 2658 _ _ (788553 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell7076096 :
    ThetaLowerSegment 7076096 7084288 (707332713109 / 100000) (708148136883 / 100000) := by
  exact
    packedTile4096 7076096 7084288 10 517 2660 _ _ (788611 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell7084288 :
    ThetaLowerSegment 7084288 7092480 (708148136883 / 100000) (708987280167 / 100000) := by
  exact
    packedTile4096 7084288 7092480 10 532 2661 _ _ (1577337 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell7092480 :
    ThetaLowerSegment 7092480 7100672 (708987280167 / 100000) (35490456659 / 5000) := by
  exact
    packedTile4096 7092480 7100672 10 521 2663 _ _ (1577453 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell7100672 :
    ThetaLowerSegment 7100672 7108864 (35490456659 / 5000) (35532656603 / 5000) := by
  exact
    packedTile4096 7100672 7108864 10 535 2664 _ _ (49299 / 3125) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell7108864 :
    ThetaLowerSegment 7108864 7117056 (35532656603 / 5000) (88933993757 / 12500) := by
  exact
    packedTile4096 7108864 7117056 10 519 2666 _ _ (394421 / 25000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell7117056 :
    ThetaLowerSegment 7117056 7125248 (88933993757 / 12500) (178068367987 / 25000) := by
  exact
    packedTile4096 7117056 7125248 10 508 2667 _ _ (1577799 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell7125248 :
    ThetaLowerSegment 7125248 7133440 (178068367987 / 25000) (22282313328 / 3125) := by
  exact
    packedTile4096 7125248 7133440 10 482 2669 _ _ (788957 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell7133440 :
    ThetaLowerSegment 7133440 7141632 (22282313328 / 3125) (356925722759 / 50000) := by
  exact
    packedTile4096 7133440 7141632 10 518 2670 _ _ (1578029 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell7141632 :
    ThetaLowerSegment 7141632 7149824 (356925722759 / 50000) (14293694111 / 2000) := by
  exact
    packedTile4096 7141632 7149824 10 528 2672 _ _ (49317 / 3125) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell7149824 :
    ThetaLowerSegment 7149824 7158016 (14293694111 / 2000) (357751121597 / 50000) := by
  exact
    packedTile4096 7149824 7158016 10 518 2673 _ _ (789129 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell7158016 :
    ThetaLowerSegment 7158016 7166208 (357751121597 / 50000) (179078381729 / 25000) := by
  exact
    packedTile4096 7158016 7166208 10 514 2675 _ _ (1578373 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell7166208 :
    ThetaLowerSegment 7166208 7174400 (179078381729 / 25000) (143429077913 / 20000) := by
  exact
    packedTile4096 7166208 7174400 10 527 2676 _ _ (1578487 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell7174400 :
    ThetaLowerSegment 7174400 7182592 (143429077913 / 20000) (89741638933 / 12500) := by
  exact
    packedTile4096 7174400 7182592 10 499 2678 _ _ (1578601 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell7182592 :
    ThetaLowerSegment 7182592 7190784 (89741638933 / 12500) (179687326909 / 25000) := by
  exact
    packedTile4096 7182592 7190784 10 517 2680 _ _ (394679 / 25000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell7190784 :
    ThetaLowerSegment 7190784 7198976 (179687326909 / 25000) (179890995979 / 25000) := by
  exact
    packedTile4096 7190784 7198976 10 516 2681 _ _ (157883 / 10000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell7198976 :
    ThetaLowerSegment 7198976 7207168 (179890995979 / 25000) (360200411853 / 50000) := by
  exact
    packedTile4096 7198976 7207168 10 530 2683 _ _ (1578943 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell7207168 :
    ThetaLowerSegment 7207168 7215360 (360200411853 / 50000) (721210879947 / 100000) := by
  exact
    packedTile4096 7207168 7215360 10 513 2684 _ _ (1579057 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell7215360 :
    ThetaLowerSegment 7215360 7223552 (721210879947 / 100000) (722032048867 / 100000) := by
  exact
    packedTile4096 7215360 7223552 10 520 2686 _ _ (1579171 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell7223552 :
    ThetaLowerSegment 7223552 7231744 (722032048867 / 100000) (144564969887 / 20000) := by
  exact
    packedTile4096 7223552 7231744 10 502 2687 _ _ (394821 / 25000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell7231744 :
    ThetaLowerSegment 7231744 7239936 (144564969887 / 20000) (723657192181 / 100000) := by
  exact
    packedTile4096 7231744 7239936 10 527 2689 _ _ (789699 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell7239936 :
    ThetaLowerSegment 7239936 7248128 (723657192181 / 100000) (90562383943 / 12500) := by
  exact
    packedTile4096 7239936 7248128 10 533 2690 _ _ (1579511 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell7248128 :
    ThetaLowerSegment 7248128 7256320 (90562383943 / 12500) (90664664597 / 12500) := by
  exact
    packedTile4096 7248128 7256320 10 518 2692 _ _ (197453 / 12500) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell7256320 :
    ThetaLowerSegment 7256320 7264512 (90664664597 / 12500) (45383673751 / 6250) := by
  exact
    packedTile4096 7256320 7264512 10 520 2693 _ _ (1579737 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell7264512 :
    ThetaLowerSegment 7264512 7272704 (45383673751 / 6250) (363482520783 / 50000) := by
  exact
    packedTile4096 7264512 7272704 10 523 2695 _ _ (31597 / 2000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell7272704 :
    ThetaLowerSegment 7272704 7280896 (363482520783 / 50000) (363893310903 / 50000) := by
  exact
    packedTile4096 7272704 7280896 10 520 2696 _ _ (789981 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell7280896 :
    ThetaLowerSegment 7280896 7289088 (363893310903 / 50000) (91077217657 / 12500) := by
  exact
    packedTile4096 7280896 7289088 10 526 2698 _ _ (63203 / 4000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell7289088 :
    ThetaLowerSegment 7289088 7297280 (91077217657 / 12500) (145890099961 / 20000) := by
  exact
    packedTile4096 7289088 7297280 10 527 2699 _ _ (1580187 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell7297280 :
    ThetaLowerSegment 7297280 7305472 (145890099961 / 20000) (146048129961 / 20000) := by
  exact
    packedTile4096 7297280 7305472 10 500 2701 _ _ (15803 / 1000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell7305472 :
    ThetaLowerSegment 7305472 7313664 (146048129961 / 20000) (731035597041 / 100000) := by
  exact
    packedTile4096 7305472 7313664 10 503 2702 _ _ (395103 / 25000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell7313664 :
    ThetaLowerSegment 7313664 7321856 (731035597041 / 100000) (731887499477 / 100000) := by
  exact
    packedTile4096 7313664 7321856 10 539 2704 _ _ (395131 / 25000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell7321856 :
    ThetaLowerSegment 7321856 7330048 (731887499477 / 100000) (732703107653 / 100000) := by
  exact
    packedTile4096 7321856 7330048 10 516 2705 _ _ (395159 / 25000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell7330048 :
    ThetaLowerSegment 7330048 7338240 (732703107653 / 100000) (733504546889 / 100000) := by
  exact
    packedTile4096 7330048 7338240 10 507 2707 _ _ (395187 / 25000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell7338240 :
    ThetaLowerSegment 7338240 7346432 (733504546889 / 100000) (734294976389 / 100000) := by
  exact
    packedTile4096 7338240 7346432 10 500 2708 _ _ (1580859 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell7346432 :
    ThetaLowerSegment 7346432 7354624 (734294976389 / 100000) (18377966557 / 2500) := by
  exact
    packedTile4096 7346432 7354624 10 521 2710 _ _ (1580971 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell7354624 :
    ThetaLowerSegment 7354624 7362816 (18377966557 / 2500) (36797831787 / 5000) := by
  exact
    packedTile4096 7354624 7362816 10 530 2711 _ _ (790541 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell7362816 :
    ThetaLowerSegment 7362816 7371008 (36797831787 / 5000) (14735419013 / 2000) := by
  exact
    packedTile4096 7362816 7371008 10 515 2713 _ _ (790597 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell7371008 :
    ThetaLowerSegment 7371008 7379200 (14735419013 / 2000) (73761853013 / 10000) := by
  exact
    packedTile4096 7371008 7379200 10 536 2714 _ _ (316261 / 20000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell7379200 :
    ThetaLowerSegment 7379200 7387392 (73761853013 / 10000) (369210944729 / 50000) := by
  exact
    packedTile4096 7379200 7387392 10 508 2716 _ _ (197677 / 12500) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell7387392 :
    ThetaLowerSegment 7387392 7395584 (369210944729 / 50000) (184803954003 / 25000) := by
  exact
    packedTile4096 7387392 7395584 10 502 2717 _ _ (1581527 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell7395584 :
    ThetaLowerSegment 7395584 7403776 (184803954003 / 25000) (370016761429 / 50000) := by
  exact
    packedTile4096 7395584 7403776 10 517 2719 _ _ (790819 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell7403776 :
    ThetaLowerSegment 7403776 7411968 (370016761429 / 50000) (92603445107 / 12500) := by
  exact
    packedTile4096 7403776 7411968 10 502 2720 _ _ (1581749 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell7411968 :
    ThetaLowerSegment 7411968 7420160 (92603445107 / 12500) (370836136781 / 50000) := by
  exact
    packedTile4096 7411968 7420160 10 534 2722 _ _ (1581859 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell7420160 :
    ThetaLowerSegment 7420160 7428352 (370836136781 / 50000) (185622538013 / 25000) := by
  exact
    packedTile4096 7420160 7428352 10 517 2723 _ _ (158197 / 10000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell7428352 :
    ThetaLowerSegment 7428352 7436544 (185622538013 / 25000) (185831768093 / 25000) := by
  exact
    packedTile4096 7428352 7436544 10 529 2725 _ _ (9888 / 625) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cell7436544 :
    ThetaLowerSegment 7436544 7444736 (185831768093 / 25000) (23254780486 / 3125) := by
  exact
    packedTile4096 7436544 7444736 10 522 2727 _ _ (158219 / 10000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell7444736 :
    ThetaLowerSegment 7444736 7452928 (23254780486 / 3125) (186247503063 / 25000) := by
  exact
    packedTile4096 7444736 7452928 10 529 2728 _ _ (15823 / 1000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell7452928 :
    ThetaLowerSegment 7452928 7461120 (186247503063 / 25000) (372892982241 / 50000) := by
  exact
    packedTile4096 7452928 7461120 10 503 2730 _ _ (158241 / 10000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell7461120 :
    ThetaLowerSegment 7461120 7469312 (372892982241 / 50000) (373283073421 / 50000) := by
  exact
    packedTile4096 7461120 7469312 10 493 2731 _ _ (39563 / 2500) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell7469312 :
    ThetaLowerSegment 7469312 7477504 (373283073421 / 50000) (373704053001 / 50000) := by
  exact
    packedTile4096 7469312 7477504 10 532 2733 _ _ (158263 / 10000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell7477504 :
    ThetaLowerSegment 7477504 7485696 (373704053001 / 50000) (748223216587 / 100000) := by
  exact
    packedTile4096 7477504 7485696 10 515 2734 _ _ (1582739 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell7485696 :
    ThetaLowerSegment 7485696 7493888 (748223216587 / 100000) (374516026213 / 50000) := by
  exact
    packedTile4096 7485696 7493888 10 511 2736 _ _ (1582849 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell7493888 :
    ThetaLowerSegment 7493888 7502080 (374516026213 / 50000) (187455487117 / 25000) := by
  exact
    packedTile4096 7493888 7502080 10 499 2737 _ _ (791479 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell7502080 :
    ThetaLowerSegment 7502080 7510272 (187455487117 / 25000) (187660494423 / 25000) := by
  exact
    packedTile4096 7502080 7510272 10 518 2738 _ _ (395767 / 25000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell7510272 :
    ThetaLowerSegment 7510272 7518464 (187660494423 / 25000) (751469979263 / 100000) := by
  exact
    packedTile4096 7510272 7518464 10 523 2740 _ _ (1583177 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell7518464 :
    ThetaLowerSegment 7518464 7526656 (751469979263 / 100000) (752250539261 / 100000) := by
  exact
    packedTile4096 7518464 7526656 10 493 2741 _ _ (791643 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell7526656 :
    ThetaLowerSegment 7526656 7534848 (752250539261 / 100000) (753077071451 / 100000) := by
  exact
    packedTile4096 7526656 7534848 10 522 2743 _ _ (316679 / 20000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell7534848 :
    ThetaLowerSegment 7534848 7543040 (753077071451 / 100000) (376957372269 / 50000) := by
  exact
    packedTile4096 7534848 7543040 10 529 2744 _ _ (1583503 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell7543040 :
    ThetaLowerSegment 7543040 7551232 (376957372269 / 50000) (377375445837 / 50000) := by
  exact
    packedTile4096 7543040 7551232 10 528 2746 _ _ (395903 / 25000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell7551232 :
    ThetaLowerSegment 7551232 7559424 (377375445837 / 50000) (188894398509 / 25000) := by
  exact
    packedTile4096 7551232 7559424 10 522 2747 _ _ (1583721 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell7559424 :
    ThetaLowerSegment 7559424 7567616 (188894398509 / 25000) (756364757049 / 100000) := by
  exact
    packedTile4096 7559424 7567616 10 497 2749 _ _ (1583829 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell7567616 :
    ThetaLowerSegment 7567616 7575808 (756364757049 / 100000) (151433879409 / 20000) := by
  exact
    packedTile4096 7567616 7575808 10 508 2750 _ _ (1583937 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell7575808 :
    ThetaLowerSegment 7575808 7584000 (151433879409 / 20000) (151595452101 / 20000) := by
  exact
    packedTile4096 7575808 7584000 10 510 2752 _ _ (792023 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell7584000 :
    ThetaLowerSegment 7584000 7592192 (151595452101 / 20000) (758799436431 / 100000) := by
  exact
    packedTile4096 7584000 7592192 10 519 2753 _ _ (792077 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell7592192 :
    ThetaLowerSegment 7592192 7600384 (758799436431 / 100000) (6077201481 / 800) := by
  exact
    packedTile4096 7592192 7600384 10 537 2755 _ _ (792131 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell7600384 :
    ThetaLowerSegment 7600384 7608576 (6077201481 / 800) (380250495639 / 50000) := by
  exact
    packedTile4096 7600384 7608576 10 537 2756 _ _ (1584369 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell7608576 :
    ThetaLowerSegment 7608576 7616768 (380250495639 / 50000) (190324099683 / 25000) := by
  exact
    packedTile4096 7608576 7616768 10 502 2758 _ _ (1584477 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell7616768 :
    ThetaLowerSegment 7616768 7624960 (190324099683 / 25000) (762121967517 / 100000) := by
  exact
    packedTile4096 7616768 7624960 10 521 2759 _ _ (316917 / 20000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell7624960 :
    ThetaLowerSegment 7624960 7633152 (762121967517 / 100000) (152588884533 / 20000) := by
  exact
    packedTile4096 7624960 7633152 10 519 2761 _ _ (396173 / 25000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell7633152 :
    ThetaLowerSegment 7633152 7641344 (152588884533 / 20000) (152750851093 / 20000) := by
  exact
    packedTile4096 7633152 7641344 10 511 2762 _ _ (1981 / 125) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cell7641344 :
    ThetaLowerSegment 7641344 7649536 (152750851093 / 20000) (764591086361 / 100000) := by
  exact
    packedTile4096 7641344 7649536 10 528 2764 _ _ (1584907 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell7649536 :
    ThetaLowerSegment 7649536 7657728 (764591086361 / 100000) (153080205703 / 20000) := by
  exact
    packedTile4096 7649536 7657728 10 511 2765 _ _ (792507 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell7657728 :
    ThetaLowerSegment 7657728 7665920 (153080205703 / 20000) (191556719139 / 25000) := by
  exact
    packedTile4096 7657728 7665920 10 521 2767 _ _ (1585121 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell7665920 :
    ThetaLowerSegment 7665920 7674112 (191556719139 / 25000) (23970696616 / 3125) := by
  exact
    packedTile4096 7665920 7674112 10 527 2768 _ _ (396307 / 25000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell7674112 :
    ThetaLowerSegment 7674112 7682304 (23970696616 / 3125) (767859715217 / 100000) := by
  exact
    packedTile4096 7674112 7682304 10 503 2770 _ _ (317067 / 20000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell7682304 :
    ThetaLowerSegment 7682304 7690496 (767859715217 / 100000) (768692072267 / 100000) := by
  exact
    packedTile4096 7682304 7690496 10 525 2771 _ _ (792721 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell7690496 :
    ThetaLowerSegment 7690496 7698688 (768692072267 / 100000) (769527656063 / 100000) := by
  exact
    packedTile4096 7690496 7698688 10 527 2773 _ _ (396387 / 25000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell7698688 :
    ThetaLowerSegment 7698688 7706880 (769527656063 / 100000) (192582895787 / 25000) := by
  exact
    packedTile4096 7698688 7706880 10 507 2774 _ _ (317131 / 20000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell7706880 :
    ThetaLowerSegment 7706880 7715072 (192582895787 / 25000) (192789044717 / 25000) := by
  exact
    packedTile4096 7706880 7715072 10 520 2776 _ _ (1585761 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell7715072 :
    ThetaLowerSegment 7715072 7723264 (192789044717 / 25000) (96498396647 / 12500) := by
  exact
    packedTile4096 7715072 7723264 10 524 2777 _ _ (1585867 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell7723264 :
    ThetaLowerSegment 7723264 7731456 (96498396647 / 12500) (38639642373 / 5000) := by
  exact
    packedTile4096 7723264 7731456 10 508 2779 _ _ (1585973 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell7731456 :
    ThetaLowerSegment 7731456 7739648 (38639642373 / 5000) (773587473039 / 100000) := by
  exact
    packedTile4096 7731456 7739648 10 501 2780 _ _ (1586079 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell7739648 :
    ThetaLowerSegment 7739648 7747840 (773587473039 / 100000) (774374220799 / 100000) := by
  exact
    packedTile4096 7739648 7747840 10 496 2782 _ _ (317237 / 20000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell7747840 :
    ThetaLowerSegment 7747840 7756032 (774374220799 / 100000) (387609856951 / 50000) := by
  exact
    packedTile4096 7747840 7756032 10 533 2783 _ _ (1586291 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell7756032 :
    ThetaLowerSegment 7756032 7764224 (387609856951 / 50000) (776033535563 / 100000) := by
  exact
    packedTile4096 7756032 7764224 10 513 2784 _ _ (1586397 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell7764224 :
    ThetaLowerSegment 7764224 7772416 (776033535563 / 100000) (776833132571 / 100000) := by
  exact
    packedTile4096 7764224 7772416 10 504 2786 _ _ (793251 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell7772416 :
    ThetaLowerSegment 7772416 7780608 (776833132571 / 100000) (155534172319 / 20000) := by
  exact
    packedTile4096 7772416 7780608 10 528 2787 _ _ (99163 / 6250) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell7780608 :
    ThetaLowerSegment 7780608 7788800 (155534172319 / 20000) (194611691063 / 25000) := by
  exact
    packedTile4096 7780608 7788800 10 489 2789 _ _ (1586713 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell7788800 :
    ThetaLowerSegment 7788800 7796992 (194611691063 / 25000) (389633574579 / 50000) := by
  exact
    packedTile4096 7788800 7796992 10 517 2790 _ _ (793409 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell7796992 :
    ThetaLowerSegment 7796992 7805184 (389633574579 / 50000) (780093936041 / 100000) := by
  exact
    packedTile4096 7796992 7805184 10 521 2792 _ _ (1586923 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell7805184 :
    ThetaLowerSegment 7805184 7813376 (780093936041 / 100000) (780944583049 / 100000) := by
  exact
    packedTile4096 7805184 7813376 10 536 2793 _ _ (396757 / 25000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell7813376 :
    ThetaLowerSegment 7813376 7821568 (780944583049 / 100000) (390869868341 / 50000) := by
  exact
    packedTile4096 7813376 7821568 10 501 2795 _ _ (1587133 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell7821568 :
    ThetaLowerSegment 7821568 7829760 (390869868341 / 50000) (391277788507 / 50000) := by
  exact
    packedTile4096 7821568 7829760 10 514 2796 _ _ (793619 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell7829760 :
    ThetaLowerSegment 7829760 7837952 (391277788507 / 50000) (783366709287 / 100000) := by
  exact
    packedTile4096 7829760 7837952 10 511 2798 _ _ (1587343 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell7837952 :
    ThetaLowerSegment 7837952 7846144 (783366709287 / 100000) (156846056091 / 20000) := by
  exact
    packedTile4096 7837952 7846144 10 544 2799 _ _ (1587447 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell7846144 :
    ThetaLowerSegment 7846144 7854336 (156846056091 / 20000) (785052632391 / 100000) := by
  exact
    packedTile4096 7846144 7854336 10 518 2801 _ _ (49611 / 3125) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell7854336 :
    ThetaLowerSegment 7854336 7862528 (785052632391 / 100000) (785881388823 / 100000) := by
  exact
    packedTile4096 7854336 7862528 10 522 2802 _ _ (198457 / 12500) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell7862528 :
    ThetaLowerSegment 7862528 7870720 (785881388823 / 100000) (786695909703 / 100000) := by
  exact
    packedTile4096 7862528 7870720 10 513 2804 _ _ (19847 / 1250) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell7870720 :
    ThetaLowerSegment 7870720 7878912 (786695909703 / 100000) (787527950963 / 100000) := by
  exact
    packedTile4096 7870720 7878912 10 524 2805 _ _ (317573 / 20000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell7878912 :
    ThetaLowerSegment 7878912 7887104 (787527950963 / 100000) (788353694843 / 100000) := by
  exact
    packedTile4096 7878912 7887104 10 520 2806 _ _ (1587969 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell7887104 :
    ThetaLowerSegment 7887104 7895296 (788353694843 / 100000) (789187432643 / 100000) := by
  exact
    packedTile4096 7887104 7895296 10 525 2808 _ _ (198509 / 12500) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell7895296 :
    ThetaLowerSegment 7895296 7903488 (789187432643 / 100000) (789967227059 / 100000) := by
  exact
    packedTile4096 7895296 7903488 10 491 2809 _ _ (99261 / 6250) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell7903488 :
    ThetaLowerSegment 7903488 7911680 (789967227059 / 100000) (790810603739 / 100000) := by
  exact
    packedTile4096 7903488 7911680 10 531 2811 _ _ (39707 / 2500) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell7911680 :
    ThetaLowerSegment 7911680 7919872 (790810603739 / 100000) (791623856347 / 100000) := by
  exact
    packedTile4096 7911680 7919872 10 512 2812 _ _ (49637 / 3125) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell7919872 :
    ThetaLowerSegment 7919872 7928064 (791623856347 / 100000) (158488067733 / 20000) := by
  exact
    packedTile4096 7919872 7928064 10 514 2814 _ _ (1588487 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell7928064 :
    ThetaLowerSegment 7928064 7936256 (158488067733 / 20000) (158652645657 / 20000) := by
  exact
    packedTile4096 7928064 7936256 10 518 2815 _ _ (158859 / 10000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell7936256 :
    ThetaLowerSegment 7936256 7944448 (158652645657 / 20000) (794086171777 / 100000) := by
  exact
    packedTile4096 7936256 7944448 10 518 2817 _ _ (794347 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell7944448 :
    ThetaLowerSegment 7944448 7952640 (794086171777 / 100000) (397456967507 / 50000) := by
  exact
    packedTile4096 7944448 7952640 10 521 2818 _ _ (1588797 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell7952640 :
    ThetaLowerSegment 7952640 7960832 (397456967507 / 50000) (397857370307 / 50000) := by
  exact
    packedTile4096 7952640 7960832 10 504 2820 _ _ (15889 / 1000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell7960832 :
    ThetaLowerSegment 7960832 7969024 (397857370307 / 50000) (19912810503 / 2500) := by
  exact
    packedTile4096 7960832 7969024 10 502 2821 _ _ (1589003 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell7969024 :
    ThetaLowerSegment 7969024 7977216 (19912810503 / 2500) (24917432016 / 3125) := by
  exact
    packedTile4096 7969024 7977216 10 532 2822 _ _ (794553 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell7977216 :
    ThetaLowerSegment 7977216 7985408 (24917432016 / 3125) (798182623983 / 100000) := by
  exact
    packedTile4096 7977216 7985408 10 519 2824 _ _ (1589209 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell7985408 :
    ThetaLowerSegment 7985408 7993600 (798182623983 / 100000) (798986815349 / 100000) := by
  exact
    packedTile4096 7985408 7993600 10 506 2825 _ _ (1589311 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell7993600 :
    ThetaLowerSegment 7993600 8001792 (798986815349 / 100000) (799799005903 / 100000) := by
  exact
    packedTile4096 7993600 8001792 10 511 2827 _ _ (794707 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell8001792 :
    ThetaLowerSegment 8001792 8009984 (799799005903 / 100000) (800625554223 / 100000) := by
  exact
    packedTile4096 8001792 8009984 10 520 2828 _ _ (397379 / 25000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell8009984 :
    ThetaLowerSegment 8009984 8018176 (800625554223 / 100000) (801420363223 / 100000) := by
  exact
    packedTile4096 8009984 8018176 10 500 2830 _ _ (794809 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell8018176 :
    ThetaLowerSegment 8018176 8026368 (801420363223 / 100000) (160450039517 / 20000) := by
  exact
    packedTile4096 8018176 8026368 10 522 2831 _ _ (1589721 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell8026368 :
    ThetaLowerSegment 8026368 8034560 (160450039517 / 20000) (803032390501 / 100000) := by
  exact
    packedTile4096 8026368 8034560 10 492 2833 _ _ (1589823 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell8034560 :
    ThetaLowerSegment 8034560 8042752 (803032390501 / 100000) (401930370713 / 50000) := by
  exact
    packedTile4096 8034560 8042752 10 521 2834 _ _ (63597 / 4000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell8042752 :
    ThetaLowerSegment 8042752 8050944 (401930370713 / 50000) (402331057517 / 50000) := by
  exact
    packedTile4096 8042752 8050944 10 504 2835 _ _ (1590027 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell8050944 :
    ThetaLowerSegment 8050944 8059136 (402331057517 / 50000) (402762777269 / 50000) := by
  exact
    packedTile4096 8050944 8059136 10 543 2837 _ _ (99383 / 6250) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell8059136 :
    ThetaLowerSegment 8059136 8067328 (402762777269 / 50000) (201587720977 / 25000) := by
  exact
    packedTile4096 8059136 8067328 10 519 2838 _ _ (159023 / 10000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell8067328 :
    ThetaLowerSegment 8067328 8075520 (201587720977 / 25000) (201789693141 / 25000) := by
  exact
    packedTile4096 8067328 8075520 10 508 2840 _ _ (397583 / 25000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell8075520 :
    ThetaLowerSegment 8075520 8083712 (201789693141 / 25000) (403975404099 / 50000) := by
  exact
    packedTile4096 8075520 8083712 10 498 2841 _ _ (1590433 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell8083712 :
    ThetaLowerSegment 8083712 8091904 (403975404099 / 50000) (404379399989 / 50000) := by
  exact
    packedTile4096 8083712 8091904 10 508 2843 _ _ (318107 / 20000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell8091904 :
    ThetaLowerSegment 8091904 8096000 (404379399989 / 50000) (404582206079 / 50000) := by
  exact
    packedTile4096 8091904 8096000 9 255 2844 _ _ (397659 / 25000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

/-- Join adjacent theta certificates from 4000000 to 4032768 at their common bounds. -/
private theorem segment_4000000_4032768 :
    ThetaLowerSegment 4000000 4032768 (39965831043 / 10000) (40295179 / 10) := by
  exact
    (segment_join
      (segment_join (segment_join cell4000000 cell4004096) (segment_join cell4008192 cell4012288))
      (segment_join (segment_join cell4016384 cell4020480) (segment_join cell4024576 cell4028672)))

/-- Join adjacent theta certificates from 4032768 to 4065536 at their common bounds. -/
private theorem segment_4032768_4065536 :
    ThetaLowerSegment 4032768 4065536 (40295179 / 10) (40626831771 / 10000) := by
  exact
    (segment_join
      (segment_join (segment_join cell4032768 cell4036864) (segment_join cell4040960 cell4045056))
      (segment_join (segment_join cell4049152 cell4053248) (segment_join cell4057344 cell4061440)))

/-- Join adjacent theta certificates from 4000000 to 4065536 at their common bounds. -/
private theorem segment_4000000_4065536 :
    ThetaLowerSegment 4000000 4065536 (39965831043 / 10000) (40626831771 / 10000) := by
  exact (segment_join segment_4000000_4032768 segment_4032768_4065536)

/-- Join adjacent theta certificates from 4065536 to 4098304 at their common bounds. -/
private theorem segment_4065536_4098304 :
    ThetaLowerSegment 4065536 4098304 (40626831771 / 10000) (409566828037 / 100000) := by
  exact
    (segment_join
      (segment_join (segment_join cell4065536 cell4069632) (segment_join cell4073728 cell4077824))
      (segment_join (segment_join cell4081920 cell4086016) (segment_join cell4090112 cell4094208)))

/-- Join adjacent theta certificates from 4098304 to 4131072 at their common bounds. -/
private theorem segment_4098304_4131072 :
    ThetaLowerSegment 4098304 4131072 (409566828037 / 100000) (412801582941 / 100000) := by
  exact
    (segment_join
      (segment_join (segment_join cell4098304 cell4102400) (segment_join cell4106496 cell4110592))
      (segment_join (segment_join cell4114688 cell4118784) (segment_join cell4122880 cell4126976)))

/-- Join adjacent theta certificates from 4065536 to 4131072 at their common bounds. -/
private theorem segment_4065536_4131072 :
    ThetaLowerSegment 4065536 4131072 (40626831771 / 10000) (412801582941 / 100000) := by
  exact (segment_join segment_4065536_4098304 segment_4098304_4131072)

/-- Join adjacent theta certificates from 4000000 to 4131072 at their common bounds. -/
private theorem segment_4000000_4131072 :
    ThetaLowerSegment 4000000 4131072 (39965831043 / 10000) (412801582941 / 100000) := by
  exact (segment_join segment_4000000_4065536 segment_4065536_4131072)

/-- Join adjacent theta certificates from 4131072 to 4163840 at their common bounds. -/
private theorem segment_4131072_4163840 :
    ThetaLowerSegment 4131072 4163840 (412801582941 / 100000) (208049496167 / 50000) := by
  exact
    (segment_join
      (segment_join (segment_join cell4131072 cell4135168) (segment_join cell4139264 cell4143360))
      (segment_join (segment_join cell4147456 cell4151552) (segment_join cell4155648 cell4159744)))

/-- Join adjacent theta certificates from 4163840 to 4196608 at their common bounds. -/
private theorem segment_4163840_4196608 :
    ThetaLowerSegment 4163840 4196608 (208049496167 / 50000) (104844950147 / 25000) := by
  exact
    (segment_join
      (segment_join (segment_join cell4163840 cell4167936) (segment_join cell4172032 cell4176128))
      (segment_join (segment_join cell4180224 cell4184320) (segment_join cell4188416 cell4192512)))

/-- Join adjacent theta certificates from 4131072 to 4196608 at their common bounds. -/
private theorem segment_4131072_4196608 :
    ThetaLowerSegment 4131072 4196608 (412801582941 / 100000) (104844950147 / 25000) := by
  exact (segment_join segment_4131072_4163840 segment_4163840_4196608)

/-- Join adjacent theta certificates from 4196608 to 4229376 at their common bounds. -/
private theorem segment_4196608_4229376 :
    ThetaLowerSegment 4196608 4229376 (104844950147 / 25000) (26415915997 / 6250) := by
  exact
    (segment_join
      (segment_join (segment_join cell4196608 cell4200704) (segment_join cell4204800 cell4208896))
      (segment_join (segment_join cell4212992 cell4217088) (segment_join cell4221184 cell4225280)))

/-- Join adjacent theta certificates from 4229376 to 4262144 at their common bounds. -/
private theorem segment_4229376_4262144 :
    ThetaLowerSegment 4229376 4262144 (26415915997 / 6250) (425914394717 / 100000) := by
  exact
    (segment_join
      (segment_join (segment_join cell4229376 cell4233472) (segment_join cell4237568 cell4241664))
      (segment_join (segment_join cell4245760 cell4249856) (segment_join cell4253952 cell4258048)))

/-- Join adjacent theta certificates from 4196608 to 4262144 at their common bounds. -/
private theorem segment_4196608_4262144 :
    ThetaLowerSegment 4196608 4262144 (104844950147 / 25000) (425914394717 / 100000) := by
  exact (segment_join segment_4196608_4229376 segment_4229376_4262144)

/-- Join adjacent theta certificates from 4131072 to 4262144 at their common bounds. -/
private theorem segment_4131072_4262144 :
    ThetaLowerSegment 4131072 4262144 (412801582941 / 100000) (425914394717 / 100000) := by
  exact (segment_join segment_4131072_4196608 segment_4196608_4262144)

/-- Join adjacent theta certificates from 4000000 to 4262144 at their common bounds. -/
private theorem segment_4000000_4262144 :
    ThetaLowerSegment 4000000 4262144 (39965831043 / 10000) (425914394717 / 100000) := by
  exact (segment_join segment_4000000_4131072 segment_4131072_4262144)

/-- Join adjacent theta certificates from 4262144 to 4294912 at their common bounds. -/
private theorem segment_4262144_4294912 :
    ThetaLowerSegment 4262144 4294912 (425914394717 / 100000) (429137597783 / 100000) := by
  exact
    (segment_join
      (segment_join (segment_join cell4262144 cell4266240) (segment_join cell4270336 cell4274432))
      (segment_join (segment_join cell4278528 cell4282624) (segment_join cell4286720 cell4290816)))

/-- Join adjacent theta certificates from 4294912 to 4327680 at their common bounds. -/
private theorem segment_4294912_4327680 :
    ThetaLowerSegment 4294912 4327680 (429137597783 / 100000) (86484093177 / 20000) := by
  exact
    (segment_join
      (segment_join (segment_join cell4294912 cell4299008) (segment_join cell4303104 cell4307200))
      (segment_join (segment_join cell4311296 cell4315392) (segment_join cell4319488 cell4323584)))

/-- Join adjacent theta certificates from 4262144 to 4327680 at their common bounds. -/
private theorem segment_4262144_4327680 :
    ThetaLowerSegment 4262144 4327680 (425914394717 / 100000) (86484093177 / 20000) := by
  exact (segment_join segment_4262144_4294912 segment_4294912_4327680)

/-- Join adjacent theta certificates from 4327680 to 4360448 at their common bounds. -/
private theorem segment_4327680_4360448 :
    ThetaLowerSegment 4327680 4360448 (86484093177 / 20000) (435651466571 / 100000) := by
  exact
    (segment_join
      (segment_join (segment_join cell4327680 cell4331776) (segment_join cell4335872 cell4339968))
      (segment_join (segment_join cell4344064 cell4348160) (segment_join cell4352256 cell4356352)))

/-- Join adjacent theta certificates from 4360448 to 4393216 at their common bounds. -/
private theorem segment_4360448_4393216 :
    ThetaLowerSegment 4360448 4393216 (435651466571 / 100000) (219470317677 / 50000) := by
  exact
    (segment_join
      (segment_join (segment_join cell4360448 cell4364544) (segment_join cell4368640 cell4372736))
      (segment_join (segment_join cell4376832 cell4380928) (segment_join cell4385024 cell4389120)))

/-- Join adjacent theta certificates from 4327680 to 4393216 at their common bounds. -/
private theorem segment_4327680_4393216 :
    ThetaLowerSegment 4327680 4393216 (86484093177 / 20000) (219470317677 / 50000) := by
  exact (segment_join segment_4327680_4360448 segment_4360448_4393216)

/-- Join adjacent theta certificates from 4262144 to 4393216 at their common bounds. -/
private theorem segment_4262144_4393216 :
    ThetaLowerSegment 4262144 4393216 (425914394717 / 100000) (219470317677 / 50000) := by
  exact (segment_join segment_4262144_4327680 segment_4327680_4393216)

/-- Join adjacent theta certificates from 4393216 to 4425984 at their common bounds. -/
private theorem segment_4393216_4425984 :
    ThetaLowerSegment 4393216 4425984 (219470317677 / 50000) (110559002979 / 25000) := by
  exact
    (segment_join
      (segment_join (segment_join cell4393216 cell4397312) (segment_join cell4401408 cell4405504))
      (segment_join (segment_join cell4409600 cell4413696) (segment_join cell4417792 cell4421888)))

/-- Join adjacent theta certificates from 4425984 to 4458752 at their common bounds. -/
private theorem segment_4425984_4458752 :
    ThetaLowerSegment 4425984 4458752 (110559002979 / 25000) (445569702397 / 100000) := by
  exact
    (segment_join
      (segment_join (segment_join cell4425984 cell4430080) (segment_join cell4434176 cell4438272))
      (segment_join (segment_join cell4442368 cell4446464) (segment_join cell4450560 cell4454656)))

/-- Join adjacent theta certificates from 4393216 to 4458752 at their common bounds. -/
private theorem segment_4393216_4458752 :
    ThetaLowerSegment 4393216 4458752 (219470317677 / 50000) (445569702397 / 100000) := by
  exact (segment_join segment_4393216_4425984 segment_4425984_4458752)

/-- Join adjacent theta certificates from 4458752 to 4491520 at their common bounds. -/
private theorem segment_4458752_4491520 :
    ThetaLowerSegment 4458752 4491520 (445569702397 / 100000) (448882029913 / 100000) := by
  exact
    (segment_join
      (segment_join (segment_join cell4458752 cell4462848) (segment_join cell4466944 cell4471040))
      (segment_join (segment_join cell4475136 cell4479232) (segment_join cell4483328 cell4487424)))

/-- Join adjacent theta certificates from 4491520 to 4524288 at their common bounds. -/
private theorem segment_4491520_4524288 :
    ThetaLowerSegment 4491520 4524288 (448882029913 / 100000) (452108601477 / 100000) := by
  exact
    (segment_join
      (segment_join (segment_join cell4491520 cell4495616) (segment_join cell4499712 cell4503808))
      (segment_join (segment_join cell4507904 cell4512000) (segment_join cell4516096 cell4520192)))

/-- Join adjacent theta certificates from 4458752 to 4524288 at their common bounds. -/
private theorem segment_4458752_4524288 :
    ThetaLowerSegment 4458752 4524288 (445569702397 / 100000) (452108601477 / 100000) := by
  exact (segment_join segment_4458752_4491520 segment_4491520_4524288)

/-- Join adjacent theta certificates from 4393216 to 4524288 at their common bounds. -/
private theorem segment_4393216_4524288 :
    ThetaLowerSegment 4393216 4524288 (219470317677 / 50000) (452108601477 / 100000) := by
  exact (segment_join segment_4393216_4458752 segment_4458752_4524288)

/-- Join adjacent theta certificates from 4262144 to 4524288 at their common bounds. -/
private theorem segment_4262144_4524288 :
    ThetaLowerSegment 4262144 4524288 (425914394717 / 100000) (452108601477 / 100000) := by
  exact (segment_join segment_4262144_4393216 segment_4393216_4524288)

/-- Join adjacent theta certificates from 4000000 to 4524288 at their common bounds. -/
private theorem segment_4000000_4524288 :
    ThetaLowerSegment 4000000 4524288 (39965831043 / 10000) (452108601477 / 100000) := by
  exact (segment_join segment_4000000_4262144 segment_4262144_4524288)

/-- Join adjacent theta certificates from 4524288 to 4557056 at their common bounds. -/
private theorem segment_4524288_4557056 :
    ThetaLowerSegment 4524288 4557056 (452108601477 / 100000) (455387292079 / 100000) := by
  exact
    (segment_join
      (segment_join (segment_join cell4524288 cell4528384) (segment_join cell4532480 cell4536576))
      (segment_join (segment_join cell4540672 cell4544768) (segment_join cell4548864 cell4552960)))

/-- Join adjacent theta certificates from 4557056 to 4589824 at their common bounds. -/
private theorem segment_4557056_4589824 :
    ThetaLowerSegment 4557056 4589824 (455387292079 / 100000) (458652181057 / 100000) := by
  exact
    (segment_join
      (segment_join (segment_join cell4557056 cell4561152) (segment_join cell4565248 cell4569344))
      (segment_join (segment_join cell4573440 cell4577536) (segment_join cell4581632 cell4585728)))

/-- Join adjacent theta certificates from 4524288 to 4589824 at their common bounds. -/
private theorem segment_4524288_4589824 :
    ThetaLowerSegment 4524288 4589824 (452108601477 / 100000) (458652181057 / 100000) := by
  exact (segment_join segment_4524288_4557056 segment_4557056_4589824)

/-- Join adjacent theta certificates from 4589824 to 4622592 at their common bounds. -/
private theorem segment_4589824_4622592 :
    ThetaLowerSegment 4589824 4622592 (458652181057 / 100000) (461933928673 / 100000) := by
  exact
    (segment_join
      (segment_join (segment_join cell4589824 cell4593920) (segment_join cell4598016 cell4602112))
      (segment_join (segment_join cell4606208 cell4610304) (segment_join cell4614400 cell4618496)))

/-- Join adjacent theta certificates from 4622592 to 4655360 at their common bounds. -/
private theorem segment_4622592_4655360 :
    ThetaLowerSegment 4622592 4655360 (461933928673 / 100000) (232591709989 / 50000) := by
  exact
    (segment_join
      (segment_join (segment_join cell4622592 cell4626688) (segment_join cell4630784 cell4634880))
      (segment_join (segment_join cell4638976 cell4643072) (segment_join cell4647168 cell4651264)))

/-- Join adjacent theta certificates from 4589824 to 4655360 at their common bounds. -/
private theorem segment_4589824_4655360 :
    ThetaLowerSegment 4589824 4655360 (458652181057 / 100000) (232591709989 / 50000) := by
  exact (segment_join segment_4589824_4622592 segment_4622592_4655360)

/-- Join adjacent theta certificates from 4524288 to 4655360 at their common bounds. -/
private theorem segment_4524288_4655360 :
    ThetaLowerSegment 4524288 4655360 (452108601477 / 100000) (232591709989 / 50000) := by
  exact (segment_join segment_4524288_4589824 segment_4589824_4655360)

/-- Join adjacent theta certificates from 4655360 to 4688128 at their common bounds. -/
private theorem segment_4655360_4688128 :
    ThetaLowerSegment 4655360 4688128 (232591709989 / 50000) (93703468769 / 20000) := by
  exact
    (segment_join
      (segment_join (segment_join cell4655360 cell4659456) (segment_join cell4663552 cell4667648))
      (segment_join (segment_join cell4671744 cell4675840) (segment_join cell4679936 cell4684032)))

/-- Join adjacent theta certificates from 4688128 to 4720896 at their common bounds. -/
private theorem segment_4688128_4720896 :
    ThetaLowerSegment 4688128 4720896 (93703468769 / 20000) (235892591161 / 50000) := by
  exact
    (segment_join
      (segment_join (segment_join cell4688128 cell4692224) (segment_join cell4696320 cell4700416))
      (segment_join (segment_join cell4704512 cell4708608) (segment_join cell4712704 cell4716800)))

/-- Join adjacent theta certificates from 4655360 to 4720896 at their common bounds. -/
private theorem segment_4655360_4720896 :
    ThetaLowerSegment 4655360 4720896 (232591709989 / 50000) (235892591161 / 50000) := by
  exact (segment_join segment_4655360_4688128 segment_4688128_4720896)

/-- Join adjacent theta certificates from 4720896 to 4753664 at their common bounds. -/
private theorem segment_4720896_4753664 :
    ThetaLowerSegment 4720896 4753664 (235892591161 / 50000) (237514178911 / 50000) := by
  exact
    (segment_join
      (segment_join (segment_join cell4720896 cell4724992) (segment_join cell4729088 cell4733184))
      (segment_join (segment_join cell4737280 cell4741376) (segment_join cell4745472 cell4749568)))

/-- Join adjacent theta certificates from 4753664 to 4786432 at their common bounds. -/
private theorem segment_4753664_4786432 :
    ThetaLowerSegment 4753664 4786432 (237514178911 / 50000) (239148026797 / 50000) := by
  exact
    (segment_join
      (segment_join (segment_join cell4753664 cell4757760) (segment_join cell4761856 cell4765952))
      (segment_join (segment_join cell4770048 cell4774144) (segment_join cell4778240 cell4782336)))

/-- Join adjacent theta certificates from 4720896 to 4786432 at their common bounds. -/
private theorem segment_4720896_4786432 :
    ThetaLowerSegment 4720896 4786432 (235892591161 / 50000) (239148026797 / 50000) := by
  exact (segment_join segment_4720896_4753664 segment_4753664_4786432)

/-- Join adjacent theta certificates from 4655360 to 4786432 at their common bounds. -/
private theorem segment_4655360_4786432 :
    ThetaLowerSegment 4655360 4786432 (232591709989 / 50000) (239148026797 / 50000) := by
  exact (segment_join segment_4655360_4720896 segment_4720896_4786432)

/-- Join adjacent theta certificates from 4524288 to 4786432 at their common bounds. -/
private theorem segment_4524288_4786432 :
    ThetaLowerSegment 4524288 4786432 (452108601477 / 100000) (239148026797 / 50000) := by
  exact (segment_join segment_4524288_4655360 segment_4655360_4786432)

/-- Join adjacent theta certificates from 4786432 to 4819200 at their common bounds. -/
private theorem segment_4786432_4819200 :
    ThetaLowerSegment 4786432 4819200 (239148026797 / 50000) (481577521397 / 100000) := by
  exact
    (segment_join
      (segment_join (segment_join cell4786432 cell4790528) (segment_join cell4794624 cell4798720))
      (segment_join (segment_join cell4802816 cell4806912) (segment_join cell4811008 cell4815104)))

/-- Join adjacent theta certificates from 4819200 to 4851968 at their common bounds. -/
private theorem segment_4819200_4851968 :
    ThetaLowerSegment 4819200 4851968 (481577521397 / 100000) (96971472851 / 20000) := by
  exact
    (segment_join
      (segment_join (segment_join cell4819200 cell4823296) (segment_join cell4827392 cell4831488))
      (segment_join (segment_join cell4835584 cell4839680) (segment_join cell4843776 cell4847872)))

/-- Join adjacent theta certificates from 4786432 to 4851968 at their common bounds. -/
private theorem segment_4786432_4851968 :
    ThetaLowerSegment 4786432 4851968 (239148026797 / 50000) (96971472851 / 20000) := by
  exact (segment_join segment_4786432_4819200 segment_4819200_4851968)

/-- Join adjacent theta certificates from 4851968 to 4884736 at their common bounds. -/
private theorem segment_4851968_4884736 :
    ThetaLowerSegment 4851968 4884736 (96971472851 / 20000) (244069321429 / 50000) := by
  exact
    (segment_join
      (segment_join (segment_join cell4851968 cell4856064) (segment_join cell4860160 cell4864256))
      (segment_join (segment_join cell4868352 cell4872448) (segment_join cell4876544 cell4880640)))

/-- Join adjacent theta certificates from 4884736 to 4937984 at their common bounds. -/
private theorem segment_4884736_4937984 :
    ThetaLowerSegment 4884736 4937984 (244069321429 / 50000) (98701852861 / 20000) := by
  exact
    (segment_join
      (segment_join (segment_join cell4884736 cell4888832) (segment_join cell4892928 cell4897024))
      (segment_join (segment_join cell4905216 cell4913408) (segment_join cell4921600 cell4929792)))

/-- Join adjacent theta certificates from 4851968 to 4937984 at their common bounds. -/
private theorem segment_4851968_4937984 :
    ThetaLowerSegment 4851968 4937984 (96971472851 / 20000) (98701852861 / 20000) := by
  exact (segment_join segment_4851968_4884736 segment_4884736_4937984)

/-- Join adjacent theta certificates from 4786432 to 4937984 at their common bounds. -/
private theorem segment_4786432_4937984 :
    ThetaLowerSegment 4786432 4937984 (239148026797 / 50000) (98701852861 / 20000) := by
  exact (segment_join segment_4786432_4851968 segment_4851968_4937984)

/-- Join adjacent theta certificates from 4937984 to 5003520 at their common bounds. -/
private theorem segment_4937984_5003520 :
    ThetaLowerSegment 4937984 5003520 (98701852861 / 20000) (125029376341 / 25000) := by
  exact
    (segment_join
      (segment_join (segment_join cell4937984 cell4946176) (segment_join cell4954368 cell4962560))
      (segment_join (segment_join cell4970752 cell4978944) (segment_join cell4987136 cell4995328)))

/-- Join adjacent theta certificates from 5003520 to 5069056 at their common bounds. -/
private theorem segment_5003520_5069056 :
    ThetaLowerSegment 5003520 5069056 (125029376341 / 25000) (101328066599 / 20000) := by
  exact
    (segment_join
      (segment_join (segment_join cell5003520 cell5011712) (segment_join cell5019904 cell5028096))
      (segment_join (segment_join cell5036288 cell5044480) (segment_join cell5052672 cell5060864)))

/-- Join adjacent theta certificates from 4937984 to 5069056 at their common bounds. -/
private theorem segment_4937984_5069056 :
    ThetaLowerSegment 4937984 5069056 (98701852861 / 20000) (101328066599 / 20000) := by
  exact (segment_join segment_4937984_5003520 segment_5003520_5069056)

/-- Join adjacent theta certificates from 5069056 to 5134592 at their common bounds. -/
private theorem segment_5069056_5134592 :
    ThetaLowerSegment 5069056 5134592 (101328066599 / 20000) (64150132809 / 12500) := by
  exact
    (segment_join
      (segment_join (segment_join cell5069056 cell5077248) (segment_join cell5085440 cell5093632))
      (segment_join (segment_join cell5101824 cell5110016) (segment_join cell5118208 cell5126400)))

/-- Join adjacent theta certificates from 5134592 to 5200128 at their common bounds. -/
private theorem segment_5134592_5200128 :
    ThetaLowerSegment 5134592 5200128 (64150132809 / 12500) (259853468629 / 50000) := by
  exact
    (segment_join
      (segment_join (segment_join cell5134592 cell5142784) (segment_join cell5150976 cell5159168))
      (segment_join (segment_join cell5167360 cell5175552) (segment_join cell5183744 cell5191936)))

/-- Join adjacent theta certificates from 5069056 to 5200128 at their common bounds. -/
private theorem segment_5069056_5200128 :
    ThetaLowerSegment 5069056 5200128 (101328066599 / 20000) (259853468629 / 50000) := by
  exact (segment_join segment_5069056_5134592 segment_5134592_5200128)

/-- Join adjacent theta certificates from 4937984 to 5200128 at their common bounds. -/
private theorem segment_4937984_5200128 :
    ThetaLowerSegment 4937984 5200128 (98701852861 / 20000) (259853468629 / 50000) := by
  exact (segment_join segment_4937984_5069056 segment_5069056_5200128)

/-- Join adjacent theta certificates from 4786432 to 5200128 at their common bounds. -/
private theorem segment_4786432_5200128 :
    ThetaLowerSegment 4786432 5200128 (239148026797 / 50000) (259853468629 / 50000) := by
  exact (segment_join segment_4786432_4937984 segment_4937984_5200128)

/-- Join adjacent theta certificates from 4524288 to 5200128 at their common bounds. -/
private theorem segment_4524288_5200128 :
    ThetaLowerSegment 4524288 5200128 (452108601477 / 100000) (259853468629 / 50000) := by
  exact (segment_join segment_4524288_4786432 segment_4786432_5200128)

/-- Join adjacent theta certificates from 4000000 to 5200128 at their common bounds. -/
private theorem segment_4000000_5200128 :
    ThetaLowerSegment 4000000 5200128 (39965831043 / 10000) (259853468629 / 50000) := by
  exact (segment_join segment_4000000_4524288 segment_4524288_5200128)

/-- Join adjacent theta certificates from 5200128 to 5265664 at their common bounds. -/
private theorem segment_5200128_5265664 :
    ThetaLowerSegment 5200128 5265664 (259853468629 / 50000) (263160108589 / 50000) := by
  exact
    (segment_join
      (segment_join (segment_join cell5200128 cell5208320) (segment_join cell5216512 cell5224704))
      (segment_join (segment_join cell5232896 cell5241088) (segment_join cell5249280 cell5257472)))

/-- Join adjacent theta certificates from 5265664 to 5331200 at their common bounds. -/
private theorem segment_5265664_5331200 :
    ThetaLowerSegment 5265664 5331200 (263160108589 / 50000) (532858318081 / 100000) := by
  exact
    (segment_join
      (segment_join (segment_join cell5265664 cell5273856) (segment_join cell5282048 cell5290240))
      (segment_join (segment_join cell5298432 cell5306624) (segment_join cell5314816 cell5323008)))

/-- Join adjacent theta certificates from 5200128 to 5331200 at their common bounds. -/
private theorem segment_5200128_5331200 :
    ThetaLowerSegment 5200128 5331200 (259853468629 / 50000) (532858318081 / 100000) := by
  exact (segment_join segment_5200128_5265664 segment_5265664_5331200)

/-- Join adjacent theta certificates from 5331200 to 5396736 at their common bounds. -/
private theorem segment_5331200_5396736 :
    ThetaLowerSegment 5331200 5396736 (532858318081 / 100000) (269711654461 / 50000) := by
  exact
    (segment_join
      (segment_join (segment_join cell5331200 cell5339392) (segment_join cell5347584 cell5355776))
      (segment_join (segment_join cell5363968 cell5372160) (segment_join cell5380352 cell5388544)))

/-- Join adjacent theta certificates from 5396736 to 5462272 at their common bounds. -/
private theorem segment_5396736_5462272 :
    ThetaLowerSegment 5396736 5462272 (269711654461 / 50000) (27299440553 / 5000) := by
  exact
    (segment_join
      (segment_join (segment_join cell5396736 cell5404928) (segment_join cell5413120 cell5421312))
      (segment_join (segment_join cell5429504 cell5437696) (segment_join cell5445888 cell5454080)))

/-- Join adjacent theta certificates from 5331200 to 5462272 at their common bounds. -/
private theorem segment_5331200_5462272 :
    ThetaLowerSegment 5331200 5462272 (532858318081 / 100000) (27299440553 / 5000) := by
  exact (segment_join segment_5331200_5396736 segment_5396736_5462272)

/-- Join adjacent theta certificates from 5200128 to 5462272 at their common bounds. -/
private theorem segment_5200128_5462272 :
    ThetaLowerSegment 5200128 5462272 (259853468629 / 50000) (27299440553 / 5000) := by
  exact (segment_join segment_5200128_5331200 segment_5331200_5462272)

/-- Join adjacent theta certificates from 5462272 to 5527808 at their common bounds. -/
private theorem segment_5462272_5527808 :
    ThetaLowerSegment 5462272 5527808 (27299440553 / 5000) (552460059531 / 100000) := by
  exact
    (segment_join
      (segment_join (segment_join cell5462272 cell5470464) (segment_join cell5478656 cell5486848))
      (segment_join (segment_join cell5495040 cell5503232) (segment_join cell5511424 cell5519616)))

/-- Join adjacent theta certificates from 5527808 to 5593344 at their common bounds. -/
private theorem segment_5527808_5593344 :
    ThetaLowerSegment 5527808 5593344 (552460059531 / 100000) (139749205611 / 25000) := by
  exact
    (segment_join
      (segment_join (segment_join cell5527808 cell5536000) (segment_join cell5544192 cell5552384))
      (segment_join (segment_join cell5560576 cell5568768) (segment_join cell5576960 cell5585152)))

/-- Join adjacent theta certificates from 5462272 to 5593344 at their common bounds. -/
private theorem segment_5462272_5593344 :
    ThetaLowerSegment 5462272 5593344 (27299440553 / 5000) (139749205611 / 25000) := by
  exact (segment_join segment_5462272_5527808 segment_5527808_5593344)

/-- Join adjacent theta certificates from 5593344 to 5650688 at their common bounds. -/
private theorem segment_5593344_5650688 :
    ThetaLowerSegment 5593344 5650688 (139749205611 / 25000) (22587462489 / 4000) := by
  exact
    (segment_join
      (segment_join (segment_join cell5593344 cell5601536) (segment_join cell5609728 cell5617920))
      (segment_join (segment_join cell5626112 cell5630208) (segment_join cell5638400 cell5646592)))

/-- Join adjacent theta certificates from 5650688 to 5683456 at their common bounds. -/
private theorem segment_5650688_5683456 :
    ThetaLowerSegment 5650688 5683456 (22587462489 / 4000) (567922474797 / 100000) := by
  exact
    (segment_join
      (segment_join (segment_join cell5650688 cell5654784) (segment_join cell5658880 cell5662976))
      (segment_join (segment_join cell5667072 cell5671168) (segment_join cell5675264 cell5679360)))

/-- Join adjacent theta certificates from 5593344 to 5683456 at their common bounds. -/
private theorem segment_5593344_5683456 :
    ThetaLowerSegment 5593344 5683456 (139749205611 / 25000) (567922474797 / 100000) := by
  exact (segment_join segment_5593344_5650688 segment_5650688_5683456)

/-- Join adjacent theta certificates from 5462272 to 5683456 at their common bounds. -/
private theorem segment_5462272_5683456 :
    ThetaLowerSegment 5462272 5683456 (27299440553 / 5000) (567922474797 / 100000) := by
  exact (segment_join segment_5462272_5593344 segment_5593344_5683456)

/-- Join adjacent theta certificates from 5200128 to 5683456 at their common bounds. -/
private theorem segment_5200128_5683456 :
    ThetaLowerSegment 5200128 5683456 (259853468629 / 50000) (567922474797 / 100000) := by
  exact (segment_join segment_5200128_5462272 segment_5462272_5683456)

/-- Join adjacent theta certificates from 5683456 to 5732608 at their common bounds. -/
private theorem segment_5683456_5732608 :
    ThetaLowerSegment 5683456 5732608 (567922474797 / 100000) (572925528091 / 100000) := by
  exact
    (segment_join
      (segment_join (segment_join cell5683456 cell5687552) (segment_join cell5691648 cell5695744))
      (segment_join (segment_join cell5699840 cell5708032) (segment_join cell5716224 cell5724416)))

/-- Join adjacent theta certificates from 5732608 to 5785856 at their common bounds. -/
private theorem segment_5732608_5785856 :
    ThetaLowerSegment 5732608 5785856 (572925528091 / 100000) (144541621591 / 25000) := by
  exact
    (segment_join
      (segment_join (segment_join cell5732608 cell5740800) (segment_join cell5748992 cell5757184))
      (segment_join (segment_join cell5765376 cell5773568) (segment_join cell5777664 cell5781760)))

/-- Join adjacent theta certificates from 5683456 to 5785856 at their common bounds. -/
private theorem segment_5683456_5785856 :
    ThetaLowerSegment 5683456 5785856 (567922474797 / 100000) (144541621591 / 25000) := by
  exact (segment_join segment_5683456_5732608 segment_5732608_5785856)

/-- Join adjacent theta certificates from 5785856 to 5818624 at their common bounds. -/
private theorem segment_5785856_5818624 :
    ThetaLowerSegment 5785856 5818624 (144541621591 / 25000) (290720005691 / 50000) := by
  exact
    (segment_join
      (segment_join (segment_join cell5785856 cell5789952) (segment_join cell5794048 cell5798144))
      (segment_join (segment_join cell5802240 cell5806336) (segment_join cell5810432 cell5814528)))

/-- Join adjacent theta certificates from 5818624 to 5851392 at their common bounds. -/
private theorem segment_5818624_5851392 :
    ThetaLowerSegment 5818624 5851392 (290720005691 / 50000) (584705376263 / 100000) := by
  exact
    (segment_join
      (segment_join (segment_join cell5818624 cell5822720) (segment_join cell5826816 cell5830912))
      (segment_join (segment_join cell5835008 cell5839104) (segment_join cell5843200 cell5847296)))

/-- Join adjacent theta certificates from 5785856 to 5851392 at their common bounds. -/
private theorem segment_5785856_5851392 :
    ThetaLowerSegment 5785856 5851392 (144541621591 / 25000) (584705376263 / 100000) := by
  exact (segment_join segment_5785856_5818624 segment_5818624_5851392)

/-- Join adjacent theta certificates from 5683456 to 5851392 at their common bounds. -/
private theorem segment_5683456_5851392 :
    ThetaLowerSegment 5683456 5851392 (567922474797 / 100000) (584705376263 / 100000) := by
  exact (segment_join segment_5683456_5785856 segment_5785856_5851392)

/-- Join adjacent theta certificates from 5851392 to 5884160 at their common bounds. -/
private theorem segment_5851392_5884160 :
    ThetaLowerSegment 5851392 5884160 (584705376263 / 100000) (587999971843 / 100000) := by
  exact
    (segment_join
      (segment_join (segment_join cell5851392 cell5855488) (segment_join cell5859584 cell5863680))
      (segment_join (segment_join cell5867776 cell5871872) (segment_join cell5875968 cell5880064)))

/-- Join adjacent theta certificates from 5884160 to 5937408 at their common bounds. -/
private theorem segment_5884160_5937408 :
    ThetaLowerSegment 5884160 5937408 (587999971843 / 100000) (18543924907 / 3125) := by
  exact
    (segment_join
      (segment_join (segment_join cell5884160 cell5888256) (segment_join cell5892352 cell5896448))
      (segment_join (segment_join cell5904640 cell5912832) (segment_join cell5921024 cell5929216)))

/-- Join adjacent theta certificates from 5851392 to 5937408 at their common bounds. -/
private theorem segment_5851392_5937408 :
    ThetaLowerSegment 5851392 5937408 (584705376263 / 100000) (18543924907 / 3125) := by
  exact (segment_join segment_5851392_5884160 segment_5884160_5937408)

/-- Join adjacent theta certificates from 5937408 to 6002944 at their common bounds. -/
private theorem segment_5937408_6002944 :
    ThetaLowerSegment 5937408 6002944 (18543924907 / 3125) (599906769703 / 100000) := by
  exact
    (segment_join
      (segment_join (segment_join cell5937408 cell5945600) (segment_join cell5953792 cell5961984))
      (segment_join (segment_join cell5970176 cell5978368) (segment_join cell5986560 cell5994752)))

/-- Join adjacent theta certificates from 6002944 to 6068480 at their common bounds. -/
private theorem segment_6002944_6068480 :
    ThetaLowerSegment 6002944 6068480 (599906769703 / 100000) (75805267921 / 12500) := by
  exact
    (segment_join
      (segment_join (segment_join cell6002944 cell6011136) (segment_join cell6019328 cell6027520))
      (segment_join (segment_join cell6035712 cell6043904) (segment_join cell6052096 cell6060288)))

/-- Join adjacent theta certificates from 5937408 to 6068480 at their common bounds. -/
private theorem segment_5937408_6068480 :
    ThetaLowerSegment 5937408 6068480 (18543924907 / 3125) (75805267921 / 12500) := by
  exact (segment_join segment_5937408_6002944 segment_6002944_6068480)

/-- Join adjacent theta certificates from 5851392 to 6068480 at their common bounds. -/
private theorem segment_5851392_6068480 :
    ThetaLowerSegment 5851392 6068480 (584705376263 / 100000) (75805267921 / 12500) := by
  exact (segment_join segment_5851392_5937408 segment_5937408_6068480)

/-- Join adjacent theta certificates from 5683456 to 6068480 at their common bounds. -/
private theorem segment_5683456_6068480 :
    ThetaLowerSegment 5683456 6068480 (567922474797 / 100000) (75805267921 / 12500) := by
  exact (segment_join segment_5683456_5851392 segment_5851392_6068480)

/-- Join adjacent theta certificates from 5200128 to 6068480 at their common bounds. -/
private theorem segment_5200128_6068480 :
    ThetaLowerSegment 5200128 6068480 (259853468629 / 50000) (75805267921 / 12500) := by
  exact (segment_join segment_5200128_5683456 segment_5683456_6068480)

/-- Join adjacent theta certificates from 6068480 to 6134016 at their common bounds. -/
private theorem segment_6068480_6134016 :
    ThetaLowerSegment 6068480 6134016 (75805267921 / 12500) (306503525409 / 50000) := by
  exact
    (segment_join
      (segment_join (segment_join cell6068480 cell6076672) (segment_join cell6084864 cell6093056))
      (segment_join (segment_join cell6101248 cell6109440) (segment_join cell6117632 cell6125824)))

/-- Join adjacent theta certificates from 6134016 to 6199552 at their common bounds. -/
private theorem segment_6134016_6199552 :
    ThetaLowerSegment 6134016 6199552 (306503525409 / 50000) (19361373387 / 3125) := by
  exact
    (segment_join
      (segment_join (segment_join cell6134016 cell6142208) (segment_join cell6150400 cell6158592))
      (segment_join (segment_join cell6166784 cell6174976) (segment_join cell6183168 cell6191360)))

/-- Join adjacent theta certificates from 6068480 to 6199552 at their common bounds. -/
private theorem segment_6068480_6199552 :
    ThetaLowerSegment 6068480 6199552 (75805267921 / 12500) (19361373387 / 3125) := by
  exact (segment_join segment_6068480_6134016 segment_6134016_6199552)

/-- Join adjacent theta certificates from 6199552 to 6256896 at their common bounds. -/
private theorem segment_6199552_6256896 :
    ThetaLowerSegment 6199552 6256896 (19361373387 / 3125) (1563165453 / 250) := by
  exact
    (segment_join
      (segment_join (segment_join cell6199552 cell6207744) (segment_join cell6215936 cell6224128))
      (segment_join (segment_join cell6232320 cell6236416) (segment_join cell6244608 cell6252800)))

/-- Join adjacent theta certificates from 6256896 to 6322432 at their common bounds. -/
private theorem segment_6256896_6322432 :
    ThetaLowerSegment 6256896 6322432 (1563165453 / 250) (315955593389 / 50000) := by
  exact
    (segment_join
      (segment_join (segment_join cell6256896 cell6265088) (segment_join cell6273280 cell6281472))
      (segment_join (segment_join cell6289664 cell6297856) (segment_join cell6306048 cell6314240)))

/-- Join adjacent theta certificates from 6199552 to 6322432 at their common bounds. -/
private theorem segment_6199552_6322432 :
    ThetaLowerSegment 6199552 6322432 (19361373387 / 3125) (315955593389 / 50000) := by
  exact (segment_join segment_6199552_6256896 segment_6256896_6322432)

/-- Join adjacent theta certificates from 6068480 to 6322432 at their common bounds. -/
private theorem segment_6068480_6322432 :
    ThetaLowerSegment 6068480 6322432 (75805267921 / 12500) (315955593389 / 50000) := by
  exact (segment_join segment_6068480_6199552 segment_6199552_6322432)

/-- Join adjacent theta certificates from 6322432 to 6387968 at their common bounds. -/
private theorem segment_6322432_6387968 :
    ThetaLowerSegment 6322432 6387968 (315955593389 / 50000) (319187875159 / 50000) := by
  exact
    (segment_join
      (segment_join (segment_join cell6322432 cell6330624) (segment_join cell6338816 cell6347008))
      (segment_join (segment_join cell6355200 cell6363392) (segment_join cell6371584 cell6379776)))

/-- Join adjacent theta certificates from 6387968 to 6445312 at their common bounds. -/
private theorem segment_6387968_6445312 :
    ThetaLowerSegment 6387968 6445312 (319187875159 / 50000) (161020251643 / 25000) := by
  exact
    (segment_join
      (segment_join (segment_join cell6387968 cell6396160) (segment_join cell6404352 cell6412544))
      (segment_join (segment_join cell6420736 cell6428928) (segment_join cell6437120 cell6441216)))

/-- Join adjacent theta certificates from 6322432 to 6445312 at their common bounds. -/
private theorem segment_6322432_6445312 :
    ThetaLowerSegment 6322432 6445312 (315955593389 / 50000) (161020251643 / 25000) := by
  exact (segment_join segment_6322432_6387968 segment_6387968_6445312)

/-- Join adjacent theta certificates from 6445312 to 6498560 at their common bounds. -/
private theorem segment_6445312_6498560 :
    ThetaLowerSegment 6445312 6498560 (161020251643 / 25000) (324698669829 / 50000) := by
  exact
    (segment_join
      (segment_join (segment_join cell6445312 cell6449408) (segment_join cell6453504 cell6461696))
      (segment_join (segment_join cell6469888 cell6478080) (segment_join cell6486272 cell6494464)))

/-- Join adjacent theta certificates from 6498560 to 6560000 at their common bounds. -/
private theorem segment_6498560_6560000 :
    ThetaLowerSegment 6498560 6560000 (324698669829 / 50000) (327782771549 / 50000) := by
  exact
    (segment_join
      (segment_join (segment_join cell6498560 cell6502656) (segment_join cell6510848 cell6519040))
      (segment_join (segment_join cell6527232 cell6535424) (segment_join cell6543616 cell6551808)))

/-- Join adjacent theta certificates from 6445312 to 6560000 at their common bounds. -/
private theorem segment_6445312_6560000 :
    ThetaLowerSegment 6445312 6560000 (161020251643 / 25000) (327782771549 / 50000) := by
  exact (segment_join segment_6445312_6498560 segment_6498560_6560000)

/-- Join adjacent theta certificates from 6322432 to 6560000 at their common bounds. -/
private theorem segment_6322432_6560000 :
    ThetaLowerSegment 6322432 6560000 (315955593389 / 50000) (327782771549 / 50000) := by
  exact (segment_join segment_6322432_6445312 segment_6445312_6560000)

/-- Join adjacent theta certificates from 6068480 to 6560000 at their common bounds. -/
private theorem segment_6068480_6560000 :
    ThetaLowerSegment 6068480 6560000 (75805267921 / 12500) (327782771549 / 50000) := by
  exact (segment_join segment_6068480_6322432 segment_6322432_6560000)

/-- Join adjacent theta certificates from 6560000 to 6625536 at their common bounds. -/
private theorem segment_6560000_6625536 :
    ThetaLowerSegment 6560000 6625536 (327782771549 / 50000) (165540366189 / 25000) := by
  exact
    (segment_join
      (segment_join (segment_join cell6560000 cell6568192) (segment_join cell6576384 cell6584576))
      (segment_join (segment_join cell6592768 cell6600960) (segment_join cell6609152 cell6617344)))

/-- Join adjacent theta certificates from 6625536 to 6691072 at their common bounds. -/
private theorem segment_6625536_6691072 :
    ThetaLowerSegment 6625536 6691072 (165540366189 / 25000) (668635858209 / 100000) := by
  exact
    (segment_join
      (segment_join (segment_join cell6625536 cell6633728) (segment_join cell6641920 cell6650112))
      (segment_join (segment_join cell6658304 cell6666496) (segment_join cell6674688 cell6682880)))

/-- Join adjacent theta certificates from 6560000 to 6691072 at their common bounds. -/
private theorem segment_6560000_6691072 :
    ThetaLowerSegment 6560000 6691072 (327782771549 / 50000) (668635858209 / 100000) := by
  exact (segment_join segment_6560000_6625536 segment_6625536_6691072)

/-- Join adjacent theta certificates from 6691072 to 6756608 at their common bounds. -/
private theorem segment_6691072_6756608 :
    ThetaLowerSegment 6691072 6756608 (668635858209 / 100000) (675274636871 / 100000) := by
  exact
    (segment_join
      (segment_join (segment_join cell6691072 cell6699264) (segment_join cell6707456 cell6715648))
      (segment_join (segment_join cell6723840 cell6732032) (segment_join cell6740224 cell6748416)))

/-- Join adjacent theta certificates from 6756608 to 6822144 at their common bounds. -/
private theorem segment_6756608_6822144 :
    ThetaLowerSegment 6756608 6822144 (675274636871 / 100000) (681824722063 / 100000) := by
  exact
    (segment_join
      (segment_join (segment_join cell6756608 cell6764800) (segment_join cell6772992 cell6781184))
      (segment_join (segment_join cell6789376 cell6797568) (segment_join cell6805760 cell6813952)))

/-- Join adjacent theta certificates from 6691072 to 6822144 at their common bounds. -/
private theorem segment_6691072_6822144 :
    ThetaLowerSegment 6691072 6822144 (668635858209 / 100000) (681824722063 / 100000) := by
  exact (segment_join segment_6691072_6756608 segment_6756608_6822144)

/-- Join adjacent theta certificates from 6560000 to 6822144 at their common bounds. -/
private theorem segment_6560000_6822144 :
    ThetaLowerSegment 6560000 6822144 (327782771549 / 50000) (681824722063 / 100000) := by
  exact (segment_join segment_6560000_6691072 segment_6691072_6822144)

/-- Join adjacent theta certificates from 6822144 to 6887680 at their common bounds. -/
private theorem segment_6822144_6887680 :
    ThetaLowerSegment 6822144 6887680 (681824722063 / 100000) (21513411772 / 3125) := by
  exact
    (segment_join
      (segment_join (segment_join cell6822144 cell6830336) (segment_join cell6838528 cell6846720))
      (segment_join (segment_join cell6854912 cell6863104) (segment_join cell6871296 cell6879488)))

/-- Join adjacent theta certificates from 6887680 to 6953216 at their common bounds. -/
private theorem segment_6887680_6953216 :
    ThetaLowerSegment 6887680 6953216 (21513411772 / 3125) (695032906621 / 100000) := by
  exact
    (segment_join
      (segment_join (segment_join cell6887680 cell6895872) (segment_join cell6904064 cell6912256))
      (segment_join (segment_join cell6920448 cell6928640) (segment_join cell6936832 cell6945024)))

/-- Join adjacent theta certificates from 6822144 to 6953216 at their common bounds. -/
private theorem segment_6822144_6953216 :
    ThetaLowerSegment 6822144 6953216 (681824722063 / 100000) (695032906621 / 100000) := by
  exact (segment_join segment_6822144_6887680 segment_6887680_6953216)

/-- Join adjacent theta certificates from 6953216 to 7018752 at their common bounds. -/
private theorem segment_6953216_7018752 :
    ThetaLowerSegment 6953216 7018752 (695032906621 / 100000) (701552332003 / 100000) := by
  exact
    (segment_join
      (segment_join (segment_join cell6953216 cell6961408) (segment_join cell6969600 cell6977792))
      (segment_join (segment_join cell6985984 cell6994176) (segment_join cell7002368 cell7010560)))

/-- Join adjacent theta certificates from 7018752 to 7084288 at their common bounds. -/
private theorem segment_7018752_7084288 :
    ThetaLowerSegment 7018752 7084288 (701552332003 / 100000) (708148136883 / 100000) := by
  exact
    (segment_join
      (segment_join (segment_join cell7018752 cell7026944) (segment_join cell7035136 cell7043328))
      (segment_join (segment_join cell7051520 cell7059712) (segment_join cell7067904 cell7076096)))

/-- Join adjacent theta certificates from 6953216 to 7084288 at their common bounds. -/
private theorem segment_6953216_7084288 :
    ThetaLowerSegment 6953216 7084288 (695032906621 / 100000) (708148136883 / 100000) := by
  exact (segment_join segment_6953216_7018752 segment_7018752_7084288)

/-- Join adjacent theta certificates from 6822144 to 7084288 at their common bounds. -/
private theorem segment_6822144_7084288 :
    ThetaLowerSegment 6822144 7084288 (681824722063 / 100000) (708148136883 / 100000) := by
  exact (segment_join segment_6822144_6953216 segment_6953216_7084288)

/-- Join adjacent theta certificates from 6560000 to 7084288 at their common bounds. -/
private theorem segment_6560000_7084288 :
    ThetaLowerSegment 6560000 7084288 (327782771549 / 50000) (708148136883 / 100000) := by
  exact (segment_join segment_6560000_6822144 segment_6822144_7084288)

/-- Join adjacent theta certificates from 6068480 to 7084288 at their common bounds. -/
private theorem segment_6068480_7084288 :
    ThetaLowerSegment 6068480 7084288 (75805267921 / 12500) (708148136883 / 100000) := by
  exact (segment_join segment_6068480_6560000 segment_6560000_7084288)

/-- Join adjacent theta certificates from 5200128 to 7084288 at their common bounds. -/
private theorem segment_5200128_7084288 :
    ThetaLowerSegment 5200128 7084288 (259853468629 / 50000) (708148136883 / 100000) := by
  exact (segment_join segment_5200128_6068480 segment_6068480_7084288)

/-- Join adjacent theta certificates from 4000000 to 7084288 at their common bounds. -/
private theorem segment_4000000_7084288 :
    ThetaLowerSegment 4000000 7084288 (39965831043 / 10000) (708148136883 / 100000) := by
  exact (segment_join segment_4000000_5200128 segment_5200128_7084288)

/-- Join adjacent theta certificates from 7084288 to 7149824 at their common bounds. -/
private theorem segment_7084288_7149824 :
    ThetaLowerSegment 7084288 7149824 (708148136883 / 100000) (14293694111 / 2000) := by
  exact
    (segment_join
      (segment_join (segment_join cell7084288 cell7092480) (segment_join cell7100672 cell7108864))
      (segment_join (segment_join cell7117056 cell7125248) (segment_join cell7133440 cell7141632)))

/-- Join adjacent theta certificates from 7149824 to 7215360 at their common bounds. -/
private theorem segment_7149824_7215360 :
    ThetaLowerSegment 7149824 7215360 (14293694111 / 2000) (721210879947 / 100000) := by
  exact
    (segment_join
      (segment_join (segment_join cell7149824 cell7158016) (segment_join cell7166208 cell7174400))
      (segment_join (segment_join cell7182592 cell7190784) (segment_join cell7198976 cell7207168)))

/-- Join adjacent theta certificates from 7084288 to 7215360 at their common bounds. -/
private theorem segment_7084288_7215360 :
    ThetaLowerSegment 7084288 7215360 (708148136883 / 100000) (721210879947 / 100000) := by
  exact (segment_join segment_7084288_7149824 segment_7149824_7215360)

/-- Join adjacent theta certificates from 7215360 to 7280896 at their common bounds. -/
private theorem segment_7215360_7280896 :
    ThetaLowerSegment 7215360 7280896 (721210879947 / 100000) (363893310903 / 50000) := by
  exact
    (segment_join
      (segment_join (segment_join cell7215360 cell7223552) (segment_join cell7231744 cell7239936))
      (segment_join (segment_join cell7248128 cell7256320) (segment_join cell7264512 cell7272704)))

/-- Join adjacent theta certificates from 7280896 to 7346432 at their common bounds. -/
private theorem segment_7280896_7346432 :
    ThetaLowerSegment 7280896 7346432 (363893310903 / 50000) (734294976389 / 100000) := by
  exact
    (segment_join
      (segment_join (segment_join cell7280896 cell7289088) (segment_join cell7297280 cell7305472))
      (segment_join (segment_join cell7313664 cell7321856) (segment_join cell7330048 cell7338240)))

/-- Join adjacent theta certificates from 7215360 to 7346432 at their common bounds. -/
private theorem segment_7215360_7346432 :
    ThetaLowerSegment 7215360 7346432 (721210879947 / 100000) (734294976389 / 100000) := by
  exact (segment_join segment_7215360_7280896 segment_7280896_7346432)

/-- Join adjacent theta certificates from 7084288 to 7346432 at their common bounds. -/
private theorem segment_7084288_7346432 :
    ThetaLowerSegment 7084288 7346432 (708148136883 / 100000) (734294976389 / 100000) := by
  exact (segment_join segment_7084288_7215360 segment_7215360_7346432)

/-- Join adjacent theta certificates from 7346432 to 7411968 at their common bounds. -/
private theorem segment_7346432_7411968 :
    ThetaLowerSegment 7346432 7411968 (734294976389 / 100000) (92603445107 / 12500) := by
  exact
    (segment_join
      (segment_join (segment_join cell7346432 cell7354624) (segment_join cell7362816 cell7371008))
      (segment_join (segment_join cell7379200 cell7387392) (segment_join cell7395584 cell7403776)))

/-- Join adjacent theta certificates from 7411968 to 7477504 at their common bounds. -/
private theorem segment_7411968_7477504 :
    ThetaLowerSegment 7411968 7477504 (92603445107 / 12500) (373704053001 / 50000) := by
  exact
    (segment_join
      (segment_join (segment_join cell7411968 cell7420160) (segment_join cell7428352 cell7436544))
      (segment_join (segment_join cell7444736 cell7452928) (segment_join cell7461120 cell7469312)))

/-- Join adjacent theta certificates from 7346432 to 7477504 at their common bounds. -/
private theorem segment_7346432_7477504 :
    ThetaLowerSegment 7346432 7477504 (734294976389 / 100000) (373704053001 / 50000) := by
  exact (segment_join segment_7346432_7411968 segment_7411968_7477504)

/-- Join adjacent theta certificates from 7477504 to 7543040 at their common bounds. -/
private theorem segment_7477504_7543040 :
    ThetaLowerSegment 7477504 7543040 (373704053001 / 50000) (376957372269 / 50000) := by
  exact
    (segment_join
      (segment_join (segment_join cell7477504 cell7485696) (segment_join cell7493888 cell7502080))
      (segment_join (segment_join cell7510272 cell7518464) (segment_join cell7526656 cell7534848)))

/-- Join adjacent theta certificates from 7543040 to 7608576 at their common bounds. -/
private theorem segment_7543040_7608576 :
    ThetaLowerSegment 7543040 7608576 (376957372269 / 50000) (380250495639 / 50000) := by
  exact
    (segment_join
      (segment_join (segment_join cell7543040 cell7551232) (segment_join cell7559424 cell7567616))
      (segment_join (segment_join cell7575808 cell7584000) (segment_join cell7592192 cell7600384)))

/-- Join adjacent theta certificates from 7477504 to 7608576 at their common bounds. -/
private theorem segment_7477504_7608576 :
    ThetaLowerSegment 7477504 7608576 (373704053001 / 50000) (380250495639 / 50000) := by
  exact (segment_join segment_7477504_7543040 segment_7543040_7608576)

/-- Join adjacent theta certificates from 7346432 to 7608576 at their common bounds. -/
private theorem segment_7346432_7608576 :
    ThetaLowerSegment 7346432 7608576 (734294976389 / 100000) (380250495639 / 50000) := by
  exact (segment_join segment_7346432_7477504 segment_7477504_7608576)

/-- Join adjacent theta certificates from 7084288 to 7608576 at their common bounds. -/
private theorem segment_7084288_7608576 :
    ThetaLowerSegment 7084288 7608576 (708148136883 / 100000) (380250495639 / 50000) := by
  exact (segment_join segment_7084288_7346432 segment_7346432_7608576)

/-- Join adjacent theta certificates from 7608576 to 7674112 at their common bounds. -/
private theorem segment_7608576_7674112 :
    ThetaLowerSegment 7608576 7674112 (380250495639 / 50000) (23970696616 / 3125) := by
  exact
    (segment_join
      (segment_join (segment_join cell7608576 cell7616768) (segment_join cell7624960 cell7633152))
      (segment_join (segment_join cell7641344 cell7649536) (segment_join cell7657728 cell7665920)))

/-- Join adjacent theta certificates from 7674112 to 7739648 at their common bounds. -/
private theorem segment_7674112_7739648 :
    ThetaLowerSegment 7674112 7739648 (23970696616 / 3125) (773587473039 / 100000) := by
  exact
    (segment_join
      (segment_join (segment_join cell7674112 cell7682304) (segment_join cell7690496 cell7698688))
      (segment_join (segment_join cell7706880 cell7715072) (segment_join cell7723264 cell7731456)))

/-- Join adjacent theta certificates from 7608576 to 7739648 at their common bounds. -/
private theorem segment_7608576_7739648 :
    ThetaLowerSegment 7608576 7739648 (380250495639 / 50000) (773587473039 / 100000) := by
  exact (segment_join segment_7608576_7674112 segment_7674112_7739648)

/-- Join adjacent theta certificates from 7739648 to 7805184 at their common bounds. -/
private theorem segment_7739648_7805184 :
    ThetaLowerSegment 7739648 7805184 (773587473039 / 100000) (780093936041 / 100000) := by
  exact
    (segment_join
      (segment_join (segment_join cell7739648 cell7747840) (segment_join cell7756032 cell7764224))
      (segment_join (segment_join cell7772416 cell7780608) (segment_join cell7788800 cell7796992)))

/-- Join adjacent theta certificates from 7805184 to 7870720 at their common bounds. -/
private theorem segment_7805184_7870720 :
    ThetaLowerSegment 7805184 7870720 (780093936041 / 100000) (786695909703 / 100000) := by
  exact
    (segment_join
      (segment_join (segment_join cell7805184 cell7813376) (segment_join cell7821568 cell7829760))
      (segment_join (segment_join cell7837952 cell7846144) (segment_join cell7854336 cell7862528)))

/-- Join adjacent theta certificates from 7739648 to 7870720 at their common bounds. -/
private theorem segment_7739648_7870720 :
    ThetaLowerSegment 7739648 7870720 (773587473039 / 100000) (786695909703 / 100000) := by
  exact (segment_join segment_7739648_7805184 segment_7805184_7870720)

/-- Join adjacent theta certificates from 7608576 to 7870720 at their common bounds. -/
private theorem segment_7608576_7870720 :
    ThetaLowerSegment 7608576 7870720 (380250495639 / 50000) (786695909703 / 100000) := by
  exact (segment_join segment_7608576_7739648 segment_7739648_7870720)

/-- Join adjacent theta certificates from 7870720 to 7936256 at their common bounds. -/
private theorem segment_7870720_7936256 :
    ThetaLowerSegment 7870720 7936256 (786695909703 / 100000) (158652645657 / 20000) := by
  exact
    (segment_join
      (segment_join (segment_join cell7870720 cell7878912) (segment_join cell7887104 cell7895296))
      (segment_join (segment_join cell7903488 cell7911680) (segment_join cell7919872 cell7928064)))

/-- Join adjacent theta certificates from 7936256 to 8001792 at their common bounds. -/
private theorem segment_7936256_8001792 :
    ThetaLowerSegment 7936256 8001792 (158652645657 / 20000) (799799005903 / 100000) := by
  exact
    (segment_join
      (segment_join (segment_join cell7936256 cell7944448) (segment_join cell7952640 cell7960832))
      (segment_join (segment_join cell7969024 cell7977216) (segment_join cell7985408 cell7993600)))

/-- Join adjacent theta certificates from 7870720 to 8001792 at their common bounds. -/
private theorem segment_7870720_8001792 :
    ThetaLowerSegment 7870720 8001792 (786695909703 / 100000) (799799005903 / 100000) := by
  exact (segment_join segment_7870720_7936256 segment_7936256_8001792)

/-- Join adjacent theta certificates from 8001792 to 8067328 at their common bounds. -/
private theorem segment_8001792_8067328 :
    ThetaLowerSegment 8001792 8067328 (799799005903 / 100000) (201587720977 / 25000) := by
  exact
    (segment_join
      (segment_join (segment_join cell8001792 cell8009984) (segment_join cell8018176 cell8026368))
      (segment_join (segment_join cell8034560 cell8042752) (segment_join cell8050944 cell8059136)))

/-- Join adjacent theta certificates from 8067328 to 8096000 at their common bounds. -/
private theorem segment_8067328_8096000 :
    ThetaLowerSegment 8067328 8096000 (201587720977 / 25000) (404582206079 / 50000) := by
  exact (segment_join (segment_join cell8067328 cell8075520) (segment_join cell8083712 cell8091904))

/-- Join adjacent theta certificates from 8001792 to 8096000 at their common bounds. -/
private theorem segment_8001792_8096000 :
    ThetaLowerSegment 8001792 8096000 (799799005903 / 100000) (404582206079 / 50000) := by
  exact (segment_join segment_8001792_8067328 segment_8067328_8096000)

/-- Join adjacent theta certificates from 7870720 to 8096000 at their common bounds. -/
private theorem segment_7870720_8096000 :
    ThetaLowerSegment 7870720 8096000 (786695909703 / 100000) (404582206079 / 50000) := by
  exact (segment_join segment_7870720_8001792 segment_8001792_8096000)

/-- Join adjacent theta certificates from 7608576 to 8096000 at their common bounds. -/
private theorem segment_7608576_8096000 :
    ThetaLowerSegment 7608576 8096000 (380250495639 / 50000) (404582206079 / 50000) := by
  exact (segment_join segment_7608576_7870720 segment_7870720_8096000)

/-- Join adjacent theta certificates from 7084288 to 8096000 at their common bounds. -/
private theorem segment_7084288_8096000 :
    ThetaLowerSegment 7084288 8096000 (708148136883 / 100000) (404582206079 / 50000) := by
  exact (segment_join segment_7084288_7608576 segment_7608576_8096000)

/-- The verified prime counts propagate the entry bound across this closed interval. -/
theorem theta_segment_4000000_8096000 :
    ThetaLowerSegment 4000000 8096000 (39965831043 / 10000) (404582206079 / 50000) := by
  exact (segment_join segment_4000000_7084288 segment_7084288_8096000)

end PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal
