/-
Copyright 2026 The Erdos1038LowerBound Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    http://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Erdos1038LowerBound.CellEval

/-!
# Stage 2 Pure-Kernel Leaf Certificates — Shard 21

Verifies 26 Stage-2 leaves (1398 adaptive `t`-cells) using pure-kernel `by decide`.
-/

@[expose] public section

open scoped Real
open Polynomial Erdos1038.Canonical Erdos1038.CellEval

namespace Erdos1038.Stage2Cert21

private def p16 : LeafParams :=
  ⟨240123904, 1277952, 1703936, 0, 425984, 770048, 1155072, 277406, 650658, 22907, [(112721920, 119275520, 165331), (119275520, 124518400, 300053), (124518400, 127795200, 480790), (127795200, 129761280, 669639), (129761280, 130547712, 669639), (130547712, 130940928, 669639), (130940928, 131072000, 669639)]⟩
private theorem h16_hdr : checkLeafHeader p16 = true := by decide
private theorem h16_c0 : checkCells p16 (-131072000) [((-126936064), true), ((-122800128), false), ((-114528256), false), ((-97984512), false), ((-64897024), false), (1277952, false), (1703936, false), (57212928, false), (84967424, false), (98844672, false), (105783296, false), (109252608, false)] 109252608 = true := by decide
private theorem h16_c1 : checkCells p16 109252608 [(110987264, false), (112721920, true), (115998720, false), (117637120, false), (118456320, true), (119275520, true), (120586240, false), (121896960, false), (123207680, false), (123863040, true), (124518400, true), (125337600, false)] 125337600 = true := by decide
private theorem h16_c2 : checkCells p16 125337600 [(126156800, false), (126976000, true), (127385600, true), (127590400, true), (127795200, true), (128286720, true), (128778240, false), (129269760, false), (129515520, false), (129761280, true), (129859584, true), (129957888, true)] 129957888 = true := by decide
private theorem h16_c3 : checkCells p16 129957888 [(130056192, true), (130154496, false), (130252800, false), (130351104, false), (130547712, false), (130744320, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_16 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((1277952 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((1703936 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((425984 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((770048 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((1155072 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h16_hdr h16_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h16_hdr h16_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h16_hdr h16_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h16_hdr h16_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h16_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (hc3))))

private def p50 : LeafParams :=
  ⟨240123904, 1916928, 2129920, 0, 212992, 192512, 385024, 276994, 654877, 15784, [(112721920, 119275520, 166483), (119275520, 124518400, 301207), (124518400, 127795200, 460191), (127795200, 129761280, 730403), (129761280, 130547712, 951165), (130547712, 130940928, 951165), (130940928, 131072000, 951165)]⟩
private theorem h50_hdr : checkLeafHeader p50 = true := by decide
private theorem h50_c0 : checkCells p50 (-131072000) [((-126916096), true), ((-122760192), false), ((-114448384), false), ((-97824768), false), ((-64577536), false), (1916928, false), (2129920, false), (57425920, false), (85073920, false), (98897920, false), (105809920, false), (109265920, false)] 109265920 = true := by decide
private theorem h50_c1 : checkCells p50 109265920 [(110993920, false), (112721920, true), (115998720, false), (117637120, false), (118456320, false), (118865920, false), (119275520, true), (120586240, true), (121896960, false), (123207680, false), (123863040, false), (124190720, true)] 124190720 = true := by decide
private theorem h50_c2 : checkCells p50 124190720 [(124518400, true), (125337600, true), (126156800, false), (126976000, false), (127385600, false), (127590400, true), (127795200, false), (128286720, false), (128778240, false), (129269760, false), (129515520, true), (129638400, true)] 129638400 = true := by decide
private theorem h50_c3 : checkCells p50 129638400 [(129761280, true), (129859584, false), (129957888, false), (130154496, false), (130351104, false), (130449408, false), (130547712, true), (130596864, false), (130646016, false), (130744320, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_50 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((1916928 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((2129920 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((212992 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((192512 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((385024 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h50_hdr h50_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h50_hdr h50_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h50_hdr h50_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h50_hdr h50_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h50_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (hc3))))

private def p71 : LeafParams :=
  ⟨240123904, 2342912, 2555904, 0, 212992, 577536, 770048, 281256, 649041, 16229, [(112721920, 119275520, 167752), (119275520, 124518400, 296803), (124518400, 127795200, 476429), (127795200, 129761280, 759905), (129761280, 130547712, 990515), (130547712, 130940928, 990515), (130940928, 131072000, 990515)]⟩
private theorem h71_hdr : checkLeafHeader p71 = true := by decide
private theorem h71_c0 : checkCells p71 (-131072000) [((-126902784), true), ((-122733568), false), ((-114395136), false), ((-97718272), false), ((-64364544), false), (2342912, false), (2555904, false), (57638912, false), (85180416, false), (98951168, false), (105836544, false), (109279232, false)] 109279232 = true := by decide
private theorem h71_c1 : checkCells p71 109279232 [(111000576, false), (112721920, true), (115998720, false), (117637120, false), (118456320, false), (118865920, true), (119275520, false), (120586240, false), (121896960, false), (123207680, false), (123535360, false), (123863040, true)] 123863040 = true := by decide
private theorem h71_c2 : checkCells p71 123863040 [(124190720, false), (124518400, false), (125337600, false), (126156800, false), (126976000, false), (127385600, true), (127795200, true), (128286720, false), (128778240, false), (129024000, false), (129269760, true), (129392640, true)] 129392640 = true := by decide
private theorem h71_c3 : checkCells p71 129392640 [(129454080, true), (129484800, true), (129515520, true), (129530880, true), (129538560, true), (129546240, true), (129553920, true), (129561600, true), (129569280, true), (129576960, true), (129584640, true), (129592320, true)] 129592320 = true := by decide
private theorem h71_c4 : checkCells p71 129592320 [(129607680, true), (129638400, true), (129669120, true), (129699840, true), (129761280, true), (129859584, true), (129957888, false), (130154496, false), (130351104, false), (130449408, false), (130547712, true), (130596864, false)] 130596864 = true := by decide
private theorem h71_c5 : checkCells p71 130596864 [(130646016, false), (130744320, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_71 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((2342912 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((2555904 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((212992 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((577536 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((770048 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h71_hdr h71_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h71_hdr h71_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h71_hdr h71_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h71_hdr h71_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h71_hdr h71_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h71_hdr h71_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h71_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p92 : LeafParams :=
  ⟨240123904, 1703936, 2129920, 1277952, 1703936, 0, 770048, 282035, 644143, 0, [(112721920, 119275520, 167319), (119275520, 124518400, 214323), (124518400, 127795200, 214323), (127795200, 129761280, 824677), (129761280, 130547712, 3915481), (130547712, 130940928, 3915481), (130940928, 131072000, 3915481)]⟩
private theorem h92_hdr : checkLeafHeader p92 = true := by decide
private theorem h92_c0 : checkCells p92 (-131072000) [((-126922752), true), ((-122773504), false), ((-114475008), false), ((-97878016), false), ((-64684032), false), (1703936, false), (2129920, false), (57425920, false), (85073920, false), (98897920, false), (105809920, false), (109265920, false)] 109265920 = true := by decide
private theorem h92_c1 : checkCells p92 109265920 [(110993920, false), (112721920, true), (115998720, false), (117637120, false), (118456320, false), (118865920, true), (119275520, true), (119603200, true), (119930880, true), (120586240, true), (121241600, true), (121896960, true)] 121896960 = true := by decide
private theorem h92_c2 : checkCells p92 121896960 [(122552320, true), (123207680, true), (123863040, true), (124518400, false), (126156800, true), (126976000, false), (127795200, false), (128778240, false), (128901120, false), (128962560, false), (128977920, false), (128993280, true)] 128993280 = true := by decide
private theorem h92_c3 : checkCells p92 128993280 [(129024000, true), (129269760, false), (129761280, false), (130547712, false), (130940928, false), (131006464, false), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_92 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((1703936 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((2129920 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((1277952 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((1703936 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((770048 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h92_hdr h92_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h92_hdr h92_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h92_hdr h92_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h92_hdr h92_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h92_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (hc3))))

private def p116 : LeafParams :=
  ⟨240123904, 2875392, 2981888, 106496, 212992, 96256, 192512, 342812, 566705, 14622, [(104857600, 112721920, 154476), (112721920, 119275520, 253543), (119275520, 124518400, 382741), (124518400, 127795200, 532567), (127795200, 129761280, 832496), (129761280, 130547712, 1187963), (130547712, 130940928, 1419017), (130940928, 131072000, 1419017)]⟩
private theorem h116_hdr : checkLeafHeader p116 = true := by decide
private theorem h116_c0 : checkCells p116 (-131072000) [((-126886144), true), ((-122700288), false), ((-114328576), false), ((-97585152), false), ((-64098304), false), (2875392, false), (2981888, false), (53919744, false), (79388672, false), (92123136, false), (98490368, false), (101673984, false)] 101673984 = true := by decide
private theorem h116_c1 : checkCells p116 101673984 [(103265792, false), (104061696, false), (104459648, false), (104857600, true), (108789760, false), (109772800, false), (110755840, false), (111738880, true), (112230400, true), (112476160, false), (112721920, false), (113541120, false)] 113541120 = true := by decide
private theorem h116_c2 : checkCells p116 113541120 [(114360320, false), (115998720, false), (116817920, false), (117637120, true), (118456320, true), (118865920, false), (119070720, false), (119275520, false), (119930880, false), (120586240, false), (121896960, false), (122552320, false)] 122552320 = true := by decide
private theorem h116_c3 : checkCells p116 122552320 [(123207680, false), (123863040, true), (124190720, false), (124354560, true), (124518400, true), (124928000, true), (125337600, false), (126156800, false), (126976000, true), (127385600, false), (127590400, false), (127692800, true)] 127692800 = true := by decide
private theorem h116_c4 : checkCells p116 127692800 [(127795200, false), (128286720, true), (128778240, false), (129269760, false), (129515520, false), (129638400, true), (129761280, true), (129957888, false), (130154496, false), (130351104, false), (130449408, true), (130498560, true)] 130498560 = true := by decide
private theorem h116_c5 : checkCells p116 130498560 [(130523136, true), (130547712, true), (130572288, true), (130596864, false), (130646016, false), (130744320, false), (130842624, false), (130891776, false), (130940928, false), (130973696, false), (131006464, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_116 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((2875392 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((2981888 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((106496 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((212992 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((96256 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((192512 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h116_hdr h116_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h116_hdr h116_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h116_hdr h116_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h116_hdr h116_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h116_hdr h116_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h116_hdr h116_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h116_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p152 : LeafParams :=
  ⟨240123904, 3088384, 3101696, 0, 106496, 0, 48128, 343345, 567233, 50, [(104857600, 112721920, 155996), (112721920, 119275520, 259611), (119275520, 124518400, 385146), (124518400, 127795200, 566416), (127795200, 129761280, 822898), (129761280, 130547712, 1329484), (130547712, 130940928, 1499833), (130940928, 131072000, 12645251)]⟩
private theorem h152_hdr : checkLeafHeader p152 = true := by decide
private theorem h152_c0 : checkCells p152 (-131072000) [((-126879488), false), ((-122686976), false), ((-114301952), false), ((-97531904), false), ((-63991808), false), (3088384, false), (3101696, false), (53979648, false), (79418624, false), (92138112, false), (98497856, false), (101677728, false)] 101677728 = true := by decide
private theorem h152_c1 : checkCells p152 101677728 [(103267664, false), (104062632, false), (104460116, false), (104857600, false), (108789760, false), (110755840, false), (111738880, false), (112230400, false), (112721920, false), (114360320, false), (115998720, false), (116817920, false)] 116817920 = true := by decide
private theorem h152_c2 : checkCells p152 116817920 [(117637120, false), (118456320, false), (118865920, false), (119275520, false), (119930880, false), (120586240, false), (121896960, false), (122552320, false), (123207680, false), (123535360, false), (123863040, false), (124190720, false)] 124190720 = true := by decide
private theorem h152_c3 : checkCells p152 124190720 [(124518400, false), (124928000, false), (125337600, false), (126156800, false), (126566400, false), (126976000, false), (127385600, false), (127590400, false), (127795200, true), (128040960, false), (128286720, false), (128778240, false)] 128778240 = true := by decide
private theorem h152_c4 : checkCells p152 128778240 [(129024000, false), (129269760, true), (129392640, true), (129515520, true), (129638400, true), (129699840, false), (129761280, false), (129957888, false), (130154496, false), (130351104, false), (130547712, false), (130744320, false)] 130744320 = true := by decide
private theorem h152_c5 : checkCells p152 130744320 [(130842624, false), (130891776, false), (130916352, true), (130940928, false), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_152 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3088384 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3101696 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((106496 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((48128 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h152_hdr h152_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h152_hdr h152_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h152_hdr h152_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h152_hdr h152_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h152_hdr h152_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h152_hdr h152_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h152_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p216 : LeafParams :=
  ⟨240123904, 2981888, 3088384, 212992, 425984, 0, 192512, 343502, 565824, 298, [(104857600, 112721920, 152657), (112721920, 119275520, 257686), (119275520, 124518400, 365763), (124518400, 127795200, 559837), (127795200, 129761280, 609251), (129761280, 130547712, 845864), (130547712, 130940928, 6372645), (130940928, 131072000, 6372645)]⟩
private theorem h216_hdr : checkLeafHeader p216 = true := by decide
private theorem h216_c0 : checkCells p216 (-131072000) [((-126882816), true), ((-122693632), false), ((-114315264), false), ((-97558528), false), ((-64045056), false), (2981888, false), (3088384, false), (53972992, false), (79415296, false), (92136448, false), (98497024, false), (101677312, false)] 101677312 = true := by decide
private theorem h216_c1 : checkCells p216 101677312 [(103267456, false), (103664992, false), (104062528, false), (104460064, false), (104658832, false), (104857600, false), (108789760, false), (109772800, false), (110755840, false), (111738880, true), (112230400, true), (112476160, false)] 112476160 = true := by decide
private theorem h216_c2 : checkCells p216 112476160 [(112721920, false), (113541120, false), (114360320, false), (115998720, false), (116817920, false), (117637120, true), (118046720, true), (118456320, true), (118865920, true), (119070720, false), (119275520, true), (119603200, false)] 119603200 = true := by decide
private theorem h216_c3 : checkCells p216 119603200 [(119930880, false), (120586240, false), (121896960, false), (122552320, true), (122880000, true), (123207680, true), (123371520, true), (123535360, true), (123699200, true), (123863040, true), (124190720, true), (124272640, false)] 124272640 = true := by decide
private theorem h216_c4 : checkCells p216 124272640 [(124354560, true), (124518400, true), (124928000, false), (125337600, false), (126156800, false), (126976000, false), (127385600, false), (127590400, false), (127692800, true), (127744000, true), (127795200, true), (127856640, true)] 127856640 = true := by decide
private theorem h216_c5 : checkCells p216 127856640 [(127918080, false), (128040960, true), (128286720, true), (128532480, true), (128778240, true), (129024000, false), (129269760, false), (129515520, false), (129761280, false), (130154496, false), (130351104, false), (130354176, false)] 130354176 = true := by decide
private theorem h216_c6 : checkCells p216 130354176 [(130357248, true), (130363392, true), (130375680, false), (130400256, false), (130449408, false), (130547712, false), (130940928, false), (131006464, false), (131039232, false), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_216 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((2981888 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3088384 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((212992 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((425984 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((192512 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h216_hdr h216_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h216_hdr h216_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h216_hdr h216_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h216_hdr h216_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h216_hdr h216_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h216_hdr h216_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc6 := checkCells_cons_sound h216_hdr h216_c6 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h216_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (intervalNeg_trans hc5 (hc6)))))))

private def p224 : LeafParams :=
  ⟨240123904, 3088384, 3194880, 0, 212992, 385024, 577536, 344654, 563416, 17906, [(104857600, 112721920, 151914), (112721920, 119275520, 253292), (119275520, 124518400, 371361), (124518400, 127795200, 546926), (127795200, 129761280, 854638), (129761280, 130547712, 1089773), (130547712, 130940928, 1089773), (130940928, 131072000, 1089773)]⟩
private theorem h224_hdr : checkLeafHeader p224 = true := by decide
private theorem h224_c0 : checkCells p224 (-131072000) [((-128975744), true), ((-126879488), false), ((-122686976), false), ((-114301952), false), ((-97531904), false), ((-63991808), false), (3088384, false), (3194880, false), (54026240, false), (79441920, false), (92149760, false), (98503680, false)] 98503680 = true := by decide
private theorem h224_c1 : checkCells p224 98503680 [(101680640, false), (103269120, false), (104063360, false), (104261920, false), (104460480, true), (104857600, true), (108789760, false), (110755840, false), (111738880, false), (111984640, false), (112107520, false), (112230400, true)] 112230400 = true := by decide
private theorem h224_c2 : checkCells p224 112230400 [(112476160, true), (112721920, true), (113541120, true), (114360320, false), (115998720, false), (117637120, true), (118456320, false), (118661120, false), (118865920, true), (119275520, true), (119930880, true), (120586240, false)] 120586240 = true := by decide
private theorem h224_c3 : checkCells p224 120586240 [(121896960, false), (123207680, false), (123863040, false), (124026880, true), (124190720, true), (124518400, true), (125337600, true), (126156800, false), (126976000, false), (127180800, false), (127283200, true), (127385600, true)] 127385600 = true := by decide
private theorem h224_c4 : checkCells p224 127385600 [(127590400, true), (127795200, false), (128286720, false), (128778240, false), (129024000, false), (129269760, true), (129392640, true), (129515520, true), (129546240, true), (129561600, true), (129576960, true), (129584640, true)] 129584640 = true := by decide
private theorem h224_c5 : checkCells p224 129584640 [(129592320, true), (129600000, true), (129607680, true), (129615360, true), (129623040, true), (129638400, true), (129653760, true), (129669120, true), (129699840, true), (129730560, true), (129761280, true), (129810432, true)] 129810432 = true := by decide
private theorem h224_c6 : checkCells p224 129810432 [(129859584, false), (129957888, false), (130154496, true), (130252800, true), (130351104, true), (130400256, true), (130449408, true), (130473984, true), (130498560, true), (130523136, true), (130535424, true), (130547712, true)] 130547712 = true := by decide
private theorem h224_c7 : checkCells p224 130547712 [(130560000, true), (130572288, true), (130596864, true), (130621440, true), (130646016, false), (130695168, false), (130744320, false), (130842624, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_224 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3088384 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3194880 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((212992 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((385024 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((577536 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h224_hdr h224_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h224_hdr h224_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h224_hdr h224_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h224_hdr h224_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h224_hdr h224_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h224_hdr h224_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc6 := checkCells_cons_sound h224_hdr h224_c6 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc7 := checkCells_cons_sound h224_hdr h224_c7 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h224_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (intervalNeg_trans hc5 (intervalNeg_trans hc6 (hc7))))))))

private def p245 : LeafParams :=
  ⟨240123904, 3194880, 3407872, 425984, 638976, 192512, 385024, 346160, 561000, 502, [(104857600, 112721920, 154247), (112721920, 119275520, 243656), (119275520, 124518400, 375039), (124518400, 127795200, 407768), (127795200, 129761280, 407768), (129761280, 130547712, 3958752), (130547712, 130940928, 3958752), (130940928, 131072000, 3958752)]⟩
private theorem h245_hdr : checkLeafHeader p245 = true := by decide
private theorem h245_c0 : checkCells p245 (-131072000) [((-126876160), true), ((-122680320), false), ((-114288640), false), ((-97505280), false), ((-63938560), false), (3194880, false), (3407872, false), (54132736, false), (79495168, false), (92176384, false), (98516992, false), (101687296, false)] 101687296 = true := by decide
private theorem h245_c1 : checkCells p245 101687296 [(103272448, false), (104065024, false), (104461312, false), (104857600, false), (108789760, false), (110755840, false), (111738880, false), (112230400, false), (112721920, true), (113541120, false), (114360320, false), (115998720, false)] 115998720 = true := by decide
private theorem h245_c2 : checkCells p245 115998720 [(117637120, true), (118456320, false), (118865920, false), (119275520, true), (119930880, false), (120586240, false), (121896960, false), (123207680, false), (123863040, false), (124190720, false), (124354560, false), (124518400, true)] 124518400 = true := by decide
private theorem h245_c3 : checkCells p245 124518400 [(124723200, true), (124928000, false), (125337600, false), (125747200, false), (126156800, false), (126976000, true), (127795200, false), (128778240, false), (129269760, false), (129331200, false), (129361920, false), (129392640, false)] 129392640 = true := by decide
private theorem h245_c4 : checkCells p245 129392640 [(129515520, false), (129761280, false), (130547712, false), (130940928, false), (131006464, false), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_245 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3194880 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3407872 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((425984 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((638976 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((192512 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((385024 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h245_hdr h245_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h245_hdr h245_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h245_hdr h245_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h245_hdr h245_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h245_hdr h245_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h245_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (hc4)))))

private def p252 : LeafParams :=
  ⟨240123904, 2555904, 2981888, 212992, 425984, 770048, 1155072, 343624, 561721, 22948, [(104857600, 112721920, 150779), (112721920, 119275520, 247162), (119275520, 124518400, 363747), (124518400, 127795200, 568508), (127795200, 129761280, 861568), (129761280, 130547712, 861568), (130547712, 130940928, 861568), (130940928, 131072000, 861568)]⟩
private theorem h252_hdr : checkLeafHeader p252 = true := by decide
private theorem h252_c0 : checkCells p252 (-131072000) [((-128984064), true), ((-126896128), false), ((-122720256), false), ((-114368512), false), ((-97665024), false), ((-64258048), false), (2555904, false), (2981888, false), (53919744, false), (79388672, false), (92123136, false), (98490368, false)] 98490368 = true := by decide
private theorem h252_c1 : checkCells p252 98490368 [(101673984, false), (103265792, false), (104061696, true), (104459648, true), (104857600, true), (108789760, false), (110755840, false), (111247360, false), (111738880, true), (112230400, true), (112721920, true), (114360320, true)] 114360320 = true := by decide
private theorem h252_c2 : checkCells p252 114360320 [(115998720, false), (117637120, false), (118046720, false), (118456320, true), (118865920, true), (119275520, true), (120586240, true), (121896960, false), (123207680, false), (123371520, true), (123535360, true), (123863040, true)] 123863040 = true := by decide
private theorem h252_c3 : checkCells p252 123863040 [(124518400, true), (125337600, false), (126156800, false), (126566400, false), (126771200, true), (126976000, true), (127385600, true), (127795200, true), (128286720, false), (128778240, false), (129269760, false), (129515520, false)] 129515520 = true := by decide
private theorem h252_c4 : checkCells p252 129515520 [(129761280, true), (129957888, true), (130154496, true), (130252800, true), (130351104, true), (130400256, true), (130424832, true), (130449408, true), (130473984, true), (130498560, true), (130523136, true), (130547712, true)] 130547712 = true := by decide
private theorem h252_c5 : checkCells p252 130547712 [(130560000, true), (130572288, true), (130596864, true), (130646016, true), (130695168, true), (130744320, false), (130842624, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_252 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((2555904 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((2981888 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((212992 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((425984 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((770048 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((1155072 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h252_hdr h252_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h252_hdr h252_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h252_hdr h252_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h252_hdr h252_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h252_hdr h252_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h252_hdr h252_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h252_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p256 : LeafParams :=
  ⟨240123904, 2981888, 3407872, 212992, 425984, 770048, 1155072, 345946, 559307, 22967, [(104857600, 112721920, 150968), (112721920, 119275520, 247441), (119275520, 124518400, 364115), (124518400, 127795200, 569035), (127795200, 129761280, 862328), (129761280, 130547712, 862328), (130547712, 130940928, 862328), (130940928, 131072000, 862328)]⟩
private theorem h256_hdr : checkLeafHeader p256 = true := by decide
private theorem h256_c0 : checkCells p256 (-131072000) [((-126882816), true), ((-122693632), false), ((-114315264), false), ((-97558528), false), ((-64045056), false), (2981888, false), (3407872, false), (54132736, false), (79495168, false), (92176384, false), (98516992, false), (101687296, false)] 101687296 = true := by decide
private theorem h256_c1 : checkCells p256 101687296 [(103272448, false), (104065024, true), (104857600, true), (108789760, false), (110755840, false), (111738880, true), (112230400, true), (112721920, true), (114360320, true), (115998720, false), (117637120, false), (118046720, false)] 118046720 = true := by decide
private theorem h256_c2 : checkCells p256 118046720 [(118456320, true), (118865920, true), (119275520, false), (120586240, true), (121896960, false), (123207680, false), (123535360, true), (123863040, true), (124518400, true), (125337600, false), (126156800, false), (126566400, false)] 126566400 = true := by decide
private theorem h256_c3 : checkCells p256 126566400 [(126976000, true), (127385600, true), (127795200, true), (128286720, false), (128778240, false), (129269760, false), (129515520, false), (129761280, true), (129957888, true), (130154496, true), (130351104, true), (130449408, true)] 130449408 = true := by decide
private theorem h256_c4 : checkCells p256 130449408 [(130498560, true), (130547712, true), (130572288, true), (130596864, true), (130646016, true), (130744320, true), (130842624, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_256 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((2981888 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3407872 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((212992 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((425984 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((770048 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((1155072 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h256_hdr h256_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h256_hdr h256_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h256_hdr h256_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h256_hdr h256_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h256_hdr h256_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h256_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (hc4)))))

private def p268 : LeafParams :=
  ⟨240123904, 2555904, 2981888, 1277952, 1703936, 0, 770048, 344641, 559131, 0, [(104857600, 112721920, 144848), (112721920, 119275520, 244722), (119275520, 124518400, 276257), (124518400, 127795200, 276257), (127795200, 129761280, 919006), (129761280, 130547712, 4355898), (130547712, 130940928, 4355898), (130940928, 131072000, 4355898)]⟩
private theorem h268_hdr : checkLeafHeader p268 = true := by decide
private theorem h268_c0 : checkCells p268 (-131072000) [((-128984064), true), ((-126896128), false), ((-122720256), false), ((-114368512), false), ((-97665024), false), ((-64258048), false), (2555904, false), (2981888, false), (53919744, false), (79388672, false), (92123136, false), (98490368, false)] 98490368 = true := by decide
private theorem h268_c1 : checkCells p268 98490368 [(101673984, false), (103265792, false), (104061696, false), (104459648, true), (104857600, true), (108789760, true), (110755840, false), (111738880, false), (111861760, false), (111984640, true), (112230400, true), (112721920, true)] 112721920 = true := by decide
private theorem h268_c2 : checkCells p268 112721920 [(114360320, true), (115998720, false), (117637120, true), (118456320, true), (118661120, true), (118865920, true), (118968320, true), (119070720, true), (119173120, true), (119224320, true), (119275520, true), (119357440, true)] 119357440 = true := by decide
private theorem h268_c3 : checkCells p268 119357440 [(119439360, true), (119603200, true), (119930880, true), (120258560, true), (120586240, true), (120913920, true), (121241600, true), (121569280, true), (121896960, true), (122552320, true), (123207680, true), (123863040, true)] 123863040 = true := by decide
private theorem h268_c4 : checkCells p268 123863040 [(124518400, false), (126156800, true), (126976000, false), (127795200, false), (128778240, false), (128901120, false), (128962560, false), (128977920, false), (128985600, false), (128989440, false), (128993280, true), (129024000, true)] 129024000 = true := by decide
private theorem h268_c5 : checkCells p268 129024000 [(129269760, true), (129761280, false), (130547712, false), (130940928, false), (131006464, false), (131039232, false), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_268 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((2555904 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((2981888 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((1277952 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((1703936 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((770048 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h268_hdr h268_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h268_hdr h268_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h268_hdr h268_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h268_hdr h268_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h268_hdr h268_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h268_hdr h268_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h268_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p285 : LeafParams :=
  ⟨240123904, 2555904, 2981888, 0, 425984, 1925120, 2310144, 347808, 552669, 28978, [(104857600, 112721920, 150755), (112721920, 119275520, 254983), (119275520, 124518400, 402989), (124518400, 127795200, 593636), (127795200, 129761280, 711606), (129761280, 130547712, 711606), (130547712, 130940928, 711606), (130940928, 131072000, 711606)]⟩
private theorem h285_hdr : checkLeafHeader p285 = true := by decide
private theorem h285_c0 : checkCells p285 (-131072000) [((-122720256), true), ((-114368512), false), ((-97665024), false), ((-64258048), false), (2555904, false), (2981888, false), (53919744, false), (79388672, false), (92123136, false), (98490368, false), (101673984, false), (104857600, true)] 104857600 = true := by decide
private theorem h285_c1 : checkCells p285 104857600 [(108789760, false), (110755840, true), (112721920, true), (115998720, true), (117637120, true), (119275520, true), (121896960, false), (123207680, true), (124518400, true), (125337600, false), (126156800, false), (126976000, true)] 126976000 = true := by decide
private theorem h285_c2 : checkCells p285 126976000 [(127385600, false), (127795200, true), (128286720, true), (128778240, false), (129269760, true), (129515520, false), (129761280, true), (129957888, true), (130154496, false), (130547712, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_285 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((2555904 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((2981888 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((425984 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((1925120 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((2310144 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h285_hdr h285_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h285_hdr h285_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h285_hdr h285_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h285_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (hc2)))

private def p317 : LeafParams :=
  ⟨240123904, 2555904, 3407872, 851968, 1703936, 3080192, 4620288, 359321, 527976, 47213, [(104857600, 112721920, 174186), (112721920, 119275520, 286895), (119275520, 124518400, 406089), (124518400, 127795200, 488993), (127795200, 129761280, 488993), (129761280, 130547712, 488993), (130547712, 130940928, 488993), (130940928, 131072000, 488993)]⟩
private theorem h317_hdr : checkLeafHeader p317 = true := by decide
private theorem h317_c0 : checkCells p317 (-131072000) [((-122720256), true), ((-114368512), false), ((-97665024), false), ((-64258048), false), (2555904, false), (3407872, false), (54132736, false), (79495168, false), (92176384, false), (98516992, false), (101687296, true), (104857600, true)] 104857600 = true := by decide
private theorem h317_c1 : checkCells p317 104857600 [(106823680, false), (108789760, true), (112721920, true), (114360320, false), (115998720, true), (119275520, true), (119603200, false), (119930880, true), (120586240, true), (121896960, true), (123207680, true), (124518400, true)] 124518400 = true := by decide
private theorem h317_c2 : checkCells p317 124518400 [(126156800, true), (126976000, false), (127795200, true), (128286720, true), (128778240, true), (129269760, true), (129761280, true), (130154496, true), (130547712, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_317 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((2555904 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3407872 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((851968 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((1703936 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((3080192 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((4620288 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h317_hdr h317_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h317_hdr h317_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h317_hdr h317_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h317_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (hc2)))

private def p334 : LeafParams :=
  ⟨240123904, 1703936, 3407872, 5111808, 6815744, 3080192, 6160384, 362087, 504472, 88362, [(91750400, 104857600, 10180), (104857600, 112721920, 164867), (112721920, 119275520, 221887), (119275520, 124518400, 256391), (124518400, 127795200, 256391), (127795200, 129761280, 256391), (129761280, 130547712, 256391), (130547712, 130940928, 256391), (130940928, 131072000, 256391)]⟩
private theorem h334_hdr : checkLeafHeader p334 = true := by decide
private theorem h334_c0 : checkCells p334 (-131072000) [((-114475008), true), ((-97878016), false), ((-64684032), false), (1703936, false), (3407872, false), (47579136, false), (69664768, false), (91750400, false), (98304000, false), (101580800, true), (104857600, true), (105840640, true)] 105840640 = true := by decide
private theorem h334_c1 : checkCells p334 105840640 [(106823680, true), (108789760, true), (112721920, true), (114360320, true), (115998720, true), (117637120, true), (119275520, true), (121896960, true), (123207680, true), (124518400, true), (126156800, true), (127795200, true)] 127795200 = true := by decide
private theorem h334_c2 : checkCells p334 127795200 [(128778240, true), (129761280, true), (130547712, true), (130940928, true), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_334 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((1703936 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3407872 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((5111808 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((6815744 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((3080192 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((6160384 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h334_hdr h334_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h334_hdr h334_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h334_hdr h334_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h334_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (hc2)))

private def p369 : LeafParams :=
  ⟨240123904, 3727360, 3833856, 0, 212992, 192512, 385024, 348105, 560449, 17721, [(104857600, 112721920, 153335), (112721920, 119275520, 253323), (119275520, 124518400, 376145), (124518400, 127795200, 539597), (127795200, 129761280, 838553), (129761280, 130547712, 1074417), (130547712, 130940928, 1074417), (130940928, 131072000, 1074417)]⟩
private theorem h369_hdr : checkLeafHeader p369 = true := by decide
private theorem h369_c0 : checkCells p369 (-131072000) [((-128965760), true), ((-126859520), false), ((-122647040), false), ((-114222080), false), ((-97372160), false), ((-63672320), false), (3727360, false), (3833856, false), (54345728, false), (79601664, false), (92229632, false), (98543616, false)] 98543616 = true := by decide
private theorem h369_c1 : checkCells p369 98543616 [(101700608, false), (103279104, false), (104068352, false), (104462976, false), (104660288, true), (104857600, true), (108789760, true), (110755840, true), (111738880, true), (112230400, true), (112291840, false), (112353280, true)] 112353280 = true := by decide
private theorem h369_c2 : checkCells p369 112353280 [(112476160, true), (112721920, true), (113541120, true), (114360320, false), (115998720, false), (116817920, false), (117637120, true), (118456320, true), (118865920, false), (118968320, true), (119070720, true), (119275520, true)] 119275520 = true := by decide
private theorem h369_c3 : checkCells p369 119275520 [(119930880, true), (120586240, false), (121896960, false), (123207680, true), (123863040, false), (124026880, false), (124108800, false), (124190720, true), (124354560, true), (124518400, true), (124928000, true), (125337600, false)] 125337600 = true := by decide
private theorem h369_c4 : checkCells p369 125337600 [(126156800, false), (126976000, false), (127385600, false), (127488000, true), (127590400, true), (127795200, true), (128286720, true), (128778240, false), (129269760, false), (129392640, true), (129515520, true), (129576960, true)] 129576960 = true := by decide
private theorem h369_c5 : checkCells p369 129576960 [(129607680, true), (129623040, true), (129638400, true), (129669120, true), (129699840, true), (129730560, true), (129761280, true), (129810432, true), (129859584, false), (129957888, false), (130154496, true), (130252800, true)] 130252800 = true := by decide
private theorem h369_c6 : checkCells p369 130252800 [(130351104, true), (130400256, true), (130449408, true), (130473984, true), (130498560, true), (130523136, true), (130535424, true), (130547712, true), (130553856, true), (130560000, true), (130572288, true), (130584576, true)] 130584576 = true := by decide
private theorem h369_c7 : checkCells p369 130584576 [(130596864, true), (130621440, true), (130646016, false), (130695168, false), (130744320, false), (130842624, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_369 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3727360 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3833856 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((212992 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((192512 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((385024 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h369_hdr h369_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h369_hdr h369_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h369_hdr h369_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h369_hdr h369_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h369_hdr h369_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h369_hdr h369_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc6 := checkCells_cons_sound h369_hdr h369_c6 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc7 := checkCells_cons_sound h369_hdr h369_c7 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h369_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (intervalNeg_trans hc5 (intervalNeg_trans hc6 (hc7))))))))

private def p387 : LeafParams :=
  ⟨240123904, 3620864, 3833856, 638976, 851968, 385024, 770048, 349206, 555735, 28910, [(104857600, 112721920, 149452), (112721920, 119275520, 246044), (119275520, 124518400, 359044), (124518400, 127795200, 510845), (127795200, 129761280, 685718), (129761280, 130547712, 746049), (130547712, 130940928, 746049), (130940928, 131072000, 746049)]⟩
private theorem h387_hdr : checkLeafHeader p387 = true := by decide
private theorem h387_c0 : checkCells p387 (-131072000) [((-126862848), true), ((-122653696), false), ((-114235392), false), ((-97398784), false), ((-63725568), false), (3620864, false), (3833856, false), (54345728, false), (79601664, false), (92229632, false), (98543616, false), (101700608, false)] 101700608 = true := by decide
private theorem h387_c1 : checkCells p387 101700608 [(103279104, false), (104857600, true), (108789760, false), (110755840, false), (111738880, false), (112721920, true), (114360320, true), (115998720, false), (117637120, false), (118456320, false), (119275520, true), (120586240, true)] 120586240 = true := by decide
private theorem h387_c2 : checkCells p387 120586240 [(121896960, false), (123207680, false), (123863040, true), (124518400, true), (125337600, true), (126156800, false), (126976000, false), (127385600, true), (127795200, true), (128286720, true), (128778240, false), (129269760, true)] 129269760 = true := by decide
private theorem h387_c3 : checkCells p387 129269760 [(129515520, true), (129638400, true), (129761280, true), (129859584, true), (129957888, false), (130154496, true), (130351104, true), (130547712, true), (130646016, true), (130744320, false), (130940928, true), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_387 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3620864 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3833856 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((638976 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((851968 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((385024 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((770048 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h387_hdr h387_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h387_hdr h387_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h387_hdr h387_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h387_hdr h387_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h387_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (hc3))))

private def p428 : LeafParams :=
  ⟨240123904, 3833856, 4259840, 1277952, 1703936, 770048, 1540096, 353986, 545065, 41542, [(104857600, 112721920, 146120), (112721920, 119275520, 240024), (119275520, 124518400, 347753), (124518400, 127795200, 463064), (127795200, 129761280, 526067), (129761280, 130547712, 526067), (130547712, 130940928, 526067), (130940928, 131072000, 526067)]⟩
private theorem h428_hdr : checkLeafHeader p428 = true := by decide
private theorem h428_c0 : checkCells p428 (-131072000) [((-122640384), true), ((-114208768), false), ((-97345536), false), ((-63619072), false), (3833856, false), (4259840, false), (54558720, false), (79708160, false), (92282880, false), (98570240, false), (101713920, false), (104857600, true)] 104857600 = true := by decide
private theorem h428_c1 : checkCells p428 104857600 [(108789760, false), (110755840, false), (112721920, true), (114360320, true), (115998720, false), (117637120, false), (118456320, true), (119275520, true), (120586240, true), (121896960, false), (123207680, true), (123863040, true)] 123863040 = true := by decide
private theorem h428_c2 : checkCells p428 123863040 [(124518400, true), (125337600, true), (126156800, false), (126976000, true), (127385600, true), (127795200, true), (128040960, true), (128286720, true), (128778240, true), (129269760, true), (129761280, true), (129957888, true)] 129957888 = true := by decide
private theorem h428_c3 : checkCells p428 129957888 [(130154496, true), (130547712, true), (130744320, true), (130940928, false), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_428 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3833856 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((4259840 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((1277952 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((1703936 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((770048 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((1540096 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h428_hdr h428_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h428_hdr h428_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h428_hdr h428_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h428_hdr h428_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h428_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (hc3))))

private def p435 : LeafParams :=
  ⟨240123904, 4552704, 4579328, 0, 212992, 0, 192512, 352017, 557152, 10617, [(104857600, 112721920, 152937), (112721920, 119275520, 258482), (119275520, 124518400, 367189), (124518400, 127795200, 565413), (127795200, 129761280, 691823), (129761280, 130547712, 997833), (130547712, 130940928, 3231587), (130940928, 131072000, 3231587)]⟩
private theorem h435_hdr : checkLeafHeader p435 = true := by decide
private theorem h435_c0 : checkCells p435 (-131072000) [((-126833728), false), ((-122595456), false), ((-114118912), false), ((-97165824), false), ((-63259648), false), (4552704, false), (4579328, false), (54718464, false), (79788032, false), (92322816, false), (98590208, false), (101723904, false)] 101723904 = true := by decide
private theorem h435_c1 : checkCells p435 101723904 [(103290752, false), (104074176, true), (104465888, false), (104857600, true), (108789760, false), (109772800, false), (110755840, true), (111738880, true), (112230400, true), (112476160, false), (112721920, true), (113541120, false)] 113541120 = true := by decide
private theorem h435_c2 : checkCells p435 113541120 [(114360320, false), (115998720, false), (116817920, false), (117637120, true), (118046720, true), (118456320, true), (118865920, true), (119070720, true), (119275520, true), (119930880, true), (120586240, false), (121896960, true)] 121896960 = true := by decide
private theorem h435_c3 : checkCells p435 121896960 [(122552320, true), (122880000, true), (123207680, true), (123535360, true), (123863040, true), (124190720, true), (124272640, false), (124354560, true), (124518400, true), (124928000, true), (125337600, false), (126156800, false)] 126156800 = true := by decide
private theorem h435_c4 : checkCells p435 126156800 [(126976000, false), (127385600, false), (127590400, false), (127692800, true), (127795200, true), (127918080, true), (128040960, false), (128286720, false), (128778240, true), (129024000, true), (129269760, true), (129515520, true)] 129515520 = true := by decide
private theorem h435_c5 : checkCells p435 129515520 [(129576960, true), (129638400, true), (129761280, false), (129957888, false), (130154496, false), (130351104, false), (130400256, true), (130449408, false), (130547712, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_435 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((4552704 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((4579328 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((212992 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((192512 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h435_hdr h435_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h435_hdr h435_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h435_hdr h435_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h435_hdr h435_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h435_hdr h435_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h435_hdr h435_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h435_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p442 : LeafParams :=
  ⟨240123904, 4659200, 4685824, 0, 212992, 0, 96256, 351596, 558423, 102, [(104857600, 112721920, 153590), (112721920, 119275520, 259644), (119275520, 124518400, 378554), (124518400, 127795200, 551798), (127795200, 129761280, 799496), (129761280, 130547712, 800057), (130547712, 130940928, 3283711), (130940928, 131072000, 12100050)]⟩
private theorem h442_hdr : checkLeafHeader p442 = true := by decide
private theorem h442_c0 : checkCells p442 (-131072000) [((-122588800), true), ((-114105600), false), ((-97139200), false), ((-63206400), false), (4659200, false), (4685824, false), (54771712, false), (79814656, false), (92336128, false), (98596864, false), (101727232, false), (103292416, false)] 103292416 = true := by decide
private theorem h442_c1 : checkCells p442 103292416 [(104857600, false), (108789760, false), (110755840, false), (111738880, false), (112721920, false), (114360320, false), (115998720, false), (117637120, false), (118456320, false), (118865920, false), (119275520, false), (119930880, false)] 119930880 = true := by decide
private theorem h442_c2 : checkCells p442 119930880 [(120586240, false), (121896960, false), (122552320, false), (123207680, false), (123863040, true), (124190720, false), (124354560, false), (124518400, false), (124928000, false), (125337600, false), (126156800, false), (126976000, false)] 126976000 = true := by decide
private theorem h442_c3 : checkCells p442 126976000 [(127385600, false), (127590400, false), (127795200, false), (128286720, true), (128778240, false), (129269760, false), (129515520, false), (129638400, false), (129761280, false), (129957888, true), (130154496, false), (130351104, false)] 130351104 = true := by decide
private theorem h442_c4 : checkCells p442 130351104 [(130547712, false), (130744320, false), (130940928, false), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_442 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((4659200 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((4685824 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((212992 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((96256 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h442_hdr h442_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h442_hdr h442_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h442_hdr h442_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h442_hdr h442_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h442_hdr h442_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h442_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (hc4)))))

private def p444 : LeafParams :=
  ⟨240123904, 4472832, 4685824, 0, 212992, 192512, 385024, 359978, 544937, 17965, [(104857600, 112721920, 195343), (112721920, 119275520, 254368), (119275520, 124518400, 382836), (124518400, 127795200, 549592), (127795200, 129761280, 847273), (129761280, 130547712, 1091949), (130547712, 130940928, 1091949), (130940928, 131072000, 1091949)]⟩
private theorem h444_hdr : checkLeafHeader p444 = true := by decide
private theorem h444_c0 : checkCells p444 (-131072000) [((-126836224), true), ((-122600448), false), ((-114128896), false), ((-97185792), false), ((-63299584), false), (4472832, false), (4685824, false), (54771712, false), (79814656, false), (92336128, false), (98596864, false), (101727232, false)] 101727232 = true := by decide
private theorem h444_c1 : checkCells p444 101727232 [(102509824, false), (103292416, true), (104075008, true), (104466304, false), (104857600, true), (108789760, false), (110755840, false), (112721920, false), (114360320, false), (115998720, false), (117637120, true), (118456320, false)] 118456320 = true := by decide
private theorem h444_c2 : checkCells p444 118456320 [(118865920, false), (119275520, true), (119930880, false), (120586240, false), (121896960, false), (123207680, false), (123863040, false), (124190720, true), (124518400, true), (124928000, false), (125337600, false), (126156800, false)] 126156800 = true := by decide
private theorem h444_c3 : checkCells p444 126156800 [(126976000, false), (127385600, false), (127590400, true), (127795200, false), (128286720, false), (128778240, false), (129269760, false), (129515520, true), (129638400, true), (129699840, true), (129761280, true), (129859584, true)] 129859584 = true := by decide
private theorem h444_c4 : checkCells p444 129859584 [(129957888, false), (130154496, false), (130351104, true), (130449408, false), (130498560, false), (130547712, true), (130596864, true), (130646016, false), (130744320, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_444 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((4472832 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((4685824 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((212992 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((192512 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((385024 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h444_hdr h444_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h444_hdr h444_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h444_hdr h444_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h444_hdr h444_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h444_hdr h444_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h444_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (hc4)))))

private def p500 : LeafParams :=
  ⟨240123904, 3407872, 3833856, 0, 425984, 1540096, 2310144, 353073, 547279, 29008, [(104857600, 112721920, 151017), (112721920, 119275520, 255380), (119275520, 124518400, 403523), (124518400, 127795200, 594345), (127795200, 129761280, 712427), (129761280, 130547712, 712427), (130547712, 130940928, 712427), (130940928, 131072000, 712427)]⟩
private theorem h500_hdr : checkLeafHeader p500 = true := by decide
private theorem h500_c0 : checkCells p500 (-131072000) [((-126869504), true), ((-122667008), false), ((-114262016), false), ((-97452032), false), ((-63832064), false), (3407872, false), (3833856, false), (54345728, false), (79601664, false), (92229632, false), (98543616, false), (101700608, false)] 101700608 = true := by decide
private theorem h500_c1 : checkCells p500 101700608 [(102489856, false), (103279104, true), (104068352, true), (104857600, true), (108789760, true), (110755840, true), (111738880, true), (112721920, true), (115998720, true), (116817920, false), (117637120, true), (118456320, true)] 118456320 = true := by decide
private theorem h500_c2 : checkCells p500 118456320 [(119275520, false), (121896960, true), (122552320, true), (123207680, true), (123863040, true), (124518400, true), (125337600, false), (126156800, true), (126976000, true), (127385600, true), (127590400, true), (127795200, true)] 127795200 = true := by decide
private theorem h500_c3 : checkCells p500 127795200 [(128040960, true), (128286720, true), (128778240, true), (129269760, true), (129515520, true), (129638400, true), (129761280, true), (129859584, true), (129957888, true), (130154496, true), (130351104, false), (130547712, false)] 130547712 = true := by decide
private theorem h500_c4 : checkCells p500 130547712 [(130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_500 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3407872 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3833856 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((425984 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((1540096 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((2310144 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h500_hdr h500_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h500_hdr h500_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h500_hdr h500_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h500_hdr h500_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h500_hdr h500_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h500_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (hc4)))))

private def p520 : LeafParams :=
  ⟨240123904, 5111808, 5324800, 0, 212992, 0, 385024, 409626, 473284, 19263, [(91750400, 104857600, 105618), (104857600, 112721920, 239155), (112721920, 119275520, 304448), (119275520, 124518400, 429099), (124518400, 127795200, 601434), (127795200, 129761280, 916051), (129761280, 130547712, 1175304), (130547712, 130940928, 1175304), (130940928, 131072000, 1175304)]⟩
private theorem h520_hdr : checkLeafHeader p520 = true := by decide
private theorem h520_c0 : checkCells p520 (-131072000) [((-126816256), true), ((-122560512), false), ((-114049024), false), ((-97026048), false), ((-62980096), false), (5111808, false), (5324800, false), (48537600, false), (70144000, false), (80947200, false), (91750400, false), (98304000, false)] 98304000 = true := by decide
private theorem h520_c1 : checkCells p520 98304000 [(101580800, true), (103219200, true), (104038400, true), (104448000, true), (104857600, true), (106823680, true), (108789760, false), (110755840, false), (111738880, false), (112721920, false), (114360320, true), (115998720, false)] 115998720 = true := by decide
private theorem h520_c2 : checkCells p520 115998720 [(117637120, true), (118456320, true), (118865920, false), (119275520, true), (119930880, true), (120586240, false), (121896960, false), (123207680, true), (123863040, false), (124190720, true), (124518400, true), (124928000, true)] 124928000 = true := by decide
private theorem h520_c3 : checkCells p520 124928000 [(125337600, false), (126156800, false), (126976000, false), (127385600, false), (127590400, true), (127795200, true), (128286720, true), (128778240, false), (129269760, false), (129515520, true), (129638400, true), (129699840, true)] 129699840 = true := by decide
private theorem h520_c4 : checkCells p520 129699840 [(129761280, true), (129859584, true), (129957888, false), (130154496, true), (130351104, true), (130449408, true), (130498560, true), (130547712, true), (130596864, true), (130646016, true), (130695168, false), (130744320, false)] 130744320 = true := by decide
private theorem h520_c5 : checkCells p520 130744320 [(130842624, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_520 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((5111808 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((5324800 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((212992 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((385024 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h520_hdr h520_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h520_hdr h520_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h520_hdr h520_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h520_hdr h520_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h520_hdr h520_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h520_hdr h520_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h520_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p548 : LeafParams :=
  ⟨240123904, 3407872, 5111808, 0, 1703936, 4620288, 6160384, 370736, 509108, 55183, [(91750400, 104857600, 17397), (104857600, 112721920, 209657), (112721920, 119275520, 310178), (119275520, 124518400, 390497), (124518400, 127795200, 390497), (127795200, 129761280, 390497), (129761280, 130547712, 390497), (130547712, 130940928, 390497), (130940928, 131072000, 390497)]⟩
private theorem h548_hdr : checkLeafHeader p548 = true := by decide
private theorem h548_c0 : checkCells p548 (-131072000) [((-114262016), true), ((-97452032), false), ((-63832064), false), (3407872, false), (5111808, false), (48431104, false), (70090752, false), (91750400, false), (98304000, false), (104857600, true), (105840640, false), (106823680, true)] 106823680 = true := by decide
private theorem h548_c1 : checkCells p548 106823680 [(108789760, true), (112721920, true), (114360320, true), (115998720, false), (119275520, true), (121896960, true), (124518400, true), (126156800, true), (127795200, true), (128286720, false), (128778240, false), (129761280, false)] 129761280 = true := by decide
private theorem h548_c2 : checkCells p548 129761280 [(130547712, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_548 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3407872 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((5111808 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((1703936 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((4620288 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((6160384 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h548_hdr h548_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h548_hdr h548_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h548_hdr h548_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h548_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (hc2)))

private def p595 : LeafParams :=
  ⟨240123904, 0, 13631488, 13631488, 27262976, 0, 6160384, 399089, 429861, 0, [(112721920, 119275520, 550261), (119275520, 124518400, 1594862), (124518400, 127795200, 1594862), (127795200, 129761280, 1594862), (129761280, 130547712, 1594862), (130547712, 130940928, 1594862), (130940928, 131072000, 1594862)]⟩
private theorem h595_hdr : checkLeafHeader p595 = true := by decide
private theorem h595_c0 : checkCells p595 (-131072000) [((-98304000), true), ((-65536000), true), ((-32768000), false), (0, false), (13631488, false), (63176704, false), (87949312, false), (100335616, false), (106528768, false), (112721920, false), (112926720, false), (113131520, true)] 113131520 = true := by decide
private theorem h595_c1 : checkCells p595 113131520 [(113541120, true), (114360320, false), (115998720, false), (119275520, false), (124518400, false), (127795200, false), (129761280, false), (130547712, false), (130940928, false), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_595 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((13631488 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((13631488 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((27262976 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((6160384 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h595_hdr h595_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h595_hdr h595_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h595_hdr hbR (intervalNeg_trans hc0 (hc1))

private def p625 : LeafParams :=
  ⟨240123904, 68157440, 81788928, 27262976, 34078720, 0, 6160384, 674628, 145904, 0, [(112721920, 119275520, 1264890), (119275520, 124518400, 1291367), (124518400, 127795200, 1291367), (127795200, 129761280, 1291367), (129761280, 130547712, 1291367), (130547712, 130940928, 1291367), (130940928, 131072000, 1291367)]⟩
private theorem h625_hdr : checkLeafHeader p625 = true := by decide
private theorem h625_c0 : checkCells p625 (-131072000) [((-81264640), false), ((-31457280), false), (68157440, true), (81788928, false), (97255424, false), (104988672, false), (112721920, true), (119275520, false), (124518400, false), (127795200, false), (129761280, false), (130547712, false)] 130547712 = true := by decide
private theorem h625_c1 : checkCells p625 130547712 [(130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_625 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((68157440 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((81788928 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((27262976 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((34078720 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((6160384 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h625_hdr h625_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h625_hdr h625_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h625_hdr hbR (intervalNeg_trans hc0 (hc1))

end Erdos1038.Stage2Cert21
