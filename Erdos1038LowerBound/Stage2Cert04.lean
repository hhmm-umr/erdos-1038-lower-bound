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
# Stage 2 Pure-Kernel Leaf Certificates — Shard 04

Verifies 26 Stage-2 leaves (1399 adaptive `t`-cells) using pure-kernel `by decide`.
-/

@[expose] public section

open scoped Real
open Polynomial Erdos1038.Canonical Erdos1038.CellEval

namespace Erdos1038.Stage2Cert04

private def p18 : LeafParams :=
  ⟨240123904, 1277952, 1703936, 425984, 851968, 770048, 1540096, 280751, 644440, 27289, [(112721920, 119275520, 164315), (119275520, 124518400, 297374), (124518400, 127795200, 466302), (127795200, 129761280, 630073), (129761280, 130547712, 630073), (130547712, 130940928, 630073), (130940928, 131072000, 630073)]⟩
private theorem h18_hdr : checkLeafHeader p18 = true := by decide
private theorem h18_c0 : checkCells p18 (-131072000) [((-126936064), true), ((-122800128), false), ((-114528256), false), ((-97984512), false), ((-64897024), false), (1277952, false), (1703936, false), (57212928, false), (84967424, false), (98844672, false), (105783296, false), (109252608, false)] 109252608 = true := by decide
private theorem h18_c1 : checkCells p18 109252608 [(110987264, false), (111854592, true), (112288256, true), (112721920, true), (115998720, false), (117637120, false), (118456320, true), (119275520, true), (120586240, false), (121896960, false), (122552320, false), (122880000, false)] 122880000 = true := by decide
private theorem h18_c2 : checkCells p18 122880000 [(123207680, true), (123863040, true), (124518400, true), (125337600, false), (126156800, false), (126566400, true), (126976000, true), (127180800, true), (127385600, true), (127590400, true), (127795200, true), (128286720, true)] 128286720 = true := by decide
private theorem h18_c3 : checkCells p18 128286720 [(128778240, false), (129269760, true), (129515520, true), (129761280, true), (129859584, true), (129957888, true), (130056192, true), (130154496, true), (130252800, true), (130351104, true), (130400256, true), (130449408, true)] 130449408 = true := by decide
private theorem h18_c4 : checkCells p18 130449408 [(130498560, true), (130547712, true), (130596864, true), (130646016, true), (130744320, true), (130842624, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_18 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((1277952 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((1703936 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((425984 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((851968 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((770048 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((1540096 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h18_hdr h18_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h18_hdr h18_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h18_hdr h18_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h18_hdr h18_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h18_hdr h18_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h18_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (hc4)))))

private def p31 : LeafParams :=
  ⟨240123904, 1277952, 1703936, 425984, 851968, 1540096, 2310144, 284602, 637334, 29249, [(112721920, 119275520, 171768), (119275520, 124518400, 318650), (124518400, 127795200, 489017), (127795200, 129761280, 610200), (129761280, 130547712, 610200), (130547712, 130940928, 610200), (130940928, 131072000, 610200)]⟩
private theorem h31_hdr : checkLeafHeader p31 = true := by decide
private theorem h31_c0 : checkCells p31 (-131072000) [((-122800128), true), ((-114528256), false), ((-97984512), false), ((-64897024), false), (1277952, false), (1703936, false), (57212928, false), (84967424, false), (98844672, false), (105783296, false), (109252608, false), (112721920, true)] 112721920 = true := by decide
private theorem h31_c1 : checkCells p31 112721920 [(115998720, false), (117637120, true), (119275520, true), (121896960, false), (123207680, true), (124518400, true), (125337600, false), (126156800, true), (126976000, true), (127385600, true), (127795200, true), (128286720, true)] 128286720 = true := by decide
private theorem h31_c2 : checkCells p31 128286720 [(128778240, false), (129269760, false), (129761280, true), (129957888, true), (130154496, false), (130351104, false), (130547712, false), (130744320, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_31 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((1277952 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((1703936 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((425984 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((851968 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((1540096 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((2310144 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h31_hdr h31_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h31_hdr h31_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h31_hdr h31_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h31_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (hc2)))

private def p52 : LeafParams :=
  ⟨240123904, 1703936, 1916928, 0, 425984, 385024, 770048, 278444, 650980, 22558, [(112721920, 119275520, 164917), (119275520, 124518400, 295056), (124518400, 127795200, 462732), (127795200, 129761280, 656050), (129761280, 130547712, 656050), (130547712, 130940928, 656050), (130940928, 131072000, 656050)]⟩
private theorem h52_hdr : checkLeafHeader p52 = true := by decide
private theorem h52_c0 : checkCells p52 (-131072000) [((-130034688), true), ((-128997376), false), ((-126922752), false), ((-122773504), false), ((-114475008), false), ((-97878016), false), ((-64684032), false), (1703936, false), (1916928, false), (57319424, false), (85020672, false), (98871296, false)] 98871296 = true := by decide
private theorem h52_c1 : checkCells p52 98871296 [(105796608, false), (109259264, false), (110990592, false), (111856256, false), (111910360, false), (111964464, true), (112072672, true), (112289088, true), (112721920, true), (115998720, true), (117637120, false), (118456320, false)] 118456320 = true := by decide
private theorem h52_c2 : checkCells p52 118456320 [(118481920, false), (118494720, false), (118507520, true), (118558720, true), (118661120, true), (118865920, true), (119275520, true), (120586240, true), (121896960, false), (123207680, false), (123535360, false), (123699200, false)] 123699200 = true := by decide
private theorem h52_c3 : checkCells p52 123699200 [(123740160, false), (123781120, true), (123863040, true), (124026880, true), (124190720, true), (124518400, true), (125337600, true), (126156800, false), (126976000, false), (127027200, true), (127078400, true), (127129600, true)] 127129600 = true := by decide
private theorem h52_c4 : checkCells p52 127129600 [(127180800, true), (127232000, true), (127283200, true), (127385600, true), (127488000, true), (127590400, true), (127795200, true), (128040960, true), (128286720, false), (128778240, false), (129269760, true), (129515520, true)] 129515520 = true := by decide
private theorem h52_c5 : checkCells p52 129515520 [(129638400, true), (129699840, true), (129761280, true), (129785856, true), (129810432, true), (129859584, true), (129884160, true), (129908736, true), (129933312, true), (129945600, true), (129957888, true), (129970176, true)] 129970176 = true := by decide
private theorem h52_c6 : checkCells p52 129970176 [(129982464, true), (129988608, true), (129994752, true), (130000896, true), (130007040, true), (130013184, true), (130019328, true), (130025472, true), (130031616, true), (130037760, true), (130043904, true), (130050048, true)] 130050048 = true := by decide
private theorem h52_c7 : checkCells p52 130050048 [(130056192, true), (130062336, true), (130068480, true), (130074624, true), (130080768, true), (130086912, true), (130093056, true), (130099200, true), (130105344, true), (130111488, true), (130117632, true), (130129920, true)] 130129920 = true := by decide
private theorem h52_c8 : checkCells p52 130129920 [(130142208, true), (130154496, true), (130166784, true), (130179072, true), (130203648, true), (130228224, true), (130252800, true), (130277376, true), (130301952, true), (130351104, false), (130449408, false), (130547712, false)] 130547712 = true := by decide
private theorem h52_c9 : checkCells p52 130547712 [(130744320, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_52 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((1703936 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((1916928 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((425984 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((385024 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((770048 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h52_hdr h52_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h52_hdr h52_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h52_hdr h52_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h52_hdr h52_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h52_hdr h52_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h52_hdr h52_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc6 := checkCells_cons_sound h52_hdr h52_c6 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc7 := checkCells_cons_sound h52_hdr h52_c7 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc8 := checkCells_cons_sound h52_hdr h52_c8 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc9 := checkCells_cons_sound h52_hdr h52_c9 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h52_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (intervalNeg_trans hc5 (intervalNeg_trans hc6 (intervalNeg_trans hc7 (intervalNeg_trans hc8 (hc9))))))))))

private def p54 : LeafParams :=
  ⟨240123904, 1916928, 2129920, 212992, 425984, 385024, 770048, 279229, 650444, 19006, [(112721920, 119275520, 166183), (119275520, 124518400, 294170), (124518400, 127795200, 462002), (127795200, 129761280, 708043), (129761280, 130547712, 907436), (130547712, 130940928, 907436), (130940928, 131072000, 907436)]⟩
private theorem h54_hdr : checkLeafHeader p54 = true := by decide
private theorem h54_c0 : checkCells p54 (-131072000) [((-126916096), true), ((-122760192), false), ((-114448384), false), ((-97824768), false), ((-64577536), false), (1916928, false), (2129920, false), (57425920, false), (85073920, false), (98897920, false), (105809920, false), (109265920, false)] 109265920 = true := by decide
private theorem h54_c1 : checkCells p54 109265920 [(110993920, false), (112721920, true), (115998720, false), (117637120, false), (118456320, false), (119275520, true), (120586240, false), (121896960, false), (123207680, false), (123863040, true), (124518400, true), (125337600, false)] 125337600 = true := by decide
private theorem h54_c2 : checkCells p54 125337600 [(126156800, false), (126976000, false), (127385600, true), (127795200, true), (128286720, false), (128778240, false), (129269760, true), (129515520, true), (129638400, true), (129761280, true), (129859584, true), (129957888, false)] 129957888 = true := by decide
private theorem h54_c3 : checkCells p54 129957888 [(130154496, false), (130351104, false), (130449408, false), (130547712, true), (130596864, true), (130646016, false), (130744320, false), (130842624, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_54 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((1916928 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((2129920 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((212992 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((425984 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((385024 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((770048 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h54_hdr h54_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h54_hdr h54_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h54_hdr h54_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h54_hdr h54_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h54_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (hc3))))

private def p74 : LeafParams :=
  ⟨240123904, 2129920, 2342912, 425984, 638976, 0, 385024, 279133, 651598, 404, [(112721920, 119275520, 156948), (119275520, 124518400, 301594), (124518400, 127795200, 340444), (127795200, 129761280, 340444), (129761280, 130547712, 3533603), (130547712, 130940928, 3533603), (130940928, 131072000, 3533603)]⟩
private theorem h74_hdr : checkLeafHeader p74 = true := by decide
private theorem h74_c0 : checkCells p74 (-131072000) [((-126909440), true), ((-122746880), false), ((-114421760), false), ((-97771520), false), ((-64471040), false), (2129920, false), (2342912, false), (57532416, false), (85127168, false), (98924544, false), (105823232, false), (109272576, false)] 109272576 = true := by decide
private theorem h74_c1 : checkCells p74 109272576 [(110997248, false), (111859584, false), (112290752, false), (112721920, true), (115998720, false), (117637120, true), (118456320, false), (118865920, false), (119070720, true), (119275520, false), (120586240, true), (121896960, false)] 121896960 = true := by decide
private theorem h74_c2 : checkCells p74 121896960 [(123207680, false), (123863040, true), (124190720, true), (124354560, true), (124436480, true), (124518400, true), (124620800, true), (124723200, true), (124928000, true), (125337600, true), (125747200, true), (126156800, true)] 126156800 = true := by decide
private theorem h74_c3 : checkCells p74 126156800 [(126566400, true), (126976000, false), (127795200, true), (128778240, false), (129269760, false), (129331200, false), (129361920, false), (129392640, true), (129515520, false), (129761280, false), (130547712, false), (130940928, false)] 130940928 = true := by decide
private theorem h74_c4 : checkCells p74 130940928 [(131006464, false), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_74 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((2129920 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((2342912 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((425984 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((638976 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((385024 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h74_hdr h74_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h74_hdr h74_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h74_hdr h74_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h74_hdr h74_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h74_hdr h74_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h74_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (hc4)))))

private def p174 : LeafParams :=
  ⟨240123904, 3141632, 3168256, 106496, 212992, 96256, 192512, 345013, 564151, 14651, [(104857600, 112721920, 156595), (112721920, 119275520, 254823), (119275520, 124518400, 383940), (124518400, 127795200, 533894), (127795200, 129761280, 834290), (129761280, 130547712, 1190378), (130547712, 130940928, 1421842), (130940928, 131072000, 1421842)]⟩
private theorem h174_hdr : checkLeafHeader p174 = true := by decide
private theorem h174_c0 : checkCells p174 (-131072000) [((-126877824), false), ((-122683648), false), ((-114295296), false), ((-97518592), false), ((-63965184), false), (3141632, false), (3168256, false), (54012928, false), (79435264, false), (92146432, false), (98502016, false), (101679808, false)] 101679808 = true := by decide
private theorem h174_c1 : checkCells p174 101679808 [(103268704, true), (104063152, true), (104460376, false), (104658988, false), (104857600, false), (108789760, false), (110755840, true), (111738880, false), (112230400, false), (112721920, true), (113541120, false), (114360320, false)] 114360320 = true := by decide
private theorem h174_c2 : checkCells p174 114360320 [(115998720, false), (116817920, false), (117637120, false), (118456320, false), (118865920, false), (119275520, true), (119930880, false), (120586240, false), (121896960, false), (123207680, true), (123863040, false), (124190720, false)] 124190720 = true := by decide
private theorem h174_c3 : checkCells p174 124190720 [(124354560, true), (124518400, false), (124928000, false), (125337600, false), (126156800, false), (126976000, true), (127385600, false), (127590400, false), (127795200, true), (128286720, false), (128778240, false), (129269760, false)] 129269760 = true := by decide
private theorem h174_c4 : checkCells p174 129269760 [(129515520, false), (129638400, false), (129761280, false), (129957888, false), (130154496, false), (130351104, false), (130449408, true), (130498560, false), (130547712, true), (130596864, true), (130646016, false), (130744320, false)] 130744320 = true := by decide
private theorem h174_c5 : checkCells p174 130744320 [(130842624, false), (130891776, false), (130940928, false), (131006464, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_174 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3141632 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3168256 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((106496 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((212992 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((96256 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((192512 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h174_hdr h174_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h174_hdr h174_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h174_hdr h174_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h174_hdr h174_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h174_hdr h174_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h174_hdr h174_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h174_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p182 : LeafParams :=
  ⟨240123904, 3248128, 3261440, 0, 106496, 0, 48128, 344046, 566569, 50, [(104857600, 112721920, 155654), (112721920, 119275520, 258990), (119275520, 124518400, 385951), (124518400, 127795200, 565945), (127795200, 129761280, 822700), (129761280, 130547712, 1329340), (130547712, 130940928, 1499682), (130940928, 131072000, 12643827)]⟩
private theorem h182_hdr : checkLeafHeader p182 = true := by decide
private theorem h182_c0 : checkCells p182 (-131072000) [((-126874496), false), ((-122676992), false), ((-114281984), false), ((-97491968), false), ((-63911936), false), (3248128, false), (3261440, false), (54059520, false), (79458560, false), (92158080, false), (98507840, false), (101682720, false)] 101682720 = true := by decide
private theorem h182_c1 : checkCells p182 101682720 [(103270160, false), (104063880, false), (104460740, false), (104857600, false), (108789760, false), (110755840, false), (111738880, false), (112230400, false), (112721920, false), (114360320, false), (115998720, false), (116817920, false)] 116817920 = true := by decide
private theorem h182_c2 : checkCells p182 116817920 [(117637120, false), (118456320, false), (118865920, false), (119275520, false), (119930880, false), (120586240, false), (121896960, false), (122552320, false), (123207680, false), (123863040, false), (124190720, false), (124518400, false)] 124518400 = true := by decide
private theorem h182_c3 : checkCells p182 124518400 [(124928000, false), (125337600, false), (126156800, false), (126566400, false), (126976000, false), (127385600, false), (127590400, false), (127795200, true), (128040960, false), (128286720, false), (128778240, false), (129024000, false)] 129024000 = true := by decide
private theorem h182_c4 : checkCells p182 129024000 [(129269760, false), (129392640, false), (129515520, false), (129638400, false), (129699840, false), (129761280, false), (129957888, false), (130154496, false), (130351104, false), (130547712, false), (130744320, false), (130842624, false)] 130842624 = true := by decide
private theorem h182_c5 : checkCells p182 130842624 [(130891776, false), (130916352, false), (130940928, false), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_182 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3248128 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3261440 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((106496 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((48128 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h182_hdr h182_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h182_hdr h182_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h182_hdr h182_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h182_hdr h182_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h182_hdr h182_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h182_hdr h182_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h182_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p190 : LeafParams :=
  ⟨240123904, 3194880, 3301376, 0, 106496, 96256, 192512, 344598, 565153, 12456, [(104857600, 112721920, 155607), (112721920, 119275520, 254801), (119275520, 124518400, 386750), (124518400, 127795200, 538028), (127795200, 129761280, 859260), (129761280, 130547712, 1293221), (130547712, 130940928, 1536872), (130940928, 131072000, 1536872)]⟩
private theorem h190_hdr : checkLeafHeader p190 = true := by decide
private theorem h190_c0 : checkCells p190 (-131072000) [((-126876160), true), ((-122680320), false), ((-114288640), false), ((-97505280), false), ((-63938560), false), (3194880, false), (3301376, false), (54079488, false), (79468544, false), (92163072, false), (98510336, false), (101683968, false)] 101683968 = true := by decide
private theorem h190_c1 : checkCells p190 101683968 [(103270784, false), (104064192, true), (104460896, false), (104659248, false), (104857600, false), (108789760, false), (109772800, false), (110755840, false), (111738880, true), (112230400, true), (112476160, false), (112721920, false)] 112721920 = true := by decide
private theorem h190_c2 : checkCells p190 112721920 [(113541120, false), (114360320, false), (115998720, false), (116817920, false), (117637120, true), (118456320, true), (118865920, false), (119070720, false), (119275520, false), (119930880, false), (120586240, false), (121896960, false)] 121896960 = true := by decide
private theorem h190_c3 : checkCells p190 121896960 [(122552320, false), (123207680, false), (123863040, true), (124190720, false), (124354560, true), (124518400, true), (124928000, true), (125337600, false), (126156800, false), (126566400, false), (126976000, false), (127385600, false)] 127385600 = true := by decide
private theorem h190_c4 : checkCells p190 127385600 [(127590400, false), (127692800, true), (127795200, false), (128286720, true), (128778240, false), (129269760, false), (129515520, false), (129638400, true), (129761280, true), (129957888, false), (130154496, false), (130351104, false)] 130351104 = true := by decide
private theorem h190_c5 : checkCells p190 130351104 [(130449408, true), (130498560, true), (130523136, true), (130547712, true), (130572288, true), (130596864, false), (130646016, false), (130695168, false), (130744320, false), (130793472, false), (130842624, false), (130891776, false)] 130891776 = true := by decide
private theorem h190_c6 : checkCells p190 130891776 [(130940928, false), (131006464, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_190 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3194880 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3301376 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((106496 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((96256 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((192512 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h190_hdr h190_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h190_hdr h190_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h190_hdr h190_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h190_hdr h190_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h190_hdr h190_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h190_hdr h190_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc6 := checkCells_cons_sound h190_hdr h190_c6 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h190_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (intervalNeg_trans hc5 (hc6)))))))

private def p199 : LeafParams :=
  ⟨240123904, 3354624, 3367936, 0, 106496, 0, 48128, 344504, 566138, 50, [(104857600, 112721920, 155411), (112721920, 119275520, 258540), (119275520, 124518400, 386527), (124518400, 127795200, 565600), (127795200, 129761280, 822549), (129761280, 130547712, 1329222), (130547712, 130940928, 1499555), (130940928, 131072000, 12642680)]⟩
private theorem h199_hdr : checkLeafHeader p199 = true := by decide
private theorem h199_c0 : checkCells p199 (-131072000) [((-126871168), false), ((-122670336), false), ((-114268672), false), ((-97465344), false), ((-63858688), false), (3354624, false), (3367936, false), (54112768, false), (79485184, false), (92171392, false), (98514496, false), (101686048, false)] 101686048 = true := by decide
private theorem h199_c1 : checkCells p199 101686048 [(103271824, false), (104857600, true), (108789760, false), (110755840, false), (111738880, false), (112230400, false), (112721920, false), (114360320, false), (115998720, false), (116817920, false), (117637120, false), (118456320, false)] 118456320 = true := by decide
private theorem h199_c2 : checkCells p199 118456320 [(118865920, false), (119275520, false), (119930880, false), (120586240, false), (121896960, false), (122552320, false), (123207680, false), (123863040, false), (124190720, false), (124518400, false), (124928000, false), (125337600, false)] 125337600 = true := by decide
private theorem h199_c3 : checkCells p199 125337600 [(126156800, false), (126566400, false), (126976000, false), (127385600, false), (127590400, false), (127795200, false), (128040960, false), (128286720, false), (128778240, false), (129024000, false), (129269760, false), (129392640, false)] 129392640 = true := by decide
private theorem h199_c4 : checkCells p199 129392640 [(129515520, false), (129638400, false), (129699840, false), (129761280, false), (129957888, false), (130154496, false), (130351104, false), (130547712, false), (130744320, false), (130842624, false), (130891776, false), (130916352, false)] 130916352 = true := by decide
private theorem h199_c5 : checkCells p199 130916352 [(130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_199 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3354624 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3367936 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((106496 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((48128 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h199_hdr h199_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h199_hdr h199_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h199_hdr h199_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h199_hdr h199_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h199_hdr h199_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h199_hdr h199_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h199_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p243 : LeafParams :=
  ⟨240123904, 2981888, 3194880, 425984, 638976, 192512, 385024, 344994, 562212, 500, [(104857600, 112721920, 154146), (112721920, 119275520, 243514), (119275520, 124518400, 374846), (124518400, 127795200, 407558), (127795200, 129761280, 407558), (129761280, 130547712, 3957281), (130547712, 130940928, 3957281), (130940928, 131072000, 3957281)]⟩
private theorem h243_hdr : checkLeafHeader p243 = true := by decide
private theorem h243_c0 : checkCells p243 (-131072000) [((-126882816), true), ((-122693632), false), ((-114315264), false), ((-97558528), false), ((-64045056), false), (2981888, false), (3194880, false), (54026240, false), (79441920, false), (92149760, false), (98503680, false), (101680640, false)] 101680640 = true := by decide
private theorem h243_c1 : checkCells p243 101680640 [(103269120, false), (104063360, false), (104460480, false), (104857600, true), (108789760, false), (110755840, false), (111738880, false), (112230400, false), (112721920, true), (113541120, false), (114360320, false), (115998720, false)] 115998720 = true := by decide
private theorem h243_c2 : checkCells p243 115998720 [(117637120, true), (118456320, false), (118865920, false), (119275520, true), (119930880, false), (120586240, false), (121896960, false), (123207680, false), (123863040, false), (124190720, true), (124354560, false), (124518400, true)] 124518400 = true := by decide
private theorem h243_c3 : checkCells p243 124518400 [(124620800, true), (124723200, false), (124928000, false), (125337600, true), (125747200, true), (126156800, false), (126976000, true), (127795200, false), (128778240, false), (129269760, false), (129331200, false), (129361920, false)] 129361920 = true := by decide
private theorem h243_c4 : checkCells p243 129361920 [(129392640, false), (129515520, false), (129761280, false), (130547712, false), (130940928, false), (131006464, false), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_243 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((2981888 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3194880 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((425984 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((638976 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((192512 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((385024 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h243_hdr h243_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h243_hdr h243_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h243_hdr h243_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h243_hdr h243_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h243_hdr h243_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h243_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (hc4)))))

private def p264 : LeafParams :=
  ⟨240123904, 2555904, 2981888, 851968, 1064960, 385024, 770048, 343893, 560422, 32074, [(104857600, 112721920, 147799), (112721920, 119275520, 242713), (119275520, 124518400, 353173), (124518400, 127795200, 492823), (127795200, 129761280, 633043), (129761280, 130547712, 666371), (130547712, 130940928, 666371), (130940928, 131072000, 666371)]⟩
private theorem h264_hdr : checkLeafHeader p264 = true := by decide
private theorem h264_c0 : checkCells p264 (-131072000) [((-128984064), true), ((-126896128), false), ((-122720256), false), ((-114368512), false), ((-97665024), false), ((-64258048), false), (2555904, false), (2981888, false), (53919744, false), (79388672, false), (92123136, false), (98490368, false)] 98490368 = true := by decide
private theorem h264_c1 : checkCells p264 98490368 [(101673984, false), (103265792, false), (104061696, false), (104459648, true), (104857600, true), (108789760, false), (110755840, false), (111738880, false), (111984640, true), (112230400, true), (112721920, true), (113541120, true)] 113541120 = true := by decide
private theorem h264_c2 : checkCells p264 113541120 [(114360320, false), (115998720, false), (117637120, false), (118456320, false), (118865920, true), (119275520, true), (119930880, true), (120586240, false), (121896960, false), (123207680, false), (123535360, false), (123699200, false)] 123699200 = true := by decide
private theorem h264_c3 : checkCells p264 123699200 [(123863040, true), (124190720, true), (124518400, true), (124928000, false), (125337600, false), (126156800, false), (126976000, false), (127180800, true), (127385600, true), (127590400, true), (127795200, true), (128040960, true)] 128040960 = true := by decide
private theorem h264_c4 : checkCells p264 128040960 [(128286720, false), (128778240, false), (129269760, true), (129515520, true), (129638400, true), (129699840, true), (129730560, true), (129761280, true), (129785856, true), (129810432, true), (129859584, true), (129957888, true)] 129957888 = true := by decide
private theorem h264_c5 : checkCells p264 129957888 [(130056192, true), (130154496, true), (130252800, true), (130351104, true), (130449408, true), (130547712, true), (130596864, true), (130646016, true), (130744320, true), (130842624, true), (130940928, true), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_264 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((2555904 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((2981888 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((851968 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((1064960 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((385024 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((770048 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h264_hdr h264_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h264_hdr h264_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h264_hdr h264_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h264_hdr h264_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h264_hdr h264_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h264_hdr h264_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h264_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p300 : LeafParams :=
  ⟨240123904, 2555904, 3407872, 2555904, 3407872, 0, 1540096, 349890, 546648, 0, [(104857600, 112721920, 137221), (112721920, 119275520, 149200), (119275520, 124518400, 149200), (124518400, 127795200, 534271), (127795200, 129761280, 2737770), (129761280, 130547712, 2737770), (130547712, 130940928, 2737770), (130940928, 131072000, 2737770)]⟩
private theorem h300_hdr : checkLeafHeader p300 = true := by decide
private theorem h300_c0 : checkCells p300 (-131072000) [((-126896128), true), ((-122720256), false), ((-114368512), false), ((-97665024), false), ((-64258048), false), (2555904, false), (3407872, false), (54132736, false), (79495168, false), (92176384, false), (98516992, false), (101687296, false)] 101687296 = true := by decide
private theorem h300_c1 : checkCells p300 101687296 [(103272448, false), (104857600, true), (108789760, true), (110755840, true), (111738880, true), (112230400, true), (112721920, true), (113131520, true), (113541120, true), (114360320, true), (115179520, true), (115998720, true)] 115998720 = true := by decide
private theorem h300_c2 : checkCells p300 115998720 [(117637120, true), (119275520, true), (121896960, false), (124518400, true), (126156800, false), (126208000, false), (126233600, false), (126246400, false), (126259200, true), (126361600, true), (126566400, false), (126976000, false)] 126976000 = true := by decide
private theorem h300_c3 : checkCells p300 126976000 [(127795200, false), (129761280, false), (130547712, false), (130940928, false), (131006464, false), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_300 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((2555904 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3407872 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((2555904 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((3407872 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((1540096 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h300_hdr h300_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h300_hdr h300_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h300_hdr h300_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h300_hdr h300_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h300_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (hc3))))

private def p323 : LeafParams :=
  ⟨240123904, 851968, 1703936, 3407872, 4259840, 1540096, 3080192, 292637, 614795, 60242, [(112721920, 119275520, 152314), (119275520, 124518400, 241021), (124518400, 127795200, 301387), (127795200, 129761280, 301387), (129761280, 130547712, 301387), (130547712, 130940928, 301387), (130940928, 131072000, 301387)]⟩
private theorem h323_hdr : checkLeafHeader p323 = true := by decide
private theorem h323_c0 : checkCells p323 (-131072000) [((-126949376), true), ((-122826752), false), ((-114581504), false), ((-98091008), false), ((-65110016), false), (851968, false), (1703936, false), (57212928, false), (84967424, false), (98844672, false), (105783296, false), (109252608, false)] 109252608 = true := by decide
private theorem h323_c1 : checkCells p323 109252608 [(110987264, true), (111854592, true), (112721920, true), (115998720, true), (117637120, true), (118456320, true), (119275520, true), (120586240, true), (121241600, false), (121896960, true), (122552320, true), (123207680, true)] 123207680 = true := by decide
private theorem h323_c2 : checkCells p323 123207680 [(123863040, true), (124518400, true), (125337600, true), (126156800, true), (126976000, true), (127795200, true), (128286720, true), (128778240, true), (129761280, true), (130154496, true), (130547712, true), (130940928, true)] 130940928 = true := by decide
private theorem h323_c3 : checkCells p323 130940928 [(131072000, true)] 131072000 = true := by decide
theorem s2_leaf_323 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((851968 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((1703936 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((3407872 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((4259840 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((1540096 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((3080192 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h323_hdr h323_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h323_hdr h323_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h323_hdr h323_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h323_hdr h323_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h323_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (hc3))))

private def p356 : LeafParams :=
  ⟨240123904, 3514368, 3620864, 106496, 212992, 0, 192512, 346272, 563229, 14632, [(104857600, 112721920, 154065), (112721920, 119275520, 253547), (119275520, 124518400, 382927), (124518400, 127795200, 532882), (127795200, 129761280, 833017), (129761280, 130547712, 1188717), (130547712, 130940928, 1419921), (130940928, 131072000, 1419921)]⟩
private theorem h356_hdr : checkLeafHeader p356 = true := by decide
private theorem h356_c0 : checkCells p356 (-131072000) [((-126866176), true), ((-122660352), false), ((-114248704), false), ((-97425408), false), ((-63778816), false), (3514368, false), (3620864, false), (54239232, false), (79548416, false), (92203008, false), (98530304, false), (101693952, false)] 101693952 = true := by decide
private theorem h356_c1 : checkCells p356 101693952 [(103275776, false), (104066688, true), (104462144, false), (104857600, true), (108789760, false), (109772800, false), (110755840, true), (111247360, true), (111738880, true), (112230400, true), (112476160, false), (112721920, true)] 112721920 = true := by decide
private theorem h356_c2 : checkCells p356 112721920 [(113541120, true), (114360320, false), (115998720, false), (116817920, false), (117637120, true), (118046720, true), (118456320, true), (118865920, true), (119070720, false), (119275520, true), (119930880, true), (120586240, false)] 120586240 = true := by decide
private theorem h356_c3 : checkCells p356 120586240 [(121896960, false), (122552320, false), (123207680, false), (123863040, true), (124190720, true), (124272640, false), (124354560, true), (124518400, true), (124928000, true), (125337600, false), (126156800, false), (126566400, false)] 126566400 = true := by decide
private theorem h356_c4 : checkCells p356 126566400 [(126976000, false), (127385600, false), (127590400, false), (127692800, true), (127795200, false), (128040960, false), (128286720, false), (128778240, false), (129269760, false), (129515520, false), (129638400, true), (129699840, true)] 129699840 = true := by decide
private theorem h356_c5 : checkCells p356 129699840 [(129761280, false), (129957888, true), (130154496, false), (130351104, false), (130400256, true), (130449408, true), (130473984, true), (130498560, true), (130523136, true), (130547712, true), (130572288, true), (130596864, true)] 130596864 = true := by decide
private theorem h356_c6 : checkCells p356 130596864 [(130646016, true), (130744320, true), (130793472, true), (130842624, true), (130867200, true), (130891776, false), (130916352, false), (130940928, false), (130957312, false), (130973696, false), (131006464, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_356 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3514368 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3620864 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((106496 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((212992 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((192512 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h356_hdr h356_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h356_hdr h356_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h356_hdr h356_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h356_hdr h356_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h356_hdr h356_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h356_hdr h356_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc6 := checkCells_cons_sound h356_hdr h356_c6 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h356_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (intervalNeg_trans hc5 (hc6)))))))

private def p394 : LeafParams :=
  ⟨240123904, 4153344, 4259840, 0, 212992, 0, 96256, 349465, 560440, 101, [(104857600, 112721920, 155343), (112721920, 119275520, 256657), (119275520, 124518400, 385876), (124518400, 127795200, 544670), (127795200, 129761280, 818589), (129761280, 130547712, 818589), (130547712, 130940928, 2699997), (130940928, 131072000, 13498424)]⟩
private theorem h394_hdr : checkLeafHeader p394 = true := by decide
private theorem h394_c0 : checkCells p394 (-131072000) [((-126846208), true), ((-122620416), false), ((-114168832), false), ((-97265664), false), ((-63459328), false), (4153344, false), (4259840, false), (54558720, false), (79708160, false), (92282880, false), (98570240, false), (101713920, false)] 101713920 = true := by decide
private theorem h394_c1 : checkCells p394 101713920 [(103285760, false), (104071680, false), (104464640, false), (104857600, false), (108789760, false), (110755840, false), (111738880, false), (112230400, false), (112721920, false), (113541120, false), (114360320, false), (115998720, false)] 115998720 = true := by decide
private theorem h394_c2 : checkCells p394 115998720 [(116817920, false), (117637120, false), (118456320, false), (118865920, false), (119275520, false), (119930880, false), (120586240, false), (121896960, false), (122552320, false), (123207680, false), (123863040, true), (124190720, false)] 124190720 = true := by decide
private theorem h394_c3 : checkCells p394 124190720 [(124354560, false), (124518400, false), (124928000, false), (125337600, false), (126156800, false), (126566400, false), (126976000, false), (127385600, false), (127590400, false), (127692800, false), (127795200, false), (128040960, false)] 128040960 = true := by decide
private theorem h394_c4 : checkCells p394 128040960 [(128286720, false), (128778240, false), (129269760, false), (129515520, false), (129638400, false), (129699840, false), (129761280, false), (129859584, true), (129957888, false), (130154496, false), (130351104, false), (130547712, true)] 130547712 = true := by decide
private theorem h394_c5 : checkCells p394 130547712 [(130744320, false), (130842624, false), (130867200, false), (130891776, false), (130940928, false), (131006464, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_394 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((4153344 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((4259840 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((212992 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((96256 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h394_hdr h394_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h394_hdr h394_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h394_hdr h394_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h394_hdr h394_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h394_hdr h394_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h394_hdr h394_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h394_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p400 : LeafParams :=
  ⟨240123904, 4046848, 4259840, 212992, 425984, 192512, 385024, 350133, 557632, 20828, [(104857600, 112721920, 152495), (112721920, 119275520, 251375), (119275520, 124518400, 371402), (124518400, 127795200, 527973), (127795200, 129761280, 780492), (129761280, 130547712, 992523), (130547712, 130940928, 992523), (130940928, 131072000, 992523)]⟩
private theorem h400_hdr : checkLeafHeader p400 = true := by decide
private theorem h400_c0 : checkCells p400 (-131072000) [((-126849536), true), ((-122627072), false), ((-114182144), false), ((-97292288), false), ((-63512576), false), (4046848, false), (4259840, false), (54558720, false), (79708160, false), (92282880, false), (98570240, false), (101713920, false)] 101713920 = true := by decide
private theorem h400_c1 : checkCells p400 101713920 [(103285760, false), (104071680, false), (104464640, false), (104857600, true), (108789760, false), (110755840, false), (111738880, false), (112230400, false), (112721920, true), (113541120, false), (114360320, false), (115998720, false)] 115998720 = true := by decide
private theorem h400_c2 : checkCells p400 115998720 [(117637120, true), (118456320, false), (118865920, false), (119275520, true), (119930880, false), (120586240, false), (121896960, false), (123207680, false), (123863040, false), (124190720, true), (124518400, true), (124928000, false)] 124928000 = true := by decide
private theorem h400_c3 : checkCells p400 124928000 [(125337600, false), (126156800, false), (126976000, false), (127385600, false), (127590400, true), (127795200, false), (128286720, false), (128778240, false), (129269760, false), (129515520, true), (129638400, true), (129761280, true)] 129761280 = true := by decide
private theorem h400_c4 : checkCells p400 129761280 [(129859584, true), (129957888, false), (130154496, false), (130351104, false), (130449408, false), (130547712, true), (130596864, true), (130646016, false), (130744320, false), (130842624, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_400 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((4046848 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((4259840 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((212992 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((425984 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((192512 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((385024 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h400_hdr h400_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h400_hdr h400_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h400_hdr h400_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h400_hdr h400_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h400_hdr h400_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h400_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (hc4)))))

private def p405 : LeafParams :=
  ⟨240123904, 3833856, 4046848, 425984, 638976, 0, 385024, 349999, 557053, 508, [(104857600, 112721920, 154500), (112721920, 119275520, 244006), (119275520, 124518400, 375501), (124518400, 127795200, 408276), (127795200, 129761280, 408276), (129761280, 130547712, 3961891), (130547712, 130940928, 3961891), (130940928, 131072000, 3961891)]⟩
private theorem h405_hdr : checkLeafHeader p405 = true := by decide
private theorem h405_c0 : checkCells p405 (-131072000) [((-128964096), true), ((-126856192), false), ((-122640384), false), ((-114208768), false), ((-97345536), false), ((-63619072), false), (3833856, false), (4046848, false), (54452224, false), (79654912, false), (92256256, false), (98556928, false)] 98556928 = true := by decide
private theorem h405_c1 : checkCells p405 98556928 [(101707264, false), (103282432, false), (104070016, false), (104463808, false), (104660704, true), (104857600, true), (108789760, true), (110755840, true), (111738880, true), (112230400, true), (112353280, true), (112476160, true)] 112476160 = true := by decide
private theorem h405_c2 : checkCells p405 112476160 [(112721920, true), (113541120, true), (114360320, false), (115998720, false), (116817920, true), (117637120, true), (118456320, true), (118865920, false), (119070720, true), (119275520, true), (119930880, true), (120586240, false)] 120586240 = true := by decide
private theorem h405_c3 : checkCells p405 120586240 [(121896960, false), (123207680, true), (123863040, true), (124026880, true), (124190720, true), (124354560, true), (124436480, true), (124477440, true), (124518400, true), (124569600, true), (124620800, true), (124723200, true)] 124723200 = true := by decide
private theorem h405_c4 : checkCells p405 124723200 [(124928000, true), (125132800, true), (125337600, true), (125542400, true), (125747200, true), (126156800, true), (126566400, true), (126976000, false), (127795200, true), (128778240, false), (129269760, false), (129331200, false)] 129331200 = true := by decide
private theorem h405_c5 : checkCells p405 129331200 [(129361920, false), (129392640, false), (129515520, false), (129761280, false), (130547712, false), (130940928, false), (131006464, false), (131039232, false), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_405 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3833856 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((4046848 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((425984 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((638976 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((385024 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h405_hdr h405_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h405_hdr h405_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h405_hdr h405_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h405_hdr h405_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h405_hdr h405_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h405_hdr h405_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h405_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p420 : LeafParams :=
  ⟨240123904, 3407872, 3833856, 851968, 1277952, 385024, 770048, 348954, 554692, 1016, [(104857600, 112721920, 145270), (112721920, 119275520, 246117), (119275520, 124518400, 279633), (124518400, 127795200, 279633), (127795200, 129761280, 915738), (129761280, 130547712, 4240398), (130547712, 130940928, 4240398), (130940928, 131072000, 4240398)]⟩
private theorem h420_hdr : checkLeafHeader p420 = true := by decide
private theorem h420_c0 : checkCells p420 (-131072000) [((-126869504), true), ((-122667008), false), ((-114262016), false), ((-97452032), false), ((-63832064), false), (3407872, false), (3833856, false), (54345728, false), (79601664, false), (92229632, false), (98543616, false), (101700608, false)] 101700608 = true := by decide
private theorem h420_c1 : checkCells p420 101700608 [(103279104, false), (104857600, true), (108789760, false), (110755840, false), (111738880, false), (112230400, true), (112721920, true), (114360320, true), (115998720, false), (117637120, false), (118456320, false), (118865920, true)] 118865920 = true := by decide
private theorem h420_c2 : checkCells p420 118865920 [(119070720, true), (119275520, true), (119439360, true), (119603200, true), (119930880, true), (120586240, true), (121241600, true), (121896960, true), (122552320, true), (123207680, true), (124518400, true), (125337600, false)] 125337600 = true := by decide
private theorem h420_c3 : checkCells p420 125337600 [(126156800, false), (126976000, false), (127795200, false), (128778240, false), (128901120, false), (128962560, false), (128977920, false), (128993280, true), (129024000, true), (129269760, false), (129761280, false), (130547712, false)] 130547712 = true := by decide
private theorem h420_c4 : checkCells p420 130547712 [(130940928, false), (131006464, false), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_420 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3407872 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3833856 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((851968 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((1277952 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((385024 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((770048 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h420_hdr h420_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h420_hdr h420_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h420_hdr h420_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h420_hdr h420_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h420_hdr h420_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h420_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (hc4)))))

private def p426 : LeafParams :=
  ⟨240123904, 3407872, 3833856, 1277952, 1703936, 770048, 1540096, 351782, 547375, 41503, [(104857600, 112721920, 145913), (112721920, 119275520, 239726), (119275520, 124518400, 347368), (124518400, 127795200, 462591), (127795200, 129761280, 525550), (129761280, 130547712, 525550), (130547712, 130940928, 525550), (130940928, 131072000, 525550)]⟩
private theorem h426_hdr : checkLeafHeader p426 = true := by decide
private theorem h426_c0 : checkCells p426 (-131072000) [((-122667008), true), ((-114262016), false), ((-97452032), false), ((-63832064), false), (3407872, false), (3833856, false), (54345728, false), (79601664, false), (92229632, false), (98543616, false), (101700608, false), (103279104, false)] 103279104 = true := by decide
private theorem h426_c1 : checkCells p426 103279104 [(104857600, true), (108789760, true), (110755840, false), (111738880, true), (112721920, true), (114360320, true), (115998720, false), (117637120, false), (118456320, true), (119275520, true), (120586240, true), (121896960, false)] 121896960 = true := by decide
private theorem h426_c2 : checkCells p426 121896960 [(123207680, true), (123863040, true), (124518400, true), (125337600, true), (126156800, false), (126976000, true), (127385600, true), (127590400, true), (127795200, true), (128040960, true), (128286720, true), (128778240, true)] 128778240 = true := by decide
private theorem h426_c3 : checkCells p426 128778240 [(129269760, true), (129515520, true), (129761280, true), (129957888, true), (130154496, true), (130351104, true), (130547712, true), (130744320, true), (130940928, true), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_426 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3407872 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3833856 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((1277952 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((1703936 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((770048 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((1540096 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h426_hdr h426_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h426_hdr h426_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h426_hdr h426_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h426_hdr h426_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h426_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (hc3))))

private def p492 : LeafParams :=
  ⟨240123904, 4685824, 5111808, 0, 425984, 770048, 1540096, 383444, 507245, 27077, [(91750400, 104857600, 57657), (104857600, 112721920, 183280), (112721920, 119275520, 274731), (119275520, 124518400, 405516), (124518400, 127795200, 609048), (127795200, 129761280, 811576), (129761280, 130547712, 811576), (130547712, 130940928, 811576), (130940928, 131072000, 811576)]⟩
private theorem h492_hdr : checkLeafHeader p492 = true := by decide
private theorem h492_c0 : checkCells p492 (-131072000) [((-126829568), true), ((-122587136), false), ((-114102272), false), ((-97132544), false), ((-63193088), false), (4685824, false), (5111808, false), (48431104, false), (70090752, false), (91750400, false), (98304000, false), (101580800, false)] 101580800 = true := by decide
private theorem h492_c1 : checkCells p492 101580800 [(103219200, false), (104038400, true), (104448000, true), (104857600, true), (106823680, true), (108789760, false), (110755840, false), (111247360, true), (111738880, true), (112230400, true), (112721920, true), (114360320, true)] 114360320 = true := by decide
private theorem h492_c2 : checkCells p492 114360320 [(115998720, false), (117637120, false), (118046720, true), (118456320, true), (119275520, true), (120586240, true), (121896960, false), (122552320, false), (122880000, false), (123207680, true), (123535360, true), (123863040, true)] 123863040 = true := by decide
private theorem h492_c3 : checkCells p492 123863040 [(124518400, true), (125337600, false), (126156800, false), (126566400, true), (126976000, true), (127180800, true), (127385600, true), (127590400, true), (127795200, true), (128040960, true), (128286720, false), (128778240, true)] 128778240 = true := by decide
private theorem h492_c4 : checkCells p492 128778240 [(129269760, true), (129515520, true), (129638400, true), (129761280, true), (129810432, true), (129859584, true), (129908736, true), (129957888, true), (130007040, true), (130056192, true), (130105344, true), (130154496, true)] 130154496 = true := by decide
private theorem h492_c5 : checkCells p492 130154496 [(130203648, true), (130252800, true), (130301952, true), (130351104, true), (130449408, true), (130547712, false), (130646016, false), (130744320, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_492 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((4685824 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((5111808 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((425984 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((770048 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((1540096 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h492_hdr h492_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h492_hdr h492_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h492_hdr h492_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h492_hdr h492_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h492_hdr h492_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h492_hdr h492_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h492_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p531 : LeafParams :=
  ⟨240123904, 5111808, 5963776, 425984, 851968, 770048, 1540096, 408878, 469074, 32845, [(91750400, 104857600, 108214), (104857600, 112721920, 211014), (112721920, 119275520, 295351), (119275520, 124518400, 416058), (124518400, 127795200, 595992), (127795200, 129761280, 776428), (129761280, 130547712, 776428), (130547712, 130940928, 776428), (130940928, 131072000, 776428)]⟩
private theorem h531_hdr : checkLeafHeader p531 = true := by decide
private theorem h531_c0 : checkCells p531 (-131072000) [((-122560512), true), ((-114049024), true), ((-97026048), false), ((-62980096), false), (5111808, false), (5963776, false), (48857088, false), (70303744, false), (81027072, false), (91750400, false), (98304000, false), (101580800, false)] 101580800 = true := by decide
private theorem h531_c1 : checkCells p531 101580800 [(103219200, false), (104857600, true), (108789760, true), (110755840, false), (112721920, true), (114360320, true), (115998720, false), (117637120, false), (119275520, true), (120586240, false), (121896960, false), (123207680, true)] 123207680 = true := by decide
private theorem h531_c2 : checkCells p531 123207680 [(124518400, true), (126156800, true), (126976000, true), (127385600, true), (127795200, true), (128286720, true), (128778240, false), (129269760, false), (129761280, true), (129957888, true), (130154496, false), (130351104, false)] 130351104 = true := by decide
private theorem h531_c3 : checkCells p531 130351104 [(130547712, true), (130744320, true), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_531 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((5111808 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((5963776 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((425984 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((851968 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((770048 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((1540096 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h531_hdr h531_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h531_hdr h531_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h531_hdr h531_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h531_hdr h531_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h531_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (hc3))))

private def p538 : LeafParams :=
  ⟨240123904, 5963776, 6815744, 851968, 1703936, 770048, 1540096, 404768, 474031, 45396, [(91750400, 104857600, 87192), (104857600, 112721920, 195834), (112721920, 119275520, 280374), (119275520, 124518400, 384806), (124518400, 127795200, 493765), (127795200, 129761280, 543215), (129761280, 130547712, 543215), (130547712, 130940928, 543215), (130940928, 131072000, 543215)]⟩
private theorem h538_hdr : checkLeafHeader p538 = true := by decide
private theorem h538_c0 : checkCells p538 (-131072000) [((-113942528), true), ((-96813056), false), ((-62554112), false), (5963776, false), (6815744, false), (49283072, false), (70516736, false), (91750400, false), (98304000, false), (101580800, false), (104857600, true), (108789760, true)] 108789760 = true := by decide
private theorem h538_c1 : checkCells p538 108789760 [(110755840, false), (112721920, true), (115998720, true), (117637120, false), (119275520, true), (121896960, true), (123207680, true), (124518400, true), (125337600, false), (126156800, false), (126976000, false), (127795200, true)] 127795200 = true := by decide
private theorem h538_c2 : checkCells p538 127795200 [(128286720, true), (128778240, false), (129761280, true), (130154496, false), (130547712, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_538 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((5963776 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((6815744 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((851968 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((1703936 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((770048 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((1540096 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h538_hdr h538_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h538_hdr h538_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h538_hdr h538_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h538_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (hc2)))

private def p541 : LeafParams :=
  ⟨240123904, 5111808, 6815744, 1703936, 3407872, 0, 1540096, 407063, 467765, 2875, [(91750400, 104857600, 94249), (104857600, 112721920, 190373), (112721920, 119275520, 193456), (119275520, 124518400, 193456), (124518400, 127795200, 574202), (127795200, 129761280, 2787336), (129761280, 130547712, 2787336), (130547712, 130940928, 2787336), (130940928, 131072000, 2787336)]⟩
private theorem h541_hdr : checkLeafHeader p541 = true := by decide
private theorem h541_c0 : checkCells p541 (-131072000) [((-122560512), true), ((-114049024), true), ((-97026048), true), ((-62980096), false), (5111808, false), (6815744, false), (49283072, false), (70516736, false), (81133568, false), (91750400, false), (98304000, false), (101580800, false)] 101580800 = true := by decide
private theorem h541_c1 : checkCells p541 101580800 [(103219200, false), (104038400, true), (104448000, true), (104857600, true), (106823680, true), (108789760, true), (110755840, true), (111738880, true), (112230400, true), (112476160, true), (112599040, true), (112721920, true)] 112721920 = true := by decide
private theorem h541_c2 : checkCells p541 112721920 [(112926720, true), (113131520, true), (113541120, true), (113950720, true), (114360320, true), (114769920, true), (115179520, true), (115998720, true), (117637120, true), (119275520, true), (121896960, true), (124518400, true)] 124518400 = true := by decide
private theorem h541_c3 : checkCells p541 124518400 [(126156800, false), (126208000, false), (126233600, false), (126246400, false), (126259200, true), (126361600, true), (126566400, true), (126976000, false), (127795200, false), (129761280, false), (130547712, false), (130940928, false)] 130940928 = true := by decide
private theorem h541_c4 : checkCells p541 130940928 [(131006464, false), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_541 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((5111808 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((6815744 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((1703936 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((3407872 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((1540096 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h541_hdr h541_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h541_hdr h541_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h541_hdr h541_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h541_hdr h541_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h541_hdr h541_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h541_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (hc4)))))

private def p579 : LeafParams :=
  ⟨240123904, 8519680, 10223616, 0, 1703936, 1540096, 3080192, 402933, 478472, 54432, [(91750400, 104857600, 45120), (104857600, 112721920, 183500), (112721920, 119275520, 278508), (119275520, 124518400, 366873), (124518400, 127795200, 400819), (127795200, 129761280, 400819), (129761280, 130547712, 400819), (130547712, 130940928, 400819), (130940928, 131072000, 400819)]⟩
private theorem h579_hdr : checkLeafHeader p579 = true := by decide
private theorem h579_c0 : checkCells p579 (-131072000) [((-113623040), true), ((-96174080), false), ((-61276160), false), (8519680, false), (10223616, false), (50987008, false), (71368704, false), (91750400, false), (98304000, false), (101580800, false), (104857600, true), (108789760, true)] 108789760 = true := by decide
private theorem h579_c1 : checkCells p579 108789760 [(112721920, true), (115998720, true), (119275520, true), (120586240, true), (121896960, false), (123207680, true), (124518400, true), (126156800, true), (127795200, true), (128778240, true), (129761280, false), (130547712, false)] 130547712 = true := by decide
private theorem h579_c2 : checkCells p579 130547712 [(130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_579 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((8519680 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((10223616 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((1703936 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((1540096 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((3080192 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h579_hdr h579_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h579_hdr h579_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h579_hdr h579_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h579_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (hc2)))

private def p594 : LeafParams :=
  ⟨240123904, 10223616, 13631488, 6815744, 13631488, 0, 6160384, 406994, 439481, 12027, [(112721920, 119275520, 402523), (119275520, 124518400, 1348577), (124518400, 127795200, 1348577), (127795200, 129761280, 1348577), (129761280, 130547712, 1348577), (130547712, 130940928, 1348577), (130940928, 131072000, 1348577)]⟩
private theorem h594_hdr : checkLeafHeader p594 = true := by decide
private theorem h594_c0 : checkCells p594 (-131072000) [((-95748096), true), ((-60424192), true), ((-25100288), false), (10223616, false), (13631488, false), (63176704, false), (87949312, false), (112721920, false), (112926720, false), (113131520, true), (113541120, true), (114360320, true)] 114360320 = true := by decide
private theorem h594_c1 : checkCells p594 114360320 [(115998720, false), (119275520, false), (124518400, false), (127795200, false), (129761280, false), (130547712, false), (130940928, true), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_594 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((10223616 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((13631488 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((6815744 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((13631488 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((6160384 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h594_hdr h594_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h594_hdr h594_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h594_hdr hbR (intervalNeg_trans hc0 (hc1))

private def p610 : LeafParams :=
  ⟨240123904, 0, 27262976, 54525952, 81788928, 0, 6160384, 537535, 202896, 0, [(52428800, 73400320, 110235), (73400320, 91750400, 110235), (91750400, 104857600, 110235), (104857600, 112721920, 110235), (112721920, 119275520, 1104028), (119275520, 124518400, 1707324), (124518400, 127795200, 1707324), (127795200, 129761280, 1707324), (129761280, 130547712, 1707324), (130547712, 130940928, 1707324), (130940928, 131072000, 1707324)]⟩
private theorem h610_hdr : checkLeafHeader p610 = true := by decide
private theorem h610_c0 : checkCells p610 (-131072000) [((-98304000), false), ((-65536000), false), (0, true), (27262976, false), (52428800, false), (73400320, false), (91750400, false), (104857600, false), (112721920, false), (119275520, false), (124518400, false), (127795200, false)] 127795200 = true := by decide
private theorem h610_c1 : checkCells p610 127795200 [(129761280, false), (130547712, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_610 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((27262976 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((54525952 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((81788928 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((6160384 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h610_hdr h610_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h610_hdr h610_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h610_hdr hbR (intervalNeg_trans hc0 (hc1))

end Erdos1038.Stage2Cert04
