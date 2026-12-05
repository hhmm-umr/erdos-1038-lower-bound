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
# Stage 2 Pure-Kernel Leaf Certificates — Shard 17

Verifies 26 Stage-2 leaves (1398 adaptive `t`-cells) using pure-kernel `by decide`.
-/

@[expose] public section

open scoped Real
open Polynomial Erdos1038.Canonical Erdos1038.CellEval

namespace Erdos1038.Stage2Cert17

private def p8 : LeafParams :=
  ⟨240123904, 1277952, 1703936, 0, 212992, 0, 385024, 273255, 658724, 15761, [(112721920, 119275520, 166167), (119275520, 124518400, 300695), (124518400, 127795200, 459464), (127795200, 129761280, 729305), (129761280, 130547712, 949762), (130547712, 130940928, 949762), (130940928, 131072000, 949762)]⟩
private theorem h8_hdr : checkLeafHeader p8 = true := by decide
private theorem h8_c0 : checkCells p8 (-131072000) [((-126936064), true), ((-122800128), false), ((-114528256), false), ((-97984512), false), ((-64897024), false), (1277952, false), (1703936, false), (57212928, false), (84967424, false), (98844672, false), (105783296, false), (109252608, false)] 109252608 = true := by decide
private theorem h8_c1 : checkCells p8 109252608 [(110987264, false), (111854592, false), (112288256, false), (112721920, true), (115998720, true), (117637120, true), (118456320, false), (118865920, false), (119070720, true), (119275520, true), (120586240, true), (121896960, false)] 121896960 = true := by decide
private theorem h8_c2 : checkCells p8 121896960 [(123207680, true), (123863040, false), (124026880, false), (124190720, true), (124354560, true), (124518400, true), (124928000, false), (125337600, false), (126156800, false), (126976000, false), (127385600, false), (127590400, true)] 127590400 = true := by decide
private theorem h8_c3 : checkCells p8 127590400 [(127795200, true), (128286720, true), (128778240, false), (129269760, false), (129392640, true), (129515520, true), (129576960, true), (129607680, true), (129638400, true), (129669120, true), (129699840, true), (129761280, true)] 129761280 = true := by decide
private theorem h8_c4 : checkCells p8 129761280 [(129810432, true), (129859584, false), (129957888, false), (130154496, true), (130351104, true), (130449408, true), (130498560, true), (130523136, true), (130547712, true), (130572288, true), (130596864, true), (130646016, true)] 130646016 = true := by decide
private theorem h8_c5 : checkCells p8 130646016 [(130695168, false), (130744320, false), (130842624, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_8 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((1277952 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((1703936 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((212992 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((385024 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h8_hdr h8_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h8_hdr h8_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h8_hdr h8_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h8_hdr h8_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h8_hdr h8_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h8_hdr h8_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h8_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p21 : LeafParams :=
  ⟨240123904, 1277952, 1703936, 851968, 1277952, 385024, 770048, 278947, 647341, 807, [(112721920, 119275520, 167649), (119275520, 124518400, 216556), (124518400, 127795200, 216556), (127795200, 129761280, 819929), (129761280, 130547712, 3814750), (130547712, 130940928, 3814750), (130940928, 131072000, 3814750)]⟩
private theorem h21_hdr : checkLeafHeader p21 = true := by decide
private theorem h21_c0 : checkCells p21 (-131072000) [((-122800128), true), ((-114528256), false), ((-97984512), false), ((-64897024), false), (1277952, false), (1703936, false), (57212928, false), (84967424, false), (98844672, false), (105783296, false), (109252608, false), (110987264, false)] 110987264 = true := by decide
private theorem h21_c1 : checkCells p21 110987264 [(112721920, false), (115998720, false), (117637120, false), (118456320, false), (118865920, false), (119275520, true), (119930880, true), (120586240, false), (121896960, true), (123207680, true), (124518400, true), (126156800, true)] 126156800 = true := by decide
private theorem h21_c2 : checkCells p21 126156800 [(126976000, false), (127795200, false), (128778240, false), (128901120, false), (128962560, false), (129024000, true), (129269760, false), (129761280, false), (130547712, false), (130940928, false), (131006464, false), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_21 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((1277952 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((1703936 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((851968 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((1277952 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((385024 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((770048 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h21_hdr h21_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h21_hdr h21_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h21_hdr h21_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h21_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (hc2)))

private def p40 : LeafParams :=
  ⟨240123904, 1277952, 1703936, 1703936, 2555904, 770048, 1540096, 284506, 635198, 1654, [(112721920, 119275520, 78742), (119275520, 124518400, 78742), (124518400, 127795200, 483244), (127795200, 129761280, 2378944), (129761280, 130547712, 2378944), (130547712, 130940928, 2378944), (130940928, 131072000, 2378944)]⟩
private theorem h40_hdr : checkLeafHeader p40 = true := by decide
private theorem h40_c0 : checkCells p40 (-131072000) [((-126936064), true), ((-122800128), false), ((-114528256), false), ((-97984512), false), ((-64897024), false), (1277952, false), (1703936, false), (57212928, false), (84967424, false), (98844672, false), (105783296, false), (109252608, false)] 109252608 = true := by decide
private theorem h40_c1 : checkCells p40 109252608 [(110987264, false), (111854592, true), (112721920, true), (114360320, true), (115998720, true), (117637120, true), (119275520, true), (121896960, true), (122552320, false), (123207680, false), (124518400, false), (126156800, false)] 126156800 = true := by decide
private theorem h40_c2 : checkCells p40 126156800 [(126208000, false), (126233600, false), (126259200, true), (126361600, true), (126566400, false), (126976000, false), (127795200, false), (129761280, false), (130547712, false), (130940928, false), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_40 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((1277952 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((1703936 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((1703936 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((2555904 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((770048 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((1540096 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h40_hdr h40_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h40_hdr h40_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h40_hdr h40_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h40_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (hc2)))

private def p68 : LeafParams :=
  ⟨240123904, 2342912, 2555904, 212992, 425984, 192512, 385024, 280464, 650598, 18555, [(112721920, 119275520, 165023), (119275520, 124518400, 297410), (124518400, 127795200, 449171), (127795200, 129761280, 682339), (129761280, 130547712, 877187), (130547712, 130940928, 877187), (130940928, 131072000, 877187)]⟩
private theorem h68_hdr : checkLeafHeader p68 = true := by decide
private theorem h68_c0 : checkCells p68 (-131072000) [((-126902784), true), ((-122733568), false), ((-114395136), false), ((-97718272), false), ((-64364544), false), (2342912, false), (2555904, false), (57638912, false), (85180416, false), (98951168, false), (105836544, false), (109279232, false)] 109279232 = true := by decide
private theorem h68_c1 : checkCells p68 109279232 [(111000576, false), (111861248, false), (112291584, false), (112721920, true), (115998720, false), (117637120, true), (118456320, false), (118865920, false), (119070720, true), (119275520, false), (120586240, true), (121896960, false)] 121896960 = true := by decide
private theorem h68_c2 : checkCells p68 121896960 [(123207680, false), (123863040, false), (124026880, false), (124190720, true), (124518400, true), (124928000, false), (125337600, false), (126156800, false), (126976000, false), (127385600, false), (127590400, true), (127795200, true)] 127795200 = true := by decide
private theorem h68_c3 : checkCells p68 127795200 [(128286720, true), (128778240, false), (129269760, false), (129392640, true), (129515520, true), (129638400, true), (129699840, true), (129761280, true), (129859584, true), (129957888, false), (130154496, false), (130351104, true)] 130351104 = true := by decide
private theorem h68_c4 : checkCells p68 130351104 [(130449408, false), (130498560, false), (130547712, true), (130572288, true), (130596864, false), (130646016, true), (130695168, false), (130744320, false), (130842624, false), (130940928, false), (131006464, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_68 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((2342912 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((2555904 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((212992 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((425984 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((192512 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((385024 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h68_hdr h68_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h68_hdr h68_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h68_hdr h68_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h68_hdr h68_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h68_hdr h68_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h68_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (hc4)))))

private def p82 : LeafParams :=
  ⟨240123904, 1703936, 2129920, 0, 425984, 1155072, 1540096, 282106, 644328, 23312, [(112721920, 119275520, 166387), (119275520, 124518400, 307938), (124518400, 127795200, 499741), (127795200, 129761280, 684945), (129761280, 130547712, 684945), (130547712, 130940928, 684945), (130940928, 131072000, 684945)]⟩
private theorem h82_hdr : checkLeafHeader p82 = true := by decide
private theorem h82_c0 : checkCells p82 (-131072000) [((-126922752), true), ((-122773504), false), ((-114475008), false), ((-97878016), false), ((-64684032), false), (1703936, false), (2129920, false), (57425920, false), (85073920, false), (98897920, false), (105809920, false), (109265920, false)] 109265920 = true := by decide
private theorem h82_c1 : checkCells p82 109265920 [(110993920, false), (112721920, true), (115998720, false), (117637120, false), (118456320, true), (119275520, true), (121896960, true), (122552320, false), (123207680, true), (123863040, true), (124518400, true), (126156800, true)] 126156800 = true := by decide
private theorem h82_c2 : checkCells p82 126156800 [(126976000, true), (127385600, true), (127590400, true), (127795200, true), (128286720, true), (128778240, false), (129269760, false), (129515520, false), (129761280, true), (129859584, true), (129957888, false), (130056192, false)] 130056192 = true := by decide
private theorem h82_c3 : checkCells p82 130056192 [(130154496, false), (130351104, false), (130547712, false), (130744320, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_82 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((1703936 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((2129920 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((425984 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((1155072 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((1540096 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h82_hdr h82_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h82_hdr h82_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h82_hdr h82_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h82_hdr h82_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h82_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (hc3))))

private def p117 : LeafParams :=
  ⟨240123904, 2768896, 2875392, 0, 106496, 192512, 385024, 281817, 650487, 11355, [(112721920, 119275520, 166838), (119275520, 124518400, 305872), (124518400, 127795200, 459045), (127795200, 129761280, 768007), (129761280, 130547712, 1192763), (130547712, 130940928, 1402946), (130940928, 131072000, 1402946)]⟩
private theorem h117_hdr : checkLeafHeader p117 = true := by decide
private theorem h117_c0 : checkCells p117 (-131072000) [((-128980736), true), ((-126889472), false), ((-122706944), false), ((-114341888), false), ((-97611776), false), ((-64151552), false), (2768896, false), (2875392, false), (57798656, false), (85260288, false), (98991104, false), (105856512, false)] 105856512 = true := by decide
private theorem h117_c1 : checkCells p117 105856512 [(109289216, false), (111005568, false), (111863744, false), (112292832, false), (112507376, true), (112721920, false), (115998720, false), (117637120, true), (118456320, false), (118865920, false), (119070720, true), (119275520, false)] 119275520 = true := by decide
private theorem h117_c2 : checkCells p117 119275520 [(120586240, true), (121896960, false), (123207680, false), (123863040, false), (124026880, false), (124190720, true), (124354560, true), (124518400, false), (124928000, false), (125337600, false), (126156800, false), (126976000, false)] 126976000 = true := by decide
private theorem h117_c3 : checkCells p117 126976000 [(127385600, false), (127488000, true), (127590400, true), (127795200, false), (128286720, false), (128778240, false), (129269760, false), (129392640, true), (129515520, true), (129638400, true), (129761280, true), (129957888, false)] 129957888 = true := by decide
private theorem h117_c4 : checkCells p117 129957888 [(130154496, false), (130351104, true), (130449408, true), (130473984, true), (130498560, true), (130510848, true), (130523136, true), (130535424, true), (130547712, true), (130560000, true), (130572288, true), (130596864, true)] 130596864 = true := by decide
private theorem h117_c5 : checkCells p117 130596864 [(130646016, true), (130695168, true), (130744320, true), (130768896, true), (130793472, true), (130818048, true), (130842624, false), (130891776, false), (130940928, false), (131006464, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_117 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((2768896 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((2875392 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((106496 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((192512 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((385024 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h117_hdr h117_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h117_hdr h117_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h117_hdr h117_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h117_hdr h117_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h117_hdr h117_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h117_hdr h117_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h117_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p120 : LeafParams :=
  ⟨240123904, 2555904, 2768896, 212992, 425984, 0, 192512, 281211, 651001, 244, [(112721920, 119275520, 171923), (119275520, 124518400, 293488), (124518400, 127795200, 480147), (127795200, 129761280, 529056), (129761280, 130547712, 748182), (130547712, 130940928, 5694990), (130940928, 131072000, 5694990)]⟩
private theorem h120_hdr : checkLeafHeader p120 = true := by decide
private theorem h120_c0 : checkCells p120 (-131072000) [((-126896128), true), ((-122720256), false), ((-114368512), false), ((-97665024), false), ((-64258048), false), (2555904, false), (2768896, false), (57745408, false), (85233664, false), (98977792, false), (105849856, false), (109285888, false)] 109285888 = true := by decide
private theorem h120_c1 : checkCells p120 109285888 [(111003904, false), (111433408, false), (111862912, false), (112292416, false), (112507168, false), (112721920, false), (115998720, false), (116817920, false), (117637120, false), (118046720, true), (118456320, true), (118865920, true)] 118865920 = true := by decide
private theorem h120_c2 : checkCells p120 118865920 [(119070720, false), (119275520, true), (119930880, false), (120586240, false), (121896960, false), (122552320, false), (122880000, false), (123207680, true), (123535360, true), (123863040, true), (124190720, true), (124272640, false)] 124272640 = true := by decide
private theorem h120_c3 : checkCells p120 124272640 [(124354560, true), (124518400, true), (124928000, false), (125337600, false), (126156800, false), (126976000, false), (127385600, false), (127590400, false), (127692800, true), (127744000, true), (127795200, true), (127856640, true)] 127856640 = true := by decide
private theorem h120_c4 : checkCells p120 127856640 [(127918080, false), (128040960, false), (128286720, true), (128532480, true), (128778240, true), (129024000, false), (129269760, false), (129515520, false), (129761280, false), (130154496, false), (130351104, false), (130354176, false)] 130354176 = true := by decide
private theorem h120_c5 : checkCells p120 130354176 [(130357248, true), (130363392, false), (130375680, false), (130400256, false), (130449408, false), (130547712, false), (130940928, false), (131006464, false), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_120 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((2555904 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((2768896 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((212992 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((425984 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((192512 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h120_hdr h120_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h120_hdr h120_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h120_hdr h120_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h120_hdr h120_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h120_hdr h120_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h120_hdr h120_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h120_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p165 : LeafParams :=
  ⟨240123904, 3168256, 3181568, 0, 106496, 48128, 96256, 343977, 566183, 12314, [(104857600, 112721920, 155458), (112721920, 119275520, 256275), (119275520, 124518400, 386296), (124518400, 127795200, 544331), (127795200, 129761280, 842734), (129761280, 130547712, 1274204), (130547712, 130940928, 1509536), (130940928, 131072000, 1509536)]⟩
private theorem h165_hdr : checkLeafHeader p165 = true := by decide
private theorem h165_c0 : checkCells p165 (-131072000) [((-126876992), false), ((-122681984), false), ((-114291968), false), ((-97511936), false), ((-63951872), false), (3168256, false), (3181568, false), (54019584, false), (79438592, false), (92148096, false), (98502848, false), (101680224, false)] 101680224 = true := by decide
private theorem h165_c1 : checkCells p165 101680224 [(103268912, false), (104063256, false), (104460428, false), (104857600, false), (108789760, false), (110755840, true), (111738880, true), (112230400, false), (112721920, true), (113541120, false), (114360320, false), (115998720, false)] 115998720 = true := by decide
private theorem h165_c2 : checkCells p165 115998720 [(116817920, false), (117637120, false), (118456320, true), (118865920, false), (119275520, false), (119930880, false), (120586240, false), (121896960, false), (122552320, false), (123207680, false), (123863040, true), (124190720, false)] 124190720 = true := by decide
private theorem h165_c3 : checkCells p165 124190720 [(124354560, false), (124518400, false), (124928000, false), (125337600, false), (126156800, false), (126566400, false), (126976000, false), (127385600, true), (127590400, false), (127692800, false), (127795200, false), (128040960, false)] 128040960 = true := by decide
private theorem h165_c4 : checkCells p165 128040960 [(128286720, false), (128778240, false), (129269760, false), (129515520, false), (129638400, false), (129699840, false), (129761280, false), (129957888, false), (130154496, false), (130351104, false), (130449408, false), (130498560, false)] 130498560 = true := by decide
private theorem h165_c5 : checkCells p165 130498560 [(130547712, true), (130596864, true), (130646016, false), (130744320, false), (130842624, false), (130940928, false), (131006464, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_165 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3168256 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3181568 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((106496 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((48128 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((96256 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h165_hdr h165_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h165_hdr h165_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h165_hdr h165_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h165_hdr h165_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h165_hdr h165_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h165_hdr h165_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h165_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p217 : LeafParams :=
  ⟨240123904, 3088384, 3194880, 212992, 425984, 0, 192512, 344014, 565322, 299, [(104857600, 112721920, 152499), (112721920, 119275520, 257645), (119275520, 124518400, 365757), (124518400, 127795200, 559866), (127795200, 129761280, 609279), (129761280, 130547712, 845936), (130547712, 130940928, 6372912), (130940928, 131072000, 6372912)]⟩
private theorem h217_hdr : checkLeafHeader p217 = true := by decide
private theorem h217_c0 : checkCells p217 (-131072000) [((-126879488), true), ((-122686976), false), ((-114301952), false), ((-97531904), false), ((-63991808), false), (3088384, false), (3194880, false), (54026240, false), (79441920, false), (92149760, false), (98503680, false), (101680640, false)] 101680640 = true := by decide
private theorem h217_c1 : checkCells p217 101680640 [(103269120, false), (104063360, false), (104460480, false), (104857600, true), (108789760, false), (109772800, false), (110755840, false), (111738880, true), (112230400, true), (112476160, false), (112721920, false), (113541120, false)] 113541120 = true := by decide
private theorem h217_c2 : checkCells p217 113541120 [(114360320, false), (115998720, false), (116817920, false), (117637120, true), (118046720, true), (118456320, true), (118865920, true), (119070720, false), (119275520, true), (119603200, false), (119930880, false), (120586240, false)] 120586240 = true := by decide
private theorem h217_c3 : checkCells p217 120586240 [(121896960, false), (122552320, false), (122880000, true), (123207680, true), (123535360, true), (123863040, true), (124190720, true), (124272640, false), (124354560, true), (124518400, true), (124928000, false), (125337600, false)] 125337600 = true := by decide
private theorem h217_c4 : checkCells p217 125337600 [(126156800, false), (126976000, false), (127385600, false), (127590400, false), (127692800, true), (127744000, true), (127795200, true), (127856640, true), (127918080, false), (128040960, true), (128286720, true), (128532480, true)] 128532480 = true := by decide
private theorem h217_c5 : checkCells p217 128532480 [(128778240, true), (129024000, false), (129269760, false), (129515520, false), (129761280, false), (130154496, false), (130351104, false), (130375680, true), (130400256, false), (130449408, false), (130547712, false), (130940928, false)] 130940928 = true := by decide
private theorem h217_c6 : checkCells p217 130940928 [(131006464, false), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_217 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3088384 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3194880 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((212992 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((425984 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((192512 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h217_hdr h217_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h217_hdr h217_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h217_hdr h217_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h217_hdr h217_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h217_hdr h217_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h217_hdr h217_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc6 := checkCells_cons_sound h217_hdr h217_c6 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h217_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (intervalNeg_trans hc5 (hc6)))))))

private def p238 : LeafParams :=
  ⟨240123904, 2555904, 2768896, 425984, 638976, 385024, 770048, 284112, 644664, 22639, [(112721920, 119275520, 164687), (119275520, 124518400, 291812), (124518400, 127795200, 450686), (127795200, 129761280, 654829), (129761280, 130547712, 758850), (130547712, 130940928, 758850), (130940928, 131072000, 758850)]⟩
private theorem h238_hdr : checkLeafHeader p238 = true := by decide
private theorem h238_c0 : checkCells p238 (-131072000) [((-128984064), true), ((-126896128), false), ((-122720256), false), ((-114368512), false), ((-97665024), false), ((-64258048), false), (2555904, false), (2768896, false), (57745408, false), (85233664, false), (98977792, false), (105849856, false)] 105849856 = true := by decide
private theorem h238_c1 : checkCells p238 105849856 [(109285888, false), (111003904, false), (111862912, false), (112292416, true), (112721920, true), (115998720, false), (117637120, false), (118456320, false), (118661120, true), (118865920, true), (119275520, true), (120586240, true)] 120586240 = true := by decide
private theorem h238_c2 : checkCells p238 120586240 [(121896960, false), (123207680, false), (123535360, false), (123699200, false), (123863040, true), (124190720, true), (124518400, true), (125337600, true), (126156800, false), (126976000, false), (127180800, true), (127385600, true)] 127385600 = true := by decide
private theorem h238_c3 : checkCells p238 127385600 [(127590400, true), (127795200, true), (128286720, true), (128778240, false), (129024000, true), (129269760, true), (129392640, true), (129515520, true), (129576960, true), (129638400, true), (129669120, true), (129699840, true)] 129699840 = true := by decide
private theorem h238_c4 : checkCells p238 129699840 [(129730560, true), (129761280, true), (129785856, true), (129810432, true), (129859584, true), (129957888, true), (130056192, true), (130154496, true), (130252800, true), (130351104, true), (130400256, true), (130449408, true)] 130449408 = true := by decide
private theorem h238_c5 : checkCells p238 130449408 [(130498560, true), (130523136, true), (130547712, true), (130560000, true), (130572288, true), (130596864, true), (130621440, true), (130646016, true), (130695168, true), (130744320, true), (130793472, true), (130842624, true)] 130842624 = true := by decide
private theorem h238_c6 : checkCells p238 130842624 [(130891776, true), (130940928, false), (130973696, false), (131006464, false), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_238 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((2555904 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((2768896 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((425984 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((638976 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((385024 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((770048 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h238_hdr h238_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h238_hdr h238_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h238_hdr h238_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h238_hdr h238_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h238_hdr h238_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h238_hdr h238_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc6 := checkCells_cons_sound h238_hdr h238_c6 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h238_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (intervalNeg_trans hc5 (hc6)))))))

private def p269 : LeafParams :=
  ⟨240123904, 2981888, 3407872, 1277952, 1703936, 0, 770048, 346950, 556727, 0, [(104857600, 112721920, 145042), (112721920, 119275520, 245003), (119275520, 124518400, 276557), (124518400, 127795200, 276557), (127795200, 129761280, 919818), (129761280, 130547712, 4359667), (130547712, 130940928, 4359667), (130940928, 131072000, 4359667)]⟩
private theorem h269_hdr : checkLeafHeader p269 = true := by decide
private theorem h269_c0 : checkCells p269 (-131072000) [((-126882816), true), ((-122693632), false), ((-114315264), false), ((-97558528), false), ((-64045056), false), (2981888, false), (3407872, false), (54132736, false), (79495168, false), (92176384, false), (98516992, false), (101687296, false)] 101687296 = true := by decide
private theorem h269_c1 : checkCells p269 101687296 [(103272448, false), (104065024, false), (104857600, true), (108789760, true), (110755840, false), (111738880, false), (112230400, true), (112721920, true), (114360320, true), (115998720, false), (117637120, true), (118456320, true)] 118456320 = true := by decide
private theorem h269_c2 : checkCells p269 118456320 [(118865920, true), (119070720, true), (119275520, true), (119439360, true), (119603200, true), (119930880, true), (120586240, true), (121241600, true), (121896960, true), (122552320, true), (123207680, true), (124518400, true)] 124518400 = true := by decide
private theorem h269_c3 : checkCells p269 124518400 [(126156800, true), (126976000, false), (127795200, false), (128778240, false), (128901120, false), (128962560, false), (128977920, false), (128985600, false), (128993280, true), (129024000, true), (129269760, true), (129761280, false)] 129761280 = true := by decide
private theorem h269_c4 : checkCells p269 129761280 [(130547712, false), (130940928, false), (131006464, false), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_269 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((2981888 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3407872 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((1277952 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((1703936 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((770048 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h269_hdr h269_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h269_hdr h269_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h269_hdr h269_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h269_hdr h269_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h269_hdr h269_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h269_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (hc4)))))

private def p280 : LeafParams :=
  ⟨240123904, 2129920, 2555904, 0, 851968, 2310144, 3080192, 294111, 624608, 33967, [(112721920, 119275520, 190367), (119275520, 124518400, 342212), (124518400, 127795200, 482169), (127795200, 129761280, 482169), (129761280, 130547712, 482169), (130547712, 130940928, 482169), (130940928, 131072000, 482169)]⟩
private theorem h280_hdr : checkLeafHeader p280 = true := by decide
private theorem h280_c0 : checkCells p280 (-131072000) [((-126909440), true), ((-122746880), false), ((-114421760), false), ((-97771520), false), ((-64471040), false), (2129920, false), (2555904, false), (57638912, false), (85180416, false), (98951168, false), (105836544, false), (109279232, false)] 109279232 = true := by decide
private theorem h280_c1 : checkCells p280 109279232 [(112721920, true), (115998720, false), (116817920, true), (117637120, true), (119275520, true), (120586240, false), (121241600, false), (121896960, true), (123207680, true), (123863040, true), (124518400, true), (125337600, true)] 125337600 = true := by decide
private theorem h280_c2 : checkCells p280 125337600 [(126156800, false), (126976000, false), (127385600, false), (127795200, true), (128040960, true), (128286720, true), (128778240, true), (129024000, true), (129269760, true), (129515520, true), (129638400, true), (129761280, false)] 129761280 = true := by decide
private theorem h280_c3 : checkCells p280 129761280 [(129957888, false), (130154496, false), (130547712, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_280 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((2129920 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((2555904 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((851968 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((2310144 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((3080192 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h280_hdr h280_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h280_hdr h280_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h280_hdr h280_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h280_hdr h280_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h280_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (hc3))))

private def p313 : LeafParams :=
  ⟨240123904, 0, 1703936, 1703936, 3407872, 4620288, 6160384, 347515, 531899, 63945, [(104857600, 112721920, 187019), (112721920, 119275520, 277650), (119275520, 124518400, 350416), (124518400, 127795200, 350416), (127795200, 129761280, 350416), (129761280, 130547712, 350416), (130547712, 130940928, 350416), (130940928, 131072000, 350416)]⟩
private theorem h313_hdr : checkLeafHeader p313 = true := by decide
private theorem h313_c0 : checkCells p313 (-131072000) [((-122880000), true), ((-114688000), false), ((-98304000), false), ((-65536000), false), (0, false), (1703936, false), (53280768, false), (79069184, false), (91963392, false), (98410496, false), (104857600, true), (105840640, false)] 105840640 = true := by decide
private theorem h313_c1 : checkCells p313 105840640 [(106823680, true), (108789760, true), (112721920, true), (113541120, true), (114360320, true), (115998720, true), (119275520, true), (121896960, true), (124518400, true), (126156800, true), (127795200, true), (128286720, true)] 128286720 = true := by decide
private theorem h313_c2 : checkCells p313 128286720 [(128778240, true), (129761280, true), (130154496, false), (130547712, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_313 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((1703936 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((1703936 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((3407872 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((4620288 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((6160384 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h313_hdr h313_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h313_hdr h313_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h313_hdr h313_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h313_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (hc2)))

private def p320 : LeafParams :=
  ⟨240123904, 1703936, 3407872, 1703936, 3407872, 4620288, 6160384, 370031, 501741, 65252, [(91750400, 104857600, 33282), (104857600, 112721920, 203117), (112721920, 119275520, 292327), (119275520, 124518400, 364939), (124518400, 127795200, 364939), (127795200, 129761280, 364939), (129761280, 130547712, 364939), (130547712, 130940928, 364939), (130940928, 131072000, 364939)]⟩
private theorem h320_hdr : checkLeafHeader p320 = true := by decide
private theorem h320_c0 : checkCells p320 (-131072000) [((-114475008), true), ((-97878016), false), ((-64684032), false), (1703936, false), (3407872, false), (47579136, false), (69664768, false), (91750400, false), (98304000, false), (104857600, true), (105840640, false), (106823680, true)] 106823680 = true := by decide
private theorem h320_c1 : checkCells p320 106823680 [(108789760, false), (112721920, false), (114360320, true), (115998720, false), (119275520, true), (121896960, false), (124518400, true), (126156800, true), (127795200, true), (128778240, true), (129761280, false), (130547712, false)] 130547712 = true := by decide
private theorem h320_c2 : checkCells p320 130547712 [(130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_320 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((1703936 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3407872 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((1703936 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((3407872 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((4620288 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((6160384 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h320_hdr h320_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h320_hdr h320_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h320_hdr h320_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h320_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (hc2)))

private def p326 : LeafParams :=
  ⟨240123904, 0, 1703936, 5111808, 6815744, 1540096, 3080192, 349000, 530804, 0, [(104857600, 112721920, 5647), (112721920, 119275520, 5647), (119275520, 124518400, 474829), (124518400, 127795200, 2011631), (127795200, 129761280, 2011631), (129761280, 130547712, 2011631), (130547712, 130940928, 2011631), (130940928, 131072000, 2011631)]⟩
private theorem h326_hdr : checkLeafHeader p326 = true := by decide
private theorem h326_c0 : checkCells p326 (-131072000) [((-114688000), true), ((-98304000), false), ((-65536000), false), (0, false), (1703936, false), (53280768, false), (79069184, false), (91963392, false), (98410496, false), (104857600, false), (112721920, false), (115998720, false)] 115998720 = true := by decide
private theorem h326_c1 : checkCells p326 115998720 [(119275520, false), (120586240, false), (121241600, false), (121896960, true), (124518400, false), (127795200, false), (129761280, false), (130547712, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_326 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((1703936 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((5111808 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((6815744 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((1540096 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((3080192 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h326_hdr h326_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h326_hdr h326_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h326_hdr hbR (intervalNeg_trans hc0 (hc1))

private def p335 : LeafParams :=
  ⟨240123904, 3407872, 3421184, 0, 106496, 0, 48128, 344730, 565927, 50, [(104857600, 112721920, 155286), (112721920, 119275520, 258280), (119275520, 124518400, 386873), (124518400, 127795200, 565396), (127795200, 129761280, 822458), (129761280, 130547712, 1329149), (130547712, 130940928, 1499475), (130940928, 131072000, 12641984)]⟩
private theorem h335_hdr : checkLeafHeader p335 = true := by decide
private theorem h335_c0 : checkCells p335 (-131072000) [((-126869504), false), ((-122667008), false), ((-114262016), false), ((-97452032), false), ((-63832064), false), (3407872, false), (3421184, false), (54139392, false), (79498496, false), (92178048, false), (98517824, false), (101687712, false)] 101687712 = true := by decide
private theorem h335_c1 : checkCells p335 101687712 [(103272656, false), (104857600, false), (108789760, false), (110755840, false), (111738880, false), (112230400, false), (112721920, false), (114360320, false), (115998720, false), (116817920, false), (117637120, false), (118456320, false)] 118456320 = true := by decide
private theorem h335_c2 : checkCells p335 118456320 [(118865920, false), (119275520, false), (119930880, false), (120586240, false), (121896960, false), (122552320, false), (123207680, false), (123863040, false), (124190720, false), (124518400, false), (124928000, false), (125337600, false)] 125337600 = true := by decide
private theorem h335_c3 : checkCells p335 125337600 [(126156800, false), (126976000, true), (127385600, false), (127590400, false), (127795200, false), (128040960, false), (128286720, false), (128778240, false), (129024000, false), (129269760, false), (129392640, false), (129515520, false)] 129515520 = true := by decide
private theorem h335_c4 : checkCells p335 129515520 [(129638400, false), (129699840, false), (129761280, false), (129957888, false), (130154496, false), (130351104, false), (130547712, false), (130744320, false), (130842624, false), (130891776, false), (130916352, false), (130940928, false)] 130940928 = true := by decide
private theorem h335_c5 : checkCells p335 130940928 [(131072000, false)] 131072000 = true := by decide
theorem s2_leaf_335 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3407872 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3421184 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((106496 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((48128 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h335_hdr h335_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h335_hdr h335_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h335_hdr h335_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h335_hdr h335_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h335_hdr h335_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h335_hdr h335_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h335_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p336 : LeafParams :=
  ⟨240123904, 3407872, 3421184, 0, 106496, 48128, 96256, 344939, 565311, 12312, [(104857600, 112721920, 154649), (112721920, 119275520, 255744), (119275520, 124518400, 386390), (124518400, 127795200, 543974), (127795200, 129761280, 842472), (129761280, 130547712, 1273893), (130547712, 130940928, 1509197), (130940928, 131072000, 1509197)]⟩
private theorem h336_hdr : checkLeafHeader p336 = true := by decide
private theorem h336_c0 : checkCells p336 (-131072000) [((-126869504), false), ((-122667008), false), ((-114262016), false), ((-97452032), false), ((-63832064), false), (3407872, false), (3421184, false), (54139392, false), (79498496, false), (92178048, false), (98517824, false), (101687712, false)] 101687712 = true := by decide
private theorem h336_c1 : checkCells p336 101687712 [(103272656, false), (104065128, false), (104461364, false), (104857600, false), (108789760, false), (110755840, false), (111738880, false), (112230400, false), (112721920, false), (113541120, false), (114360320, false), (115998720, false)] 115998720 = true := by decide
private theorem h336_c2 : checkCells p336 115998720 [(116817920, false), (117637120, false), (118456320, false), (118865920, false), (119275520, false), (119930880, false), (120586240, false), (121896960, false), (122552320, false), (123207680, false), (123863040, true), (124190720, false)] 124190720 = true := by decide
private theorem h336_c3 : checkCells p336 124190720 [(124354560, false), (124518400, false), (124928000, false), (125337600, false), (126156800, false), (126566400, false), (126976000, false), (127385600, false), (127590400, false), (127795200, true), (128286720, true), (128778240, false)] 128778240 = true := by decide
private theorem h336_c4 : checkCells p336 128778240 [(129269760, false), (129515520, false), (129638400, false), (129761280, true), (129957888, false), (130154496, false), (130351104, false), (130449408, false), (130498560, false), (130547712, false), (130596864, false), (130646016, false)] 130646016 = true := by decide
private theorem h336_c5 : checkCells p336 130646016 [(130744320, false), (130842624, false), (130940928, false), (131006464, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_336 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3407872 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3421184 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((106496 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((48128 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((96256 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h336_hdr h336_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h336_hdr h336_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h336_hdr h336_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h336_hdr h336_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h336_hdr h336_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h336_hdr h336_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h336_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p364 : LeafParams :=
  ⟨240123904, 3674112, 3727360, 0, 106496, 0, 192512, 347194, 562546, 12462, [(104857600, 112721920, 155284), (112721920, 119275520, 254810), (119275520, 124518400, 386883), (124518400, 127795200, 538259), (127795200, 129761280, 859653), (129761280, 130547712, 1293822), (130547712, 130940928, 1537589), (130940928, 131072000, 1537589)]⟩
private theorem h364_hdr : checkLeafHeader p364 = true := by decide
private theorem h364_c0 : checkCells p364 (-131072000) [((-128966592), true), ((-126861184), false), ((-122650368), false), ((-114228736), false), ((-97385472), false), ((-63698944), false), (3674112, false), (3727360, false), (54292480, false), (79575040, false), (92216320, false), (98536960, false)] 98536960 = true := by decide
private theorem h364_c1 : checkCells p364 98536960 [(101697280, false), (102487360, false), (103277440, false), (103672480, true), (104067520, true), (104462560, true), (104660080, false), (104857600, false), (108789760, false), (109772800, false), (110755840, true), (111247360, true)] 111247360 = true := by decide
private theorem h364_c2 : checkCells p364 111247360 [(111738880, true), (112230400, true), (112476160, true), (112721920, true), (113541120, true), (114360320, false), (115998720, false), (116817920, false), (117637120, true), (118046720, true), (118456320, true), (118865920, true)] 118865920 = true := by decide
private theorem h364_c3 : checkCells p364 118865920 [(119070720, false), (119275520, true), (119930880, true), (120586240, false), (121896960, false), (122552320, false), (123207680, false), (123863040, true), (124190720, true), (124272640, false), (124354560, true), (124518400, true)] 124518400 = true := by decide
private theorem h364_c4 : checkCells p364 124518400 [(124723200, false), (124928000, false), (125337600, false), (126156800, false), (126566400, false), (126976000, false), (127385600, true), (127590400, false), (127692800, true), (127795200, false), (128286720, true), (128778240, false)] 128778240 = true := by decide
private theorem h364_c5 : checkCells p364 128778240 [(129269760, false), (129515520, false), (129576960, true), (129638400, true), (129699840, true), (129761280, false), (129957888, true), (130154496, false), (130351104, false), (130449408, true), (130473984, true), (130498560, true)] 130498560 = true := by decide
private theorem h364_c6 : checkCells p364 130498560 [(130510848, true), (130523136, true), (130535424, true), (130547712, true), (130560000, true), (130572288, true), (130596864, true), (130646016, true), (130695168, true), (130744320, true), (130768896, true), (130793472, true)] 130793472 = true := by decide
private theorem h364_c7 : checkCells p364 130793472 [(130818048, true), (130842624, false), (130891776, false), (130940928, false), (131006464, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_364 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3674112 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3727360 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((106496 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((192512 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h364_hdr h364_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h364_hdr h364_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h364_hdr h364_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h364_hdr h364_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h364_hdr h364_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h364_hdr h364_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc6 := checkCells_cons_sound h364_hdr h364_c6 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc7 := checkCells_cons_sound h364_hdr h364_c7 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h364_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (intervalNeg_trans hc5 (intervalNeg_trans hc6 (hc7))))))))

private def p402 : LeafParams :=
  ⟨240123904, 3833856, 4046848, 0, 212992, 577536, 770048, 349050, 558139, 18173, [(104857600, 112721920, 152142), (112721920, 119275520, 253022), (119275520, 124518400, 369671), (124518400, 127795200, 556951), (127795200, 129761280, 864919), (129761280, 130547712, 1117273), (130547712, 130940928, 1117273), (130940928, 131072000, 1117273)]⟩
private theorem h402_hdr : checkLeafHeader p402 = true := by decide
private theorem h402_c0 : checkCells p402 (-131072000) [((-126856192), true), ((-122640384), false), ((-114208768), false), ((-97345536), false), ((-63619072), false), (3833856, false), (4046848, false), (54452224, false), (79654912, false), (92256256, false), (98556928, false), (101707264, false)] 101707264 = true := by decide
private theorem h402_c1 : checkCells p402 101707264 [(103282432, false), (104857600, true), (108789760, false), (110755840, false), (111738880, false), (112721920, true), (114360320, true), (115998720, false), (117637120, false), (118456320, false), (119275520, true), (120586240, true)] 120586240 = true := by decide
private theorem h402_c2 : checkCells p402 120586240 [(121896960, false), (123207680, false), (123863040, true), (124518400, true), (125337600, false), (126156800, false), (126976000, false), (127385600, true), (127795200, true), (128286720, false), (128778240, false), (129024000, false)] 129024000 = true := by decide
private theorem h402_c3 : checkCells p402 129024000 [(129269760, true), (129392640, true), (129515520, true), (129638400, true), (129699840, true), (129761280, true), (129859584, true), (129957888, false), (130154496, false), (130351104, false), (130449408, false), (130547712, true)] 130547712 = true := by decide
private theorem h402_c4 : checkCells p402 130547712 [(130596864, false), (130646016, false), (130744320, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_402 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3833856 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((4046848 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((212992 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((577536 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((770048 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h402_hdr h402_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h402_hdr h402_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h402_hdr h402_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h402_hdr h402_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h402_hdr h402_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h402_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (hc4)))))

private def p412 : LeafParams :=
  ⟨240123904, 3620864, 3833856, 0, 425984, 770048, 1155072, 349739, 555299, 25601, [(104857600, 112721920, 150765), (112721920, 119275520, 248480), (119275520, 124518400, 372086), (124518400, 127795200, 559646), (127795200, 129761280, 760654), (129761280, 130547712, 760654), (130547712, 130940928, 760654), (130940928, 131072000, 760654)]⟩
private theorem h412_hdr : checkLeafHeader p412 = true := by decide
private theorem h412_c0 : checkCells p412 (-131072000) [((-128967424), true), ((-126862848), false), ((-122653696), false), ((-114235392), false), ((-97398784), false), ((-63725568), false), (3620864, false), (3833856, false), (54345728, false), (79601664, false), (92229632, false), (98543616, false)] 98543616 = true := by decide
private theorem h412_c1 : checkCells p412 98543616 [(101700608, false), (103279104, false), (103673728, false), (104068352, true), (104462976, true), (104857600, true), (108789760, true), (110755840, false), (111247360, false), (111493120, false), (111738880, true), (112230400, true)] 112230400 = true := by decide
private theorem h412_c2 : checkCells p412 112230400 [(112721920, true), (114360320, true), (115998720, false), (117637120, false), (118046720, false), (118097920, false), (118149120, true), (118251520, true), (118456320, true), (118865920, true), (119275520, true), (120586240, true)] 120586240 = true := by decide
private theorem h412_c3 : checkCells p412 120586240 [(121896960, false), (123207680, false), (123289600, false), (123330560, false), (123371520, true), (123535360, true), (123863040, true), (124190720, true), (124518400, true), (125337600, true), (126156800, false), (126566400, false)] 126566400 = true := by decide
private theorem h412_c4 : checkCells p412 126566400 [(126771200, true), (126976000, true), (127078400, true), (127180800, true), (127283200, true), (127385600, true), (127488000, true), (127590400, true), (127795200, true), (128040960, true), (128286720, false), (128778240, false)] 128778240 = true := by decide
private theorem h412_c5 : checkCells p412 128778240 [(129269760, true), (129515520, true), (129638400, true), (129699840, true), (129761280, true), (129785856, true), (129810432, true), (129859584, true), (129884160, true), (129908736, true), (129933312, true), (129957888, true)] 129957888 = true := by decide
private theorem h412_c6 : checkCells p412 129957888 [(129970176, true), (129982464, true), (129994752, true), (130007040, true), (130019328, true), (130031616, true), (130043904, true), (130056192, true), (130068480, true), (130080768, true), (130093056, true), (130105344, true)] 130105344 = true := by decide
private theorem h412_c7 : checkCells p412 130105344 [(130117632, true), (130129920, true), (130154496, true), (130179072, true), (130203648, true), (130228224, true), (130252800, true), (130301952, true), (130351104, true), (130449408, false), (130547712, false), (130744320, false)] 130744320 = true := by decide
private theorem h412_c8 : checkCells p412 130744320 [(130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_412 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3620864 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3833856 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((425984 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((770048 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((1155072 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h412_hdr h412_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h412_hdr h412_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h412_hdr h412_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h412_hdr h412_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h412_hdr h412_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h412_hdr h412_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc6 := checkCells_cons_sound h412_hdr h412_c6 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc7 := checkCells_cons_sound h412_hdr h412_c7 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc8 := checkCells_cons_sound h412_hdr h412_c8 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h412_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (intervalNeg_trans hc5 (intervalNeg_trans hc6 (intervalNeg_trans hc7 (hc8)))))))))

private def p461 : LeafParams :=
  ⟨240123904, 4792320, 4818944, 0, 212992, 96256, 192512, 356031, 551742, 10647, [(104857600, 112721920, 169945), (112721920, 119275520, 258105), (119275520, 124518400, 369587), (124518400, 127795200, 568963), (127795200, 129761280, 695262), (129761280, 130547712, 1002996), (130547712, 130940928, 3255827), (130940928, 131072000, 3255827)]⟩
private theorem h461_hdr : checkLeafHeader p461 = true := by decide
private theorem h461_c0 : checkCells p461 (-131072000) [((-122580480), true), ((-114088960), false), ((-97105920), false), ((-63139840), false), (4792320, false), (4818944, false), (54838272, false), (79847936, false), (92352768, false), (98605184, false), (101731392, false), (103294496, false)] 103294496 = true := by decide
private theorem h461_c1 : checkCells p461 103294496 [(104076048, false), (104857600, true), (108789760, false), (110755840, false), (112721920, true), (114360320, false), (115998720, false), (117637120, true), (118456320, false), (118865920, false), (119275520, true), (119930880, false)] 119930880 = true := by decide
private theorem h461_c2 : checkCells p461 119930880 [(120586240, false), (121896960, false), (122552320, false), (123207680, false), (123863040, true), (124190720, false), (124518400, true), (125337600, true), (126156800, false), (126976000, false), (127385600, false), (127590400, false)] 127590400 = true := by decide
private theorem h461_c3 : checkCells p461 127590400 [(127795200, false), (128040960, false), (128286720, false), (128778240, false), (129269760, false), (129515520, false), (129638400, false), (129761280, false), (130154496, false), (130351104, false), (130449408, false), (130547712, false)] 130547712 = true := by decide
private theorem h461_c4 : checkCells p461 130547712 [(130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_461 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((4792320 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((4818944 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((212992 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((96256 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((192512 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h461_hdr h461_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h461_hdr h461_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h461_hdr h461_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h461_hdr h461_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h461_hdr h461_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h461_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (hc4)))))

private def p472 : LeafParams :=
  ⟨240123904, 4898816, 4925440, 0, 212992, 96256, 192512, 358430, 548476, 10713, [(104857600, 112721920, 181041), (112721920, 119275520, 257528), (119275520, 124518400, 371052), (124518400, 127795200, 570764), (127795200, 129761280, 698196), (129761280, 130547712, 1006365), (130547712, 130940928, 3254808), (130940928, 131072000, 3254808)]⟩
private theorem h472_hdr : checkLeafHeader p472 = true := by decide
private theorem h472_c0 : checkCells p472 (-131072000) [((-122573824), false), ((-114075648), false), ((-97079296), false), ((-63086592), false), (4898816, false), (4925440, false), (54891520, false), (79874560, false), (92366080, false), (98611840, false), (101734720, false), (103296160, false)] 103296160 = true := by decide
private theorem h472_c1 : checkCells p472 103296160 [(104076880, false), (104857600, false), (108789760, false), (110755840, false), (112721920, false), (114360320, false), (115998720, false), (117637120, false), (118456320, false), (118865920, false), (119275520, true), (119930880, false)] 119930880 = true := by decide
private theorem h472_c2 : checkCells p472 119930880 [(120586240, false), (121896960, false), (122552320, false), (123207680, false), (123863040, false), (124190720, false), (124518400, true), (125337600, true), (126156800, false), (126976000, false), (127385600, false), (127590400, false)] 127590400 = true := by decide
private theorem h472_c3 : checkCells p472 127590400 [(127795200, false), (128040960, false), (128286720, false), (128778240, false), (129269760, false), (129515520, false), (129761280, true), (130154496, false), (130351104, false), (130449408, false), (130547712, false), (130940928, false)] 130940928 = true := by decide
private theorem h472_c4 : checkCells p472 130940928 [(131072000, false)] 131072000 = true := by decide
theorem s2_leaf_472 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((4898816 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((4925440 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((212992 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((96256 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((192512 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h472_hdr h472_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h472_hdr h472_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h472_hdr h472_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h472_hdr h472_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h472_hdr h472_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h472_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (hc4)))))

private def p488 : LeafParams :=
  ⟨240123904, 4685824, 5111808, 425984, 851968, 0, 385024, 385323, 507084, 674, [(91750400, 104857600, 54901), (104857600, 112721920, 213532), (112721920, 119275520, 270403), (119275520, 124518400, 405066), (124518400, 127795200, 437121), (127795200, 129761280, 437121), (129761280, 130547712, 4140903), (130547712, 130940928, 4140903), (130940928, 131072000, 4140903)]⟩
private theorem h488_hdr : checkLeafHeader p488 = true := by decide
private theorem h488_c0 : checkCells p488 (-131072000) [((-122587136), true), ((-114102272), false), ((-97132544), false), ((-63193088), false), (4685824, false), (5111808, false), (48431104, false), (70090752, false), (91750400, false), (98304000, false), (101580800, false), (103219200, true)] 103219200 = true := by decide
private theorem h488_c1 : checkCells p488 103219200 [(104038400, false), (104448000, false), (104857600, false), (108789760, true), (110755840, false), (112721920, true), (114360320, false), (115998720, false), (117637120, true), (118456320, false), (118865920, false), (119275520, true)] 119275520 = true := by decide
private theorem h488_c2 : checkCells p488 119275520 [(119930880, false), (120586240, false), (121896960, false), (123207680, false), (123863040, false), (124190720, false), (124518400, true), (124723200, true), (124928000, false), (125337600, true), (126156800, true), (126976000, true)] 126976000 = true := by decide
private theorem h488_c3 : checkCells p488 126976000 [(127795200, false), (128778240, false), (129269760, false), (129331200, false), (129392640, true), (129515520, false), (129761280, false), (130547712, false), (130940928, false), (131006464, false), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_488 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((4685824 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((5111808 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((425984 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((851968 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((385024 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h488_hdr h488_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h488_hdr h488_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h488_hdr h488_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h488_hdr h488_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h488_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (hc3))))

private def p507 : LeafParams :=
  ⟨240123904, 4259840, 5111808, 0, 851968, 1540096, 2310144, 380954, 506960, 38149, [(91750400, 104857600, 49381), (104857600, 112721920, 178345), (112721920, 119275520, 277493), (119275520, 124518400, 411524), (124518400, 127795200, 559256), (127795200, 129761280, 559256), (129761280, 130547712, 559256), (130547712, 130940928, 559256), (130940928, 131072000, 559256)]⟩
private theorem h507_hdr : checkLeafHeader p507 = true := by decide
private theorem h507_c0 : checkCells p507 (-131072000) [((-126842880), true), ((-122613760), true), ((-114155520), false), ((-97239040), false), ((-63406080), false), (4259840, false), (5111808, false), (48431104, false), (70090752, false), (91750400, false), (98304000, false), (101580800, false)] 101580800 = true := by decide
private theorem h507_c1 : checkCells p507 101580800 [(102400000, false), (103219200, true), (103628800, true), (104038400, true), (104857600, true), (108789760, true), (109772800, false), (110755840, true), (111738880, true), (112721920, true), (114360320, true), (115998720, false)] 115998720 = true := by decide
private theorem h507_c2 : checkCells p507 115998720 [(116817920, false), (117637120, true), (118456320, true), (119275520, true), (120586240, true), (121896960, false), (122552320, true), (123207680, true), (123863040, true), (124190720, true), (124518400, true), (125337600, true)] 125337600 = true := by decide
private theorem h507_c3 : checkCells p507 125337600 [(126156800, false), (126976000, true), (127385600, true), (127795200, true), (128040960, true), (128286720, true), (128532480, true), (128778240, true), (128901120, true), (129024000, true), (129146880, true), (129269760, true)] 129269760 = true := by decide
private theorem h507_c4 : checkCells p507 129269760 [(129392640, true), (129515520, true), (129638400, true), (129761280, true), (129859584, true), (129957888, false), (130154496, false), (130547712, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_507 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((4259840 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((5111808 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((851968 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((1540096 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((2310144 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h507_hdr h507_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h507_hdr h507_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h507_hdr h507_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h507_hdr h507_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h507_hdr h507_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h507_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (hc4)))))

private def p534 : LeafParams :=
  ⟨240123904, 5963776, 6815744, 0, 851968, 770048, 1540096, 407103, 473296, 38692, [(91750400, 104857600, 93548), (104857600, 112721920, 202501), (112721920, 119275520, 291380), (119275520, 124518400, 412517), (124518400, 127795200, 549339), (127795200, 129761280, 584062), (129761280, 130547712, 584062), (130547712, 130940928, 584062), (130940928, 131072000, 584062)]⟩
private theorem h534_hdr : checkLeafHeader p534 = true := by decide
private theorem h534_c0 : checkCells p534 (-131072000) [((-122507264), true), ((-113942528), true), ((-96813056), false), ((-62554112), false), (5963776, false), (6815744, false), (49283072, false), (70516736, false), (91750400, false), (98304000, false), (101580800, false), (103219200, false)] 103219200 = true := by decide
private theorem h534_c1 : checkCells p534 103219200 [(104857600, true), (106823680, true), (108789760, false), (110755840, false), (111738880, true), (112721920, true), (114360320, true), (115998720, false), (117637120, false), (118456320, true), (119275520, true), (120586240, true)] 120586240 = true := by decide
private theorem h534_c2 : checkCells p534 120586240 [(121896960, false), (123207680, true), (123863040, true), (124518400, true), (125337600, true), (126156800, false), (126976000, true), (127385600, true), (127795200, true), (128040960, true), (128286720, true), (128778240, true)] 128778240 = true := by decide
private theorem h534_c3 : checkCells p534 128778240 [(129024000, true), (129269760, true), (129515520, true), (129761280, false), (129957888, false), (130154496, false), (130547712, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_534 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((5963776 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((6815744 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((851968 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((770048 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((1540096 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h534_hdr h534_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h534_hdr h534_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h534_hdr h534_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h534_hdr h534_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h534_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (hc3))))

private def p605 : LeafParams :=
  ⟨240123904, 0, 27262976, 27262976, 54525952, 0, 6160384, 442433, 365614, 0, [(104857600, 112721920, 21056), (112721920, 119275520, 707964), (119275520, 124518400, 1725462), (124518400, 127795200, 1725462), (127795200, 129761280, 1725462), (129761280, 130547712, 1725462), (130547712, 130940928, 1725462), (130940928, 131072000, 1725462)]⟩
private theorem h605_hdr : checkLeafHeader p605 = true := by decide
private theorem h605_c0 : checkCells p605 (-131072000) [((-65536000), true), ((-32768000), true), (0, false), (27262976, false), (66060288, false), (104857600, false), (112721920, true), (119275520, true), (124518400, false), (127795200, false), (129761280, false), (130547712, false)] 130547712 = true := by decide
private theorem h605_c1 : checkCells p605 130547712 [(130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_605 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((27262976 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((27262976 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((54525952 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((6160384 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h605_hdr h605_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h605_hdr h605_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h605_hdr hbR (intervalNeg_trans hc0 (hc1))

end Erdos1038.Stage2Cert17
