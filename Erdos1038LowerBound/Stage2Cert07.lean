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
# Stage 2 Pure-Kernel Leaf Certificates — Shard 07

Verifies 26 Stage-2 leaves (1398 adaptive `t`-cells) using pure-kernel `by decide`.
-/

@[expose] public section

open scoped Real
open Polynomial Erdos1038.Canonical Erdos1038.CellEval

namespace Erdos1038.Stage2Cert07

private def p2 : LeafParams :=
  ⟨240123904, 425984, 851968, 425984, 851968, 0, 770048, 210624, 737564, 22944, [(119275520, 124518400, 191298), (124518400, 127795200, 342744), (127795200, 129761280, 489718), (129761280, 130547712, 530124), (130547712, 130940928, 530124), (130940928, 131072000, 530124)]⟩
private theorem h2_hdr : checkLeafHeader p2 = true := by decide
private theorem h2_c0 : checkCells p2 (-131072000) [((-122853376), true), ((-114634752), false), ((-98197504), false), ((-65323008), false), (425984, false), (851968, false), (60063744, false), (89669632, false), (104472576, false), (111874048, false), (115574784, false), (117425152, false)] 117425152 = true := by decide
private theorem h2_c1 : checkCells p2 117425152 [(119275520, false), (121896960, false), (123207680, false), (124518400, true), (126156800, true), (126976000, false), (127795200, true), (128286720, false), (128778240, false), (129269760, false), (129761280, true), (129957888, false)] 129957888 = true := by decide
private theorem h2_c2 : checkCells p2 129957888 [(130154496, false), (130351104, false), (130547712, false), (130744320, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_2 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((425984 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((851968 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((425984 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((851968 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((770048 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h2_hdr h2_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h2_hdr h2_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h2_hdr h2_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h2_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (hc2)))

private def p10 : LeafParams :=
  ⟨240123904, 1277952, 1703936, 0, 212992, 385024, 770048, 274685, 655773, 16195, [(112721920, 119275520, 167277), (119275520, 124518400, 296054), (124518400, 127795200, 475327), (127795200, 129761280, 758239), (129761280, 130547712, 988390), (130547712, 130940928, 988390), (130940928, 131072000, 988390)]⟩
private theorem h10_hdr : checkLeafHeader p10 = true := by decide
private theorem h10_c0 : checkCells p10 (-131072000) [((-126936064), true), ((-122800128), false), ((-114528256), false), ((-97984512), false), ((-64897024), false), (1277952, false), (1703936, false), (57212928, false), (84967424, false), (98844672, false), (105783296, false), (109252608, false)] 109252608 = true := by decide
private theorem h10_c1 : checkCells p10 109252608 [(110987264, false), (112721920, true), (115998720, false), (117637120, false), (118456320, false), (119275520, true), (120586240, false), (121896960, false), (123207680, false), (123863040, true), (124518400, true), (125337600, false)] 125337600 = true := by decide
private theorem h10_c2 : checkCells p10 125337600 [(126156800, false), (126976000, false), (127385600, true), (127795200, true), (128286720, false), (128778240, false), (129024000, false), (129269760, true), (129392640, true), (129515520, true), (129576960, true), (129638400, true)] 129638400 = true := by decide
private theorem h10_c3 : checkCells p10 129638400 [(129699840, true), (129761280, true), (129859584, true), (129957888, false), (130154496, false), (130351104, true), (130449408, false), (130547712, true), (130596864, true), (130646016, false), (130744320, false), (130940928, false)] 130940928 = true := by decide
private theorem h10_c4 : checkCells p10 130940928 [(131072000, false)] 131072000 = true := by decide
theorem s2_leaf_10 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((1277952 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((1703936 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((212992 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((385024 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((770048 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h10_hdr h10_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h10_hdr h10_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h10_hdr h10_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h10_hdr h10_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h10_hdr h10_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h10_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (hc4)))))

private def p28 : LeafParams :=
  ⟨240123904, 0, 851968, 851968, 1703936, 1540096, 3080192, 220542, 718053, 35132, [(119275520, 124518400, 220896), (124518400, 127795200, 348741), (127795200, 129761280, 348741), (129761280, 130547712, 348741), (130547712, 130940928, 348741), (130940928, 131072000, 348741)]⟩
private theorem h28_hdr : checkLeafHeader p28 = true := by decide
private theorem h28_c0 : checkCells p28 (-131072000) [((-126976000), true), ((-122880000), false), ((-114688000), false), ((-98304000), false), ((-65536000), false), (0, false), (851968, false), (60063744, false), (89669632, false), (104472576, false), (111874048, false), (115574784, false)] 115574784 = true := by decide
private theorem h28_c1 : checkCells p28 115574784 [(117425152, true), (118350336, true), (119275520, true), (120586240, false), (121241600, false), (121896960, true), (123207680, true), (123863040, true), (124518400, true), (125337600, true), (126156800, false), (126976000, false)] 126976000 = true := by decide
private theorem h28_c2 : checkCells p28 126976000 [(127795200, true), (128286720, true), (128778240, true), (129269760, true), (129515520, true), (129638400, true), (129761280, true), (129859584, true), (129957888, true), (130154496, true), (130351104, true), (130547712, true)] 130547712 = true := by decide
private theorem h28_c3 : checkCells p28 130547712 [(130744320, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_28 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((851968 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((851968 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((1703936 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((1540096 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((3080192 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h28_hdr h28_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h28_hdr h28_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h28_hdr h28_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h28_hdr h28_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h28_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (hc3))))

private def p93 : LeafParams :=
  ⟨240123904, 2129920, 2555904, 851968, 1277952, 0, 385024, 279002, 651681, 0, [(112721920, 119275520, 157067), (119275520, 124518400, 301133), (124518400, 127795200, 338143), (127795200, 129761280, 338143), (129761280, 130547712, 3589235), (130547712, 130940928, 3589235), (130940928, 131072000, 3589235)]⟩
private theorem h93_hdr : checkLeafHeader p93 = true := by decide
private theorem h93_c0 : checkCells p93 (-131072000) [((-122746880), true), ((-114421760), false), ((-97771520), false), ((-64471040), false), (2129920, false), (2555904, false), (57638912, false), (85180416, false), (98951168, false), (105836544, false), (109279232, false), (111000576, false)] 111000576 = true := by decide
private theorem h93_c1 : checkCells p93 111000576 [(112721920, false), (115998720, false), (117637120, false), (118456320, false), (118865920, false), (119275520, false), (120586240, false), (121896960, false), (123207680, false), (123863040, false), (124190720, false), (124518400, false)] 124518400 = true := by decide
private theorem h93_c2 : checkCells p93 124518400 [(124928000, true), (125337600, false), (126156800, false), (126976000, false), (127795200, false), (128778240, false), (129269760, false), (129331200, false), (129392640, true), (129515520, false), (129761280, false), (130547712, false)] 130547712 = true := by decide
private theorem h93_c3 : checkCells p93 130547712 [(130940928, false), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_93 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((2129920 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((2555904 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((851968 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((1277952 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((385024 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h93_hdr h93_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h93_hdr h93_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h93_hdr h93_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h93_hdr h93_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h93_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (hc3))))

private def p126 : LeafParams :=
  ⟨240123904, 2555904, 2768896, 0, 212992, 385024, 481280, 281503, 649893, 15900, [(112721920, 119275520, 167533), (119275520, 124518400, 300027), (124518400, 127795200, 463458), (127795200, 129761280, 744512), (129761280, 130547712, 957209), (130547712, 130940928, 957209), (130940928, 131072000, 957209)]⟩
private theorem h126_hdr : checkLeafHeader p126 = true := by decide
private theorem h126_c0 : checkCells p126 (-131072000) [((-126896128), true), ((-122720256), false), ((-114368512), false), ((-97665024), false), ((-64258048), false), (2555904, false), (2768896, false), (57745408, false), (85233664, false), (98977792, false), (105849856, false), (109285888, false)] 109285888 = true := by decide
private theorem h126_c1 : checkCells p126 109285888 [(111003904, false), (111862912, false), (112077664, false), (112292416, true), (112721920, true), (115998720, false), (117637120, false), (118456320, false), (118661120, false), (118865920, true), (119275520, true), (120586240, true)] 120586240 = true := by decide
private theorem h126_c2 : checkCells p126 120586240 [(121896960, false), (123207680, false), (123863040, false), (124026880, false), (124190720, true), (124518400, true), (125337600, true), (126156800, false), (126976000, false), (127180800, false), (127283200, false), (127385600, true)] 127385600 = true := by decide
private theorem h126_c3 : checkCells p126 127385600 [(127590400, true), (127795200, false), (128286720, false), (128778240, false), (129269760, false), (129515520, true), (129638400, true), (129699840, true), (129761280, true), (129859584, true), (129957888, false), (130154496, false)] 130154496 = true := by decide
private theorem h126_c4 : checkCells p126 130154496 [(130351104, true), (130449408, false), (130498560, false), (130523136, false), (130547712, false), (130572288, false), (130596864, false), (130646016, false), (130744320, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_126 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((2555904 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((2768896 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((212992 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((385024 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((481280 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h126_hdr h126_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h126_hdr h126_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h126_hdr h126_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h126_hdr h126_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h126_hdr h126_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h126_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (hc4)))))

private def p138 : LeafParams :=
  ⟨240123904, 3008512, 3021824, 0, 106496, 48128, 96256, 343284, 566835, 12315, [(104857600, 112721920, 155858), (112721920, 119275520, 256664), (119275520, 124518400, 385978), (124518400, 127795200, 544599), (127795200, 129761280, 842859), (129761280, 130547712, 1274329), (130547712, 130940928, 1509662), (130940928, 131072000, 1509662)]⟩
private theorem h138_hdr : checkLeafHeader p138 = true := by decide
private theorem h138_c0 : checkCells p138 (-131072000) [((-126881984), false), ((-122691968), false), ((-114311936), false), ((-97551872), false), ((-64031744), false), (3008512, false), (3021824, false), (53939712, false), (79398656, false), (92128128, false), (98492864, false), (101675232, false)] 101675232 = true := by decide
private theorem h138_c1 : checkCells p138 101675232 [(103266416, true), (103664212, false), (104062008, false), (104459804, true), (104857600, true), (108789760, false), (110755840, true), (111738880, true), (112230400, false), (112721920, true), (113541120, false), (114360320, false)] 114360320 = true := by decide
private theorem h138_c2 : checkCells p138 114360320 [(115998720, false), (116817920, false), (117637120, false), (118456320, true), (118865920, false), (119275520, true), (119930880, false), (120586240, false), (121896960, false), (122552320, false), (123207680, false), (123535360, false)] 123535360 = true := by decide
private theorem h138_c3 : checkCells p138 123535360 [(123863040, true), (124190720, true), (124354560, false), (124518400, false), (124928000, false), (125337600, false), (126156800, false), (126566400, false), (126976000, true), (127385600, true), (127590400, false), (127692800, false)] 127692800 = true := by decide
private theorem h138_c4 : checkCells p138 127692800 [(127795200, false), (128040960, false), (128286720, false), (128778240, false), (129269760, false), (129515520, false), (129638400, false), (129699840, false), (129761280, false), (129957888, false), (130154496, false), (130351104, false)] 130351104 = true := by decide
private theorem h138_c5 : checkCells p138 130351104 [(130449408, false), (130498560, false), (130547712, true), (130572288, false), (130596864, false), (130646016, false), (130744320, false), (130842624, false), (130940928, false), (131006464, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_138 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3008512 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3021824 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((106496 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((48128 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((96256 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h138_hdr h138_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h138_hdr h138_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h138_hdr h138_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h138_hdr h138_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h138_hdr h138_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h138_hdr h138_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h138_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p146 : LeafParams :=
  ⟨240123904, 3061760, 3075072, 0, 106496, 48128, 96256, 343516, 566616, 12315, [(104857600, 112721920, 155725), (112721920, 119275520, 256541), (119275520, 124518400, 386073), (124518400, 127795200, 544516), (127795200, 129761280, 842820), (129761280, 130547712, 1274290), (130547712, 130940928, 1509623), (130940928, 131072000, 1509623)]⟩
private theorem h146_hdr : checkLeafHeader p146 = true := by decide
private theorem h146_c0 : checkCells p146 (-131072000) [((-126880320), false), ((-122688640), false), ((-114305280), false), ((-97538560), false), ((-64005120), false), (3061760, false), (3075072, false), (53966336, false), (79411968, false), (92134784, false), (98496192, false), (101676896, false)] 101676896 = true := by decide
private theorem h146_c1 : checkCells p146 101676896 [(103267248, false), (104062424, true), (104460012, false), (104857600, false), (108789760, false), (110755840, true), (111738880, true), (112230400, false), (112721920, true), (113541120, false), (114360320, false), (115998720, false)] 115998720 = true := by decide
private theorem h146_c2 : checkCells p146 115998720 [(116817920, false), (117637120, false), (118456320, true), (118865920, false), (119275520, true), (119930880, false), (120586240, false), (121896960, false), (122552320, false), (123207680, false), (123535360, false), (123863040, false)] 123863040 = true := by decide
private theorem h146_c3 : checkCells p146 123863040 [(124190720, true), (124354560, false), (124518400, false), (124928000, false), (125337600, false), (126156800, false), (126566400, false), (126976000, false), (127385600, true), (127590400, false), (127692800, false), (127795200, false)] 127795200 = true := by decide
private theorem h146_c4 : checkCells p146 127795200 [(128040960, false), (128286720, false), (128778240, false), (129269760, false), (129515520, false), (129638400, false), (129699840, false), (129761280, false), (129957888, false), (130154496, false), (130351104, false), (130449408, false)] 130449408 = true := by decide
private theorem h146_c5 : checkCells p146 130449408 [(130498560, false), (130547712, true), (130596864, true), (130646016, false), (130744320, false), (130842624, false), (130940928, false), (131006464, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_146 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3061760 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3075072 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((106496 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((48128 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((96256 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h146_hdr h146_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h146_hdr h146_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h146_hdr h146_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h146_hdr h146_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h146_hdr h146_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h146_hdr h146_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h146_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p188 : LeafParams :=
  ⟨240123904, 3288064, 3301376, 0, 106496, 0, 48128, 344217, 566409, 50, [(104857600, 112721920, 155559), (112721920, 119275520, 258831), (119275520, 124518400, 386144), (124518400, 127795200, 565824), (127795200, 129761280, 822645), (129761280, 130547712, 1329295), (130547712, 130940928, 1499635), (130940928, 131072000, 12643393)]⟩
private theorem h188_hdr : checkLeafHeader p188 = true := by decide
private theorem h188_c0 : checkCells p188 (-131072000) [((-126873248), false), ((-122674496), false), ((-114276992), false), ((-97481984), false), ((-63891968), false), (3288064, false), (3301376, false), (54079488, false), (79468544, false), (92163072, false), (98510336, false), (101683968, false)] 101683968 = true := by decide
private theorem h188_c1 : checkCells p188 101683968 [(103270784, false), (104064192, false), (104460896, false), (104857600, false), (108789760, false), (110755840, false), (111738880, false), (112230400, false), (112721920, false), (114360320, false), (115998720, false), (116817920, false)] 116817920 = true := by decide
private theorem h188_c2 : checkCells p188 116817920 [(117637120, false), (118456320, false), (118865920, false), (119275520, false), (119930880, false), (120586240, false), (121896960, false), (122552320, false), (123207680, false), (123863040, false), (124190720, false), (124518400, false)] 124518400 = true := by decide
private theorem h188_c3 : checkCells p188 124518400 [(124928000, false), (125337600, false), (126156800, false), (126566400, false), (126976000, false), (127385600, false), (127590400, false), (127795200, true), (128040960, false), (128286720, false), (128778240, false), (129024000, false)] 129024000 = true := by decide
private theorem h188_c4 : checkCells p188 129024000 [(129269760, false), (129392640, false), (129515520, false), (129638400, false), (129699840, false), (129761280, false), (129957888, false), (130154496, false), (130351104, false), (130547712, false), (130744320, false), (130842624, false)] 130842624 = true := by decide
private theorem h188_c5 : checkCells p188 130842624 [(130891776, false), (130916352, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_188 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3288064 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3301376 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((106496 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((48128 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h188_hdr h188_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h188_hdr h188_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h188_hdr h188_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h188_hdr h188_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h188_hdr h188_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h188_hdr h188_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h188_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p202 : LeafParams :=
  ⟨240123904, 3367936, 3381248, 0, 106496, 48128, 96256, 344809, 565414, 12313, [(104857600, 112721920, 154870), (112721920, 119275520, 255833), (119275520, 124518400, 386495), (124518400, 127795200, 544036), (127795200, 129761280, 842555), (129761280, 130547712, 1274006), (130547712, 130940928, 1509326), (130940928, 131072000, 1509326)]⟩
private theorem h202_hdr : checkLeafHeader p202 = true := by decide
private theorem h202_c0 : checkCells p202 (-131072000) [((-126870752), false), ((-122669504), false), ((-114267008), false), ((-97462016), false), ((-63852032), false), (3367936, false), (3381248, false), (54119424, false), (79488512, false), (92173056, false), (98515328, false), (101686464, false)] 101686464 = true := by decide
private theorem h202_c1 : checkCells p202 101686464 [(103272032, false), (104064816, false), (104461208, false), (104857600, false), (108789760, false), (110755840, true), (111738880, false), (112230400, false), (112721920, false), (113541120, false), (114360320, false), (115998720, false)] 115998720 = true := by decide
private theorem h202_c2 : checkCells p202 115998720 [(116817920, false), (117637120, false), (118456320, false), (118865920, false), (119275520, false), (119930880, false), (120586240, false), (121896960, false), (122552320, false), (123207680, false), (123863040, true), (124190720, false)] 124190720 = true := by decide
private theorem h202_c3 : checkCells p202 124190720 [(124354560, false), (124518400, false), (124928000, false), (125337600, false), (126156800, false), (126566400, false), (126976000, false), (127385600, false), (127590400, false), (127795200, true), (128286720, true), (128778240, false)] 128778240 = true := by decide
private theorem h202_c4 : checkCells p202 128778240 [(129269760, false), (129515520, false), (129638400, false), (129761280, true), (129957888, false), (130154496, false), (130351104, false), (130449408, false), (130498560, false), (130547712, true), (130596864, false), (130646016, false)] 130646016 = true := by decide
private theorem h202_c5 : checkCells p202 130646016 [(130744320, false), (130842624, false), (130940928, false), (131006464, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_202 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3367936 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3381248 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((106496 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((48128 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((96256 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h202_hdr h202_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h202_hdr h202_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h202_hdr h202_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h202_hdr h202_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h202_hdr h202_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h202_hdr h202_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h202_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p244 : LeafParams :=
  ⟨240123904, 3194880, 3407872, 425984, 638976, 0, 192512, 345099, 563908, 0, [(104857600, 112721920, 154431), (112721920, 119275520, 258780), (119275520, 124518400, 366761), (124518400, 127795200, 560729), (127795200, 129761280, 608093), (129761280, 130547712, 839253), (130547712, 130940928, 6485464), (130940928, 131072000, 6485464)]⟩
private theorem h244_hdr : checkLeafHeader p244 = true := by decide
private theorem h244_c0 : checkCells p244 (-131072000) [((-122680320), true), ((-114288640), false), ((-97505280), false), ((-63938560), false), (3194880, false), (3407872, false), (54132736, false), (79495168, false), (92176384, false), (98516992, false), (101687296, false), (103272448, false)] 103272448 = true := by decide
private theorem h244_c1 : checkCells p244 103272448 [(104065024, false), (104461312, false), (104857600, false), (108789760, false), (110755840, false), (111738880, false), (112721920, true), (114360320, false), (115998720, false), (117637120, false), (118456320, false), (118865920, false)] 118865920 = true := by decide
private theorem h244_c2 : checkCells p244 118865920 [(119275520, false), (119930880, false), (120586240, false), (121896960, false), (123207680, true), (123863040, false), (124190720, false), (124518400, false), (125337600, false), (126156800, false), (126976000, false), (127385600, false)] 127385600 = true := by decide
private theorem h244_c3 : checkCells p244 127385600 [(127590400, false), (127795200, false), (128040960, false), (128286720, false), (128778240, false), (129269760, false), (129761280, false), (130154496, false), (130351104, false), (130449408, false), (130547712, false), (130940928, false)] 130940928 = true := by decide
private theorem h244_c4 : checkCells p244 130940928 [(131006464, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_244 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3194880 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3407872 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((425984 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((638976 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((192512 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h244_hdr h244_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h244_hdr h244_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h244_hdr h244_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h244_hdr h244_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h244_hdr h244_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h244_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (hc4)))))

private def p253 : LeafParams :=
  ⟨240123904, 2555904, 2981888, 0, 425984, 1155072, 1540096, 344854, 559039, 25918, [(104857600, 112721920, 149570), (112721920, 119275520, 247081), (119275520, 124518400, 377893), (124518400, 127795200, 576597), (127795200, 129761280, 773212), (129761280, 130547712, 773212), (130547712, 130940928, 773212), (130940928, 131072000, 773212)]⟩
private theorem h253_hdr : checkLeafHeader p253 = true := by decide
private theorem h253_c0 : checkCells p253 (-131072000) [((-130028032), true), ((-128984064), true), ((-126896128), false), ((-122720256), false), ((-114368512), false), ((-97665024), false), ((-64258048), false), (2555904, false), (2981888, false), (53919744, false), (79388672, false), (92123136, false)] 92123136 = true := by decide
private theorem h253_c1 : checkCells p253 92123136 [(98490368, false), (101673984, false), (103265792, false), (104061696, true), (104459648, true), (104857600, true), (108789760, true), (110755840, false), (111001600, false), (111247360, true), (111493120, true), (111738880, true)] 111738880 = true := by decide
private theorem h253_c2 : checkCells p253 111738880 [(112230400, true), (112721920, true), (114360320, true), (115998720, false), (117637120, false), (117688320, false), (117739520, true), (117841920, true), (118046720, true), (118456320, true), (119275520, true), (120586240, true)] 120586240 = true := by decide
private theorem h253_c3 : checkCells p253 120586240 [(121896960, false), (122552320, false), (122880000, false), (122961920, false), (123043840, true), (123207680, true), (123535360, true), (123863040, true), (124518400, true), (125337600, false), (126156800, false), (126361600, true)] 126361600 = true := by decide
private theorem h253_c4 : checkCells p253 126361600 [(126566400, true), (126771200, true), (126873600, true), (126976000, true), (127027200, true), (127078400, true), (127129600, true), (127180800, true), (127283200, true), (127385600, true), (127488000, true), (127590400, true)] 127590400 = true := by decide
private theorem h253_c5 : checkCells p253 127590400 [(127795200, true), (128040960, true), (128286720, false), (128778240, false), (129269760, true), (129515520, true), (129638400, true), (129699840, true), (129761280, true), (129785856, true), (129810432, true), (129859584, true)] 129859584 = true := by decide
private theorem h253_c6 : checkCells p253 129859584 [(129884160, true), (129908736, true), (129933312, true), (129945600, true), (129957888, true), (129970176, true), (129982464, true), (129994752, true), (130007040, true), (130019328, true), (130031616, true), (130043904, true)] 130043904 = true := by decide
private theorem h253_c7 : checkCells p253 130043904 [(130056192, true), (130068480, true), (130080768, true), (130093056, true), (130105344, true), (130117632, true), (130129920, true), (130154496, true), (130179072, true), (130203648, true), (130228224, true), (130252800, true)] 130252800 = true := by decide
private theorem h253_c8 : checkCells p253 130252800 [(130301952, true), (130351104, true), (130449408, false), (130547712, false), (130744320, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_253 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((2555904 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((2981888 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((425984 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((1155072 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((1540096 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h253_hdr h253_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h253_hdr h253_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h253_hdr h253_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h253_hdr h253_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h253_hdr h253_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h253_hdr h253_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc6 := checkCells_cons_sound h253_hdr h253_c6 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc7 := checkCells_cons_sound h253_hdr h253_c7 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc8 := checkCells_cons_sound h253_hdr h253_c8 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h253_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (intervalNeg_trans hc5 (intervalNeg_trans hc6 (intervalNeg_trans hc7 (hc8)))))))))

private def p272 : LeafParams :=
  ⟨240123904, 2981888, 3407872, 851968, 1277952, 770048, 1540096, 348858, 552123, 36231, [(104857600, 112721920, 147110), (112721920, 119275520, 242583), (119275520, 124518400, 357892), (124518400, 127795200, 498528), (127795200, 129761280, 602164), (129761280, 130547712, 602164), (130547712, 130940928, 602164), (130940928, 131072000, 602164)]⟩
private theorem h272_hdr : checkLeafHeader p272 = true := by decide
private theorem h272_c0 : checkCells p272 (-131072000) [((-128977408), true), ((-126882816), false), ((-122693632), false), ((-114315264), false), ((-97558528), false), ((-64045056), false), (2981888, false), (3407872, false), (54132736, false), (79495168, false), (92176384, false), (98516992, false)] 98516992 = true := by decide
private theorem h272_c1 : checkCells p272 98516992 [(101687296, false), (103272448, false), (104065024, true), (104461312, true), (104857600, true), (108789760, true), (110755840, false), (111247360, true), (111738880, true), (112230400, true), (112721920, true), (114360320, true)] 114360320 = true := by decide
private theorem h272_c2 : checkCells p272 114360320 [(115998720, false), (117637120, false), (117841920, true), (118046720, true), (118456320, true), (118865920, true), (119275520, true), (120586240, true), (121896960, false), (122552320, false), (122880000, false), (123043840, true)] 123043840 = true := by decide
private theorem h272_c3 : checkCells p272 123043840 [(123207680, true), (123535360, true), (123863040, true), (124190720, true), (124518400, true), (125337600, true), (126156800, false), (126566400, true), (126976000, true), (127180800, true), (127283200, true), (127385600, true)] 127385600 = true := by decide
private theorem h272_c4 : checkCells p272 127385600 [(127488000, true), (127590400, true), (127692800, true), (127795200, true), (127918080, true), (128040960, true), (128286720, true), (128778240, true), (129269760, true), (129515520, true), (129638400, true), (129699840, true)] 129699840 = true := by decide
private theorem h272_c5 : checkCells p272 129699840 [(129730560, true), (129761280, true), (129785856, true), (129810432, true), (129859584, true), (129908736, true), (129957888, true), (130007040, true), (130056192, true), (130105344, true), (130154496, true), (130203648, true)] 130203648 = true := by decide
private theorem h272_c6 : checkCells p272 130203648 [(130252800, true), (130301952, true), (130351104, true), (130400256, true), (130449408, true), (130498560, true), (130547712, true), (130596864, true), (130646016, true), (130744320, true), (130842624, true), (130940928, true)] 130940928 = true := by decide
private theorem h272_c7 : checkCells p272 130940928 [(131006464, true), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_272 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((2981888 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3407872 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((851968 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((1277952 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((770048 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((1540096 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h272_hdr h272_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h272_hdr h272_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h272_hdr h272_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h272_hdr h272_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h272_hdr h272_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h272_hdr h272_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc6 := checkCells_cons_sound h272_hdr h272_c6 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc7 := checkCells_cons_sound h272_hdr h272_c7 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h272_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (intervalNeg_trans hc5 (intervalNeg_trans hc6 (hc7))))))))

private def p306 : LeafParams :=
  ⟨240123904, 2555904, 3407872, 2555904, 3407872, 1540096, 3080192, 355261, 532484, 60162, [(104857600, 112721920, 149109), (112721920, 119275520, 237589), (119275520, 124518400, 319086), (124518400, 127795200, 370057), (127795200, 129761280, 370057), (129761280, 130547712, 370057), (130547712, 130940928, 370057), (130940928, 131072000, 370057)]⟩
private theorem h306_hdr : checkLeafHeader p306 = true := by decide
private theorem h306_c0 : checkCells p306 (-131072000) [((-122720256), true), ((-114368512), false), ((-97665024), false), ((-64258048), false), (2555904, false), (3407872, false), (54132736, false), (79495168, false), (92176384, false), (98516992, false), (101687296, false), (102479872, true)] 102479872 = true := by decide
private theorem h306_c1 : checkCells p306 102479872 [(102876160, true), (103272448, true), (103470592, true), (103668736, true), (104065024, true), (104857600, true), (108789760, true), (110755840, true), (112721920, true), (115998720, true), (117637120, true), (119275520, true)] 119275520 = true := by decide
private theorem h306_c2 : checkCells p306 119275520 [(120586240, true), (121896960, true), (123207680, true), (123863040, true), (124518400, true), (124928000, true), (125337600, true), (126156800, true), (126976000, true), (127385600, true), (127795200, true), (128040960, true)] 128040960 = true := by decide
private theorem h306_c3 : checkCells p306 128040960 [(128286720, true), (128778240, true), (129269760, true), (129761280, true), (130154496, true), (130547712, true), (130940928, true), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_306 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((2555904 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3407872 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((2555904 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((3407872 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((1540096 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((3080192 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h306_hdr h306_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h306_hdr h306_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h306_hdr h306_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h306_hdr h306_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h306_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (hc3))))

private def p333 : LeafParams :=
  ⟨240123904, 1703936, 3407872, 3407872, 5111808, 3080192, 6160384, 367177, 502635, 77346, [(91750400, 104857600, 21674), (104857600, 112721920, 182584), (112721920, 119275520, 252382), (119275520, 124518400, 301122), (124518400, 127795200, 301122), (127795200, 129761280, 301122), (129761280, 130547712, 301122), (130547712, 130940928, 301122), (130940928, 131072000, 301122)]⟩
private theorem h333_hdr : checkLeafHeader p333 = true := by decide
private theorem h333_c0 : checkCells p333 (-131072000) [((-122773504), true), ((-114475008), false), ((-97878016), false), ((-64684032), false), (1703936, false), (3407872, false), (47579136, false), (69664768, false), (91750400, false), (98304000, false), (99942400, true), (101580800, true)] 101580800 = true := by decide
private theorem h333_c1 : checkCells p333 101580800 [(103219200, true), (104038400, true), (104857600, true), (105840640, true), (106332160, false), (106823680, true), (108789760, true), (112721920, true), (112926720, true), (113131520, true), (113541120, true), (114360320, true)] 114360320 = true := by decide
private theorem h333_c2 : checkCells p333 114360320 [(115998720, true), (117637120, true), (119275520, true), (120586240, true), (121896960, true), (123207680, true), (124518400, true), (125337600, true), (126156800, true), (126976000, true), (127795200, true), (128286720, true)] 128286720 = true := by decide
private theorem h333_c3 : checkCells p333 128286720 [(128778240, true), (129269760, true), (129761280, true), (130154496, true), (130547712, true), (130940928, true), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_333 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((1703936 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3407872 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((3407872 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((5111808 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((3080192 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((6160384 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h333_hdr h333_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h333_hdr h333_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h333_hdr h333_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h333_hdr h333_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h333_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (hc3))))

private def p342 : LeafParams :=
  ⟨240123904, 3447808, 3461120, 0, 106496, 48128, 96256, 345986, 563954, 12340, [(104857600, 112721920, 156200), (112721920, 119275520, 260564), (119275520, 124518400, 379767), (124518400, 127795200, 554737), (127795200, 129761280, 816293), (129761280, 130547712, 1360213), (130547712, 130940928, 1463817), (130940928, 131072000, 1463817)]⟩
private theorem h342_hdr : checkLeafHeader p342 = true := by decide
private theorem h342_c0 : checkCells p342 (-131072000) [((-126868256), false), ((-122664512), false), ((-114257024), false), ((-97442048), false), ((-63812096), false), (3447808, false), (3461120, false), (54159360, false), (79508480, false), (92183040, false), (98520320, false), (101688960, false)] 101688960 = true := by decide
private theorem h342_c1 : checkCells p342 101688960 [(102481120, false), (103273280, false), (103669360, true), (104065440, true), (104461520, true), (104857600, true), (108789760, false), (110755840, true), (111738880, false), (112230400, false), (112721920, false), (114360320, true)] 114360320 = true := by decide
private theorem h342_c2 : checkCells p342 114360320 [(115998720, false), (116817920, false), (117637120, false), (118456320, true), (118865920, false), (119275520, true), (119930880, false), (120586240, false), (121896960, false), (122552320, false), (122880000, false), (123207680, true)] 123207680 = true := by decide
private theorem h342_c3 : checkCells p342 123207680 [(123371520, true), (123535360, true), (123617280, true), (123699200, true), (123781120, true), (123863040, true), (124026880, true), (124190720, true), (124354560, false), (124518400, true), (124928000, true), (125337600, false)] 125337600 = true := by decide
private theorem h342_c4 : checkCells p342 125337600 [(126156800, false), (126566400, false), (126976000, false), (127385600, true), (127590400, false), (127692800, false), (127795200, false), (128040960, false), (128286720, false), (128778240, false), (129269760, false), (129515520, false)] 129515520 = true := by decide
private theorem h342_c5 : checkCells p342 129515520 [(129638400, false), (129699840, false), (129761280, false), (129957888, false), (130154496, false), (130351104, false), (130449408, false), (130547712, false), (130646016, false), (130744320, false), (130842624, false), (130940928, false)] 130940928 = true := by decide
private theorem h342_c6 : checkCells p342 130940928 [(131006464, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_342 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3447808 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3461120 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((106496 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((48128 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((96256 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h342_hdr h342_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h342_hdr h342_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h342_hdr h342_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h342_hdr h342_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h342_hdr h342_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h342_hdr h342_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc6 := checkCells_cons_sound h342_hdr h342_c6 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h342_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (intervalNeg_trans hc5 (hc6)))))))

private def p375 : LeafParams :=
  ⟨240123904, 3620864, 3833856, 0, 212992, 385024, 577536, 347623, 560336, 17924, [(104857600, 112721920, 152174), (112721920, 119275520, 253638), (119275520, 124518400, 371821), (124518400, 127795200, 547553), (127795200, 129761280, 855538), (129761280, 130547712, 1090942), (130547712, 130940928, 1090942), (130940928, 131072000, 1090942)]⟩
private theorem h375_hdr : checkLeafHeader p375 = true := by decide
private theorem h375_c0 : checkCells p375 (-131072000) [((-126862848), true), ((-122653696), false), ((-114235392), false), ((-97398784), false), ((-63725568), false), (3620864, false), (3833856, false), (54345728, false), (79601664, false), (92229632, false), (98543616, false), (101700608, false)] 101700608 = true := by decide
private theorem h375_c1 : checkCells p375 101700608 [(103279104, false), (104068352, false), (104462976, true), (104857600, true), (108789760, false), (110755840, false), (111738880, false), (111984640, false), (112230400, true), (112721920, true), (113541120, false), (114360320, false)] 114360320 = true := by decide
private theorem h375_c2 : checkCells p375 114360320 [(115998720, false), (117637120, false), (118456320, false), (118661120, false), (118865920, true), (119275520, true), (119930880, false), (120586240, false), (121896960, false), (123207680, false), (123863040, false), (124190720, true)] 124190720 = true := by decide
private theorem h375_c3 : checkCells p375 124190720 [(124518400, true), (125337600, true), (126156800, false), (126976000, false), (127180800, false), (127385600, true), (127590400, true), (127795200, false), (128286720, false), (128778240, false), (129269760, true), (129392640, true)] 129392640 = true := by decide
private theorem h375_c4 : checkCells p375 129392640 [(129515520, true), (129576960, true), (129638400, true), (129699840, true), (129761280, true), (129859584, true), (129957888, false), (130154496, false), (130351104, true), (130449408, true), (130498560, true), (130523136, true)] 130523136 = true := by decide
private theorem h375_c5 : checkCells p375 130523136 [(130547712, true), (130572288, true), (130596864, false), (130646016, false), (130744320, false), (130842624, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_375 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3620864 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3833856 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((212992 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((385024 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((577536 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h375_hdr h375_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h375_hdr h375_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h375_hdr h375_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h375_hdr h375_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h375_hdr h375_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h375_hdr h375_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h375_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p389 : LeafParams :=
  ⟨240123904, 3940352, 4046848, 0, 106496, 0, 192512, 348329, 561490, 12461, [(104857600, 112721920, 154506), (112721920, 119275520, 254497), (119275520, 124518400, 386693), (124518400, 127795200, 538117), (127795200, 129761280, 859519), (129761280, 130547712, 1293670), (130547712, 130940928, 1537427), (130940928, 131072000, 1537427)]⟩
private theorem h389_hdr : checkLeafHeader p389 = true := by decide
private theorem h389_c0 : checkCells p389 (-131072000) [((-126852864), true), ((-122633728), false), ((-114195456), false), ((-97318912), false), ((-63565824), false), (3940352, false), (4046848, false), (54452224, false), (79654912, false), (92256256, false), (98556928, false), (101707264, false)] 101707264 = true := by decide
private theorem h389_c1 : checkCells p389 101707264 [(103282432, false), (104070016, false), (104463808, false), (104857600, true), (108789760, false), (109772800, false), (110755840, true), (111247360, true), (111738880, true), (112230400, true), (112476160, false), (112721920, true)] 112721920 = true := by decide
private theorem h389_c2 : checkCells p389 112721920 [(113541120, true), (114360320, false), (115998720, false), (116817920, false), (117637120, true), (118456320, true), (118865920, true), (119070720, false), (119275520, false), (119930880, false), (120586240, false), (121896960, false)] 121896960 = true := by decide
private theorem h389_c3 : checkCells p389 121896960 [(122552320, false), (123207680, false), (123863040, true), (124190720, true), (124272640, false), (124354560, true), (124518400, true), (124928000, true), (125337600, false), (126156800, false), (126566400, false), (126976000, false)] 126976000 = true := by decide
private theorem h389_c4 : checkCells p389 126976000 [(127385600, false), (127590400, false), (127692800, true), (127795200, false), (128286720, true), (128778240, false), (129269760, false), (129515520, false), (129638400, true), (129761280, true), (129957888, true), (130154496, false)] 130154496 = true := by decide
private theorem h389_c5 : checkCells p389 130154496 [(130351104, false), (130449408, true), (130498560, true), (130523136, true), (130547712, true), (130572288, true), (130596864, false), (130646016, true), (130695168, true), (130744320, true), (130793472, true), (130818048, false)] 130818048 = true := by decide
private theorem h389_c6 : checkCells p389 130818048 [(130842624, false), (130891776, false), (130940928, false), (131006464, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_389 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3940352 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((4046848 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((106496 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((192512 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h389_hdr h389_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h389_hdr h389_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h389_hdr h389_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h389_hdr h389_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h389_hdr h389_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h389_hdr h389_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc6 := checkCells_cons_sound h389_hdr h389_c6 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h389_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (intervalNeg_trans hc5 (hc6)))))))

private def p398 : LeafParams :=
  ⟨240123904, 3833856, 4046848, 212992, 425984, 192512, 385024, 348993, 558820, 20819, [(104857600, 112721920, 152396), (112721920, 119275520, 251226), (119275520, 124518400, 371205), (124518400, 127795200, 527712), (127795200, 129761280, 780125), (129761280, 130547712, 992067), (130547712, 130940928, 992067), (130940928, 131072000, 992067)]⟩
private theorem h398_hdr : checkLeafHeader p398 = true := by decide
private theorem h398_c0 : checkCells p398 (-131072000) [((-126856192), true), ((-122640384), false), ((-114208768), false), ((-97345536), false), ((-63619072), false), (3833856, false), (4046848, false), (54452224, false), (79654912, false), (92256256, false), (98556928, false), (101707264, false)] 101707264 = true := by decide
private theorem h398_c1 : checkCells p398 101707264 [(103282432, false), (104070016, false), (104463808, false), (104857600, true), (108789760, false), (110755840, true), (111738880, false), (112230400, false), (112721920, true), (113541120, true), (114360320, false), (115998720, false)] 115998720 = true := by decide
private theorem h398_c2 : checkCells p398 115998720 [(117637120, true), (118456320, false), (118865920, false), (119275520, true), (119930880, true), (120586240, false), (121896960, false), (123207680, false), (123863040, false), (124026880, false), (124190720, true), (124518400, true)] 124518400 = true := by decide
private theorem h398_c3 : checkCells p398 124518400 [(124928000, false), (125337600, false), (126156800, false), (126976000, false), (127385600, false), (127590400, true), (127795200, true), (128286720, true), (128778240, false), (129269760, false), (129515520, true), (129638400, true)] 129638400 = true := by decide
private theorem h398_c4 : checkCells p398 129638400 [(129761280, true), (129859584, true), (129957888, false), (130154496, false), (130351104, true), (130449408, false), (130547712, true), (130596864, true), (130646016, false), (130695168, false), (130744320, false), (130842624, false)] 130842624 = true := by decide
private theorem h398_c5 : checkCells p398 130842624 [(130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_398 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3833856 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((4046848 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((212992 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((425984 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((192512 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((385024 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h398_hdr h398_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h398_hdr h398_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h398_hdr h398_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h398_hdr h398_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h398_hdr h398_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h398_hdr h398_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h398_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p438 : LeafParams :=
  ⟨240123904, 4605952, 4632576, 0, 212992, 0, 96256, 351307, 558726, 102, [(104857600, 112721920, 153550), (112721920, 119275520, 259597), (119275520, 124518400, 378495), (124518400, 127795200, 551721), (127795200, 129761280, 799388), (129761280, 130547712, 799949), (130547712, 130940928, 3283315), (130940928, 131072000, 12098620)]⟩
private theorem h438_hdr : checkLeafHeader p438 = true := by decide
private theorem h438_c0 : checkCells p438 (-131072000) [((-122592128), true), ((-114112256), false), ((-97152512), false), ((-63233024), false), (4605952, false), (4632576, false), (54745088, false), (79801344, false), (92329472, false), (98593536, false), (101725568, false), (103291584, false)] 103291584 = true := by decide
private theorem h438_c1 : checkCells p438 103291584 [(104857600, false), (108789760, false), (110755840, false), (111738880, false), (112721920, true), (114360320, false), (115998720, false), (117637120, false), (118456320, false), (118865920, false), (119275520, false), (119930880, false)] 119930880 = true := by decide
private theorem h438_c2 : checkCells p438 119930880 [(120586240, false), (121896960, false), (122552320, false), (123207680, false), (123535360, false), (123863040, false), (124190720, false), (124354560, false), (124518400, false), (124928000, false), (125337600, false), (126156800, false)] 126156800 = true := by decide
private theorem h438_c3 : checkCells p438 126156800 [(126976000, false), (127385600, false), (127590400, false), (127795200, false), (128286720, true), (128778240, false), (129269760, false), (129515520, false), (129638400, false), (129761280, false), (129957888, true), (130154496, false)] 130154496 = true := by decide
private theorem h438_c4 : checkCells p438 130154496 [(130351104, false), (130547712, false), (130744320, false), (130940928, false), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_438 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((4605952 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((4632576 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((212992 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((96256 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h438_hdr h438_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h438_hdr h438_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h438_hdr h438_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h438_hdr h438_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h438_hdr h438_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h438_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (hc4)))))

private def p450 : LeafParams :=
  ⟨240123904, 4259840, 4685824, 0, 212992, 577536, 770048, 351411, 555689, 18188, [(104857600, 112721920, 152350), (112721920, 119275520, 253300), (119275520, 124518400, 370038), (124518400, 127795200, 557460), (127795200, 129761280, 865669), (129761280, 130547712, 1118222), (130547712, 130940928, 1118222), (130940928, 131072000, 1118222)]⟩
private theorem h450_hdr : checkLeafHeader p450 = true := by decide
private theorem h450_c0 : checkCells p450 (-131072000) [((-126842880), true), ((-122613760), false), ((-114155520), false), ((-97239040), false), ((-63406080), false), (4259840, false), (4685824, false), (54771712, false), (79814656, false), (92336128, false), (98596864, false), (101727232, false)] 101727232 = true := by decide
private theorem h450_c1 : checkCells p450 101727232 [(103292416, false), (104857600, true), (108789760, false), (110755840, false), (111738880, false), (112721920, true), (114360320, false), (115998720, false), (117637120, false), (118456320, false), (119275520, true), (120586240, true)] 120586240 = true := by decide
private theorem h450_c2 : checkCells p450 120586240 [(121896960, false), (123207680, false), (123863040, true), (124518400, true), (125337600, false), (126156800, false), (126976000, false), (127385600, true), (127795200, false), (128286720, false), (128778240, false), (129269760, true)] 129269760 = true := by decide
private theorem h450_c3 : checkCells p450 129269760 [(129515520, true), (129638400, true), (129699840, true), (129761280, true), (129859584, true), (129957888, false), (130154496, false), (130351104, false), (130449408, false), (130547712, true), (130596864, false), (130646016, false)] 130646016 = true := by decide
private theorem h450_c4 : checkCells p450 130646016 [(130744320, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_450 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((4259840 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((4685824 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((212992 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((577536 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((770048 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h450_hdr h450_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h450_hdr h450_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h450_hdr h450_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h450_hdr h450_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h450_hdr h450_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h450_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (hc4)))))

private def p505 : LeafParams :=
  ⟨240123904, 3407872, 4259840, 851968, 1703936, 1540096, 2310144, 354809, 541527, 43336, [(104857600, 112721920, 148563), (112721920, 119275520, 245987), (119275520, 124518400, 361853), (124518400, 127795200, 482981), (127795200, 129761280, 502633), (129761280, 130547712, 502633), (130547712, 130940928, 502633), (130940928, 131072000, 502633)]⟩
private theorem h505_hdr : checkLeafHeader p505 = true := by decide
private theorem h505_c0 : checkCells p505 (-131072000) [((-122667008), true), ((-114262016), false), ((-97452032), false), ((-63832064), false), (3407872, false), (4259840, false), (54558720, false), (79708160, false), (92282880, false), (98570240, false), (101713920, false), (103285760, true)] 103285760 = true := by decide
private theorem h505_c1 : checkCells p505 103285760 [(104071680, true), (104857600, true), (108789760, true), (110755840, true), (111738880, true), (112721920, true), (114360320, true), (115998720, false), (116817920, false), (117637120, true), (118456320, true), (119275520, true)] 119275520 = true := by decide
private theorem h505_c2 : checkCells p505 119275520 [(120586240, true), (121896960, false), (123207680, true), (123863040, true), (124518400, true), (125337600, true), (126156800, false), (126976000, true), (127385600, true), (127795200, true), (128040960, true), (128286720, true)] 128286720 = true := by decide
private theorem h505_c3 : checkCells p505 128286720 [(128778240, true), (129269760, true), (129515520, true), (129761280, true), (129859584, true), (129957888, true), (130154496, true), (130351104, true), (130547712, false), (130744320, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_505 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3407872 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((4259840 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((851968 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((1703936 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((1540096 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((2310144 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h505_hdr h505_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h505_hdr h505_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h505_hdr h505_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h505_hdr h505_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h505_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (hc3))))

private def p518 : LeafParams :=
  ⟨240123904, 4259840, 5111808, 1703936, 2555904, 1540096, 3080192, 374995, 509462, 53619, [(91750400, 104857600, 26910), (104857600, 112721920, 166752), (112721920, 119275520, 260026), (119275520, 124518400, 358727), (124518400, 127795200, 437543), (127795200, 129761280, 437543), (129761280, 130547712, 437543), (130547712, 130940928, 437543), (130940928, 131072000, 437543)]⟩
private theorem h518_hdr : checkLeafHeader p518 = true := by decide
private theorem h518_c0 : checkCells p518 (-131072000) [((-122613760), true), ((-114155520), false), ((-97239040), false), ((-63406080), false), (4259840, false), (5111808, false), (48431104, false), (70090752, false), (91750400, false), (98304000, false), (101580800, false), (104857600, true)] 104857600 = true := by decide
private theorem h518_c1 : checkCells p518 104857600 [(108789760, true), (110755840, true), (112721920, true), (115998720, true), (117637120, true), (119275520, true), (120586240, true), (121896960, true), (123207680, true), (124518400, true), (125337600, true), (126156800, true)] 126156800 = true := by decide
private theorem h518_c2 : checkCells p518 126156800 [(126976000, true), (127795200, true), (128286720, true), (128778240, true), (129269760, true), (129761280, true), (130154496, true), (130547712, true), (130940928, true), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_518 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((4259840 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((5111808 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((1703936 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((2555904 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((1540096 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((3080192 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h518_hdr h518_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h518_hdr h518_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h518_hdr h518_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h518_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (hc2)))

private def p525 : LeafParams :=
  ⟨240123904, 5537792, 5963776, 0, 425984, 0, 385024, 410879, 471423, 26811, [(91750400, 104857600, 102985), (104857600, 112721920, 234164), (112721920, 119275520, 299707), (119275520, 124518400, 417716), (124518400, 127795200, 584485), (127795200, 129761280, 780789), (129761280, 130547712, 852094), (130547712, 130940928, 852094), (130940928, 131072000, 852094)]⟩
private theorem h525_hdr : checkLeafHeader p525 = true := by decide
private theorem h525_c0 : checkCells p525 (-131072000) [((-126802944), true), ((-122533888), true), ((-113995776), false), ((-96919552), false), ((-62767104), false), (5537792, false), (5963776, false), (48857088, false), (70303744, false), (81027072, false), (91750400, false), (98304000, false)] 98304000 = true := by decide
private theorem h525_c1 : checkCells p525 98304000 [(101580800, true), (103219200, true), (104038400, true), (104448000, true), (104857600, true), (106823680, true), (108789760, false), (110755840, false), (111738880, false), (112721920, true), (114360320, true), (115998720, true)] 115998720 = true := by decide
private theorem h525_c2 : checkCells p525 115998720 [(117637120, true), (118456320, true), (118865920, true), (119275520, true), (119930880, true), (120586240, false), (121896960, false), (123207680, true), (123863040, true), (124190720, true), (124518400, true), (124928000, true)] 124928000 = true := by decide
private theorem h525_c3 : checkCells p525 124928000 [(125337600, false), (126156800, false), (126976000, false), (127385600, false), (127590400, true), (127795200, true), (128040960, true), (128286720, false), (128778240, false), (129269760, true), (129515520, true), (129638400, true)] 129638400 = true := by decide
private theorem h525_c4 : checkCells p525 129638400 [(129699840, true), (129761280, true), (129810432, true), (129859584, true), (129957888, true), (130154496, true), (130351104, false), (130547712, false), (130744320, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_525 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((5537792 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((5963776 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((425984 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((385024 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h525_hdr h525_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h525_hdr h525_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h525_hdr h525_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h525_hdr h525_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h525_hdr h525_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h525_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (hc4)))))

private def p578 : LeafParams :=
  ⟨240123904, 8519680, 10223616, 851968, 1703936, 0, 1540096, 405048, 479207, 44810, [(91750400, 104857600, 60246), (104857600, 112721920, 181874), (112721920, 119275520, 269954), (119275520, 124518400, 375560), (124518400, 127795200, 484738), (127795200, 129761280, 534388), (129761280, 130547712, 534388), (130547712, 130940928, 534388), (130940928, 131072000, 534388)]⟩
private theorem h578_hdr : checkLeafHeader p578 = true := by decide
private theorem h578_c0 : checkCells p578 (-131072000) [((-113623040), true), ((-96174080), false), ((-61276160), false), (8519680, false), (10223616, false), (50987008, false), (71368704, false), (91750400, false), (98304000, false), (101580800, false), (104857600, true), (108789760, false)] 108789760 = true := by decide
private theorem h578_c1 : checkCells p578 108789760 [(112721920, true), (115998720, true), (117637120, false), (119275520, true), (121896960, true), (123207680, false), (124518400, true), (126156800, true), (127795200, true), (128778240, true), (129761280, true), (130154496, false)] 130154496 = true := by decide
private theorem h578_c2 : checkCells p578 130154496 [(130547712, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_578 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((8519680 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((10223616 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((851968 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((1703936 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((1540096 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h578_hdr h578_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h578_hdr h578_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h578_hdr h578_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h578_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (hc2)))

private def p591 : LeafParams :=
  ⟨240123904, 6815744, 10223616, 6815744, 10223616, 0, 3080192, 404652, 460850, 0, [(91750400, 104857600, 31835), (104857600, 112721920, 57989), (112721920, 119275520, 57989), (119275520, 124518400, 480732), (124518400, 127795200, 2114125), (127795200, 129761280, 2114125), (129761280, 130547712, 2114125), (130547712, 130940928, 2114125), (130940928, 131072000, 2114125)]⟩
private theorem h591_hdr : checkLeafHeader p591 = true := by decide
private theorem h591_c0 : checkCells p591 (-131072000) [((-96600064), true), ((-62128128), false), (6815744, false), (10223616, false), (50987008, false), (71368704, false), (91750400, false), (104857600, false), (112721920, false), (115998720, false), (119275520, false), (120586240, false)] 120586240 = true := by decide
private theorem h591_c1 : checkCells p591 120586240 [(121896960, true), (124518400, false), (127795200, false), (129761280, false), (130547712, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_591 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((6815744 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((10223616 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((6815744 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((10223616 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((3080192 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h591_hdr h591_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h591_hdr h591_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h591_hdr hbR (intervalNeg_trans hc0 (hc1))

private def p593 : LeafParams :=
  ⟨240123904, 6815744, 10223616, 10223616, 13631488, 0, 6160384, 392864, 449356, 0, [(112721920, 119275520, 418955), (119275520, 124518400, 1520353), (124518400, 127795200, 1520353), (127795200, 129761280, 1520353), (129761280, 130547712, 1520353), (130547712, 130940928, 1520353), (130940928, 131072000, 1520353)]⟩
private theorem h593_hdr : checkLeafHeader p593 = true := by decide
private theorem h593_c0 : checkCells p593 (-131072000) [((-96600064), true), ((-62128128), false), (6815744, false), (10223616, false), (61472768, false), (87097344, false), (112721920, false), (114360320, true), (115998720, false), (119275520, false), (124518400, false), (127795200, false)] 127795200 = true := by decide
private theorem h593_c1 : checkCells p593 127795200 [(129761280, false), (130547712, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_593 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((6815744 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((10223616 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((10223616 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((13631488 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((6160384 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h593_hdr h593_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h593_hdr h593_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h593_hdr hbR (intervalNeg_trans hc0 (hc1))

end Erdos1038.Stage2Cert07
