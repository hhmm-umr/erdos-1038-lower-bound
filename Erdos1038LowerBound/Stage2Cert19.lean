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
# Stage 2 Pure-Kernel Leaf Certificates — Shard 19

Verifies 26 Stage-2 leaves (1398 adaptive `t`-cells) using pure-kernel `by decide`.
-/

@[expose] public section

open scoped Real
open Polynomial Erdos1038.Canonical Erdos1038.CellEval

namespace Erdos1038.Stage2Cert19

private def p84 : LeafParams :=
  ⟨240123904, 1703936, 2129920, 425984, 851968, 1155072, 1540096, 282917, 642179, 27321, [(112721920, 119275520, 164563), (119275520, 124518400, 297780), (124518400, 127795200, 466894), (127795200, 129761280, 630842), (129761280, 130547712, 630842), (130547712, 130940928, 630842), (130940928, 131072000, 630842)]⟩
private theorem h84_hdr : checkLeafHeader p84 = true := by decide
private theorem h84_c0 : checkCells p84 (-131072000) [((-122773504), true), ((-114475008), false), ((-97878016), false), ((-64684032), false), (1703936, false), (2129920, false), (57425920, false), (85073920, false), (98897920, false), (105809920, false), (109265920, false), (110993920, false)] 110993920 = true := by decide
private theorem h84_c1 : checkCells p84 110993920 [(112721920, true), (115998720, false), (117637120, false), (118456320, true), (119275520, false), (121896960, true), (123207680, true), (123863040, true), (124518400, false), (126156800, true), (126976000, true), (127385600, true)] 127385600 = true := by decide
private theorem h84_c2 : checkCells p84 127385600 [(127795200, true), (128286720, false), (128778240, false), (129269760, false), (129761280, true), (129957888, false), (130154496, false), (130351104, false), (130547712, false), (130744320, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_84 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((1703936 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((2129920 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((425984 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((851968 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((1155072 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((1540096 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h84_hdr h84_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h84_hdr h84_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h84_hdr h84_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h84_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (hc2)))

private def p97 : LeafParams :=
  ⟨240123904, 1703936, 2129920, 851968, 1277952, 770048, 1540096, 284672, 638874, 32614, [(112721920, 119275520, 163344), (119275520, 124518400, 290668), (124518400, 127795200, 430154), (127795200, 129761280, 531688), (129761280, 130547712, 531688), (130547712, 130940928, 531688), (130940928, 131072000, 531688)]⟩
private theorem h97_hdr : checkLeafHeader p97 = true := by decide
private theorem h97_c0 : checkCells p97 (-131072000) [((-128997376), true), ((-126922752), false), ((-122773504), false), ((-114475008), false), ((-97878016), false), ((-64684032), false), (1703936, false), (2129920, false), (57425920, false), (85073920, false), (98897920, false), (105809920, false)] 105809920 = true := by decide
private theorem h97_c1 : checkCells p97 105809920 [(109265920, false), (110993920, false), (111857920, true), (112289920, true), (112721920, true), (115998720, true), (117637120, false), (118046720, true), (118456320, true), (119275520, true), (120586240, true), (121896960, false)] 121896960 = true := by decide
private theorem h97_c2 : checkCells p97 121896960 [(122552320, false), (122880000, false), (123207680, true), (123535360, true), (123863040, true), (124190720, true), (124518400, true), (125337600, true), (126156800, false), (126566400, true), (126976000, true), (127180800, true)] 127180800 = true := by decide
private theorem h97_c3 : checkCells p97 127180800 [(127385600, true), (127590400, true), (127692800, true), (127795200, true), (128040960, true), (128286720, true), (128778240, true), (129269760, true), (129515520, true), (129638400, true), (129699840, true), (129761280, true)] 129761280 = true := by decide
private theorem h97_c4 : checkCells p97 129761280 [(129810432, true), (129859584, true), (129957888, true), (130056192, true), (130105344, true), (130154496, true), (130252800, true), (130351104, true), (130449408, true), (130547712, true), (130596864, true), (130646016, true)] 130646016 = true := by decide
private theorem h97_c5 : checkCells p97 130646016 [(130744320, true), (130842624, true), (130940928, true), (131006464, true), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_97 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((1703936 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((2129920 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((851968 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((1277952 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((770048 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((1540096 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h97_hdr h97_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h97_hdr h97_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h97_hdr h97_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h97_hdr h97_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h97_hdr h97_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h97_hdr h97_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h97_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p107 : LeafParams :=
  ⟨240123904, 2662400, 2768896, 0, 106496, 192512, 385024, 281106, 651210, 11353, [(112721920, 119275520, 166800), (119275520, 124518400, 305809), (124518400, 127795200, 458959), (127795200, 129761280, 767872), (129761280, 130547712, 1192560), (130547712, 130940928, 1402709), (130940928, 131072000, 1402709)]⟩
private theorem h107_hdr : checkLeafHeader p107 = true := by decide
private theorem h107_c0 : checkCells p107 (-131072000) [((-126892800), true), ((-122713600), false), ((-114355200), false), ((-97638400), false), ((-64204800), false), (2662400, false), (2768896, false), (57745408, false), (85233664, false), (98977792, false), (105849856, false), (109285888, false)] 109285888 = true := by decide
private theorem h107_c1 : checkCells p107 109285888 [(111003904, false), (111862912, false), (112292416, false), (112721920, true), (115998720, false), (117637120, false), (118456320, false), (118865920, false), (119070720, true), (119275520, false), (120586240, true), (121896960, false)] 121896960 = true := by decide
private theorem h107_c2 : checkCells p107 121896960 [(123207680, false), (123863040, false), (124026880, false), (124190720, true), (124518400, true), (124928000, false), (125337600, false), (126156800, false), (126976000, false), (127385600, false), (127590400, true), (127795200, false)] 127795200 = true := by decide
private theorem h107_c3 : checkCells p107 127795200 [(128286720, false), (128778240, false), (129269760, false), (129515520, true), (129638400, true), (129761280, false), (129957888, false), (130154496, false), (130351104, true), (130449408, true), (130498560, true), (130523136, true)] 130523136 = true := by decide
private theorem h107_c4 : checkCells p107 130523136 [(130547712, true), (130572288, true), (130596864, false), (130646016, false), (130695168, false), (130744320, false), (130793472, false), (130842624, false), (130891776, false), (130940928, false), (131006464, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_107 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((2662400 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((2768896 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((106496 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((192512 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((385024 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h107_hdr h107_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h107_hdr h107_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h107_hdr h107_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h107_hdr h107_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h107_hdr h107_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h107_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (hc4)))))

private def p119 : LeafParams :=
  ⟨240123904, 2768896, 2981888, 106496, 212992, 192512, 385024, 342738, 566084, 14915, [(104857600, 112721920, 153764), (112721920, 119275520, 252837), (119275520, 124518400, 377796), (124518400, 127795200, 535195), (127795200, 129761280, 843904), (129761280, 130547712, 1243444), (130547712, 130940928, 1446201), (130940928, 131072000, 1446201)]⟩
private theorem h119_hdr : checkLeafHeader p119 = true := by decide
private theorem h119_c0 : checkCells p119 (-131072000) [((-128980736), true), ((-126889472), false), ((-122706944), false), ((-114341888), false), ((-97611776), false), ((-64151552), false), (2768896, false), (2981888, false), (53919744, false), (79388672, false), (92123136, false), (98490368, false)] 98490368 = true := by decide
private theorem h119_c1 : checkCells p119 98490368 [(101673984, false), (103265792, false), (104061696, false), (104459648, false), (104658624, true), (104857600, false), (108789760, false), (110755840, true), (111738880, true), (112230400, false), (112291840, false), (112353280, true)] 112353280 = true := by decide
private theorem h119_c2 : checkCells p119 112353280 [(112476160, true), (112721920, true), (113541120, true), (114360320, false), (115998720, false), (116817920, false), (117637120, true), (118456320, true), (118865920, false), (118968320, true), (119070720, true), (119275520, true)] 119275520 = true := by decide
private theorem h119_c3 : checkCells p119 119275520 [(119930880, true), (120586240, false), (121896960, false), (123207680, true), (123863040, false), (124026880, false), (124108800, false), (124190720, true), (124354560, true), (124518400, true), (124928000, true), (125337600, false)] 125337600 = true := by decide
private theorem h119_c4 : checkCells p119 125337600 [(126156800, false), (126976000, false), (127385600, false), (127488000, true), (127590400, true), (127795200, true), (128286720, false), (128778240, false), (129269760, false), (129392640, true), (129454080, true), (129515520, true)] 129515520 = true := by decide
private theorem h119_c5 : checkCells p119 129515520 [(129576960, true), (129638400, true), (129761280, true), (129957888, false), (130154496, false), (130351104, true), (130449408, true), (130473984, true), (130498560, true), (130523136, true), (130535424, true), (130547712, true)] 130547712 = true := by decide
private theorem h119_c6 : checkCells p119 130547712 [(130560000, true), (130572288, true), (130596864, true), (130646016, true), (130695168, true), (130744320, true), (130768896, true), (130793472, true), (130818048, true), (130830336, true), (130842624, true), (130854912, true)] 130854912 = true := by decide
private theorem h119_c7 : checkCells p119 130854912 [(130867200, true), (130879488, true), (130891776, true), (130904064, true), (130916352, true), (130928640, false), (130940928, false), (130949120, false), (130957312, false), (130973696, false), (131006464, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_119 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((2768896 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((2981888 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((106496 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((212992 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((192512 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((385024 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h119_hdr h119_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h119_hdr h119_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h119_hdr h119_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h119_hdr h119_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h119_hdr h119_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h119_hdr h119_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc6 := checkCells_cons_sound h119_hdr h119_c6 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc7 := checkCells_cons_sound h119_hdr h119_c7 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h119_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (intervalNeg_trans hc5 (intervalNeg_trans hc6 (hc7))))))))

private def p124 : LeafParams :=
  ⟨240123904, 2768896, 2981888, 212992, 319488, 192512, 385024, 342844, 565613, 17732, [(104857600, 112721920, 152917), (112721920, 119275520, 251914), (119275520, 124518400, 374362), (124518400, 127795200, 531891), (127795200, 129761280, 814730), (129761280, 130547712, 1117172), (130547712, 130940928, 1211221), (130940928, 131072000, 1211221)]⟩
private theorem h124_hdr : checkLeafHeader p124 = true := by decide
private theorem h124_c0 : checkCells p124 (-131072000) [((-126889472), true), ((-122706944), false), ((-114341888), false), ((-97611776), false), ((-64151552), false), (2768896, false), (2981888, false), (53919744, false), (79388672, false), (92123136, false), (98490368, false), (101673984, false)] 101673984 = true := by decide
private theorem h124_c1 : checkCells p124 101673984 [(103265792, false), (104061696, false), (104459648, false), (104857600, true), (108789760, false), (110755840, true), (111738880, false), (112230400, false), (112476160, true), (112721920, true), (113541120, true), (114360320, false)] 114360320 = true := by decide
private theorem h124_c2 : checkCells p124 114360320 [(115998720, false), (116817920, false), (117637120, false), (118456320, false), (118865920, false), (119070720, true), (119275520, false), (119930880, true), (120586240, false), (121896960, false), (123207680, false), (123863040, false)] 123863040 = true := by decide
private theorem h124_c3 : checkCells p124 123863040 [(124026880, false), (124190720, true), (124354560, true), (124518400, false), (124928000, false), (125337600, false), (126156800, false), (126976000, false), (127385600, false), (127590400, true), (127795200, true), (128286720, false)] 128286720 = true := by decide
private theorem h124_c4 : checkCells p124 128286720 [(128778240, false), (129269760, false), (129392640, true), (129515520, true), (129638400, true), (129761280, true), (129957888, true), (130154496, false), (130351104, true), (130449408, true), (130498560, true), (130523136, true)] 130523136 = true := by decide
private theorem h124_c5 : checkCells p124 130523136 [(130547712, true), (130572288, true), (130596864, true), (130646016, true), (130695168, true), (130744320, true), (130793472, true), (130842624, true), (130891776, true), (130940928, true), (130973696, false), (131006464, false)] 131006464 = true := by decide
private theorem h124_c6 : checkCells p124 131006464 [(131072000, false)] 131072000 = true := by decide
theorem s2_leaf_124 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((2768896 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((2981888 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((212992 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((319488 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((192512 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((385024 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h124_hdr h124_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h124_hdr h124_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h124_hdr h124_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h124_hdr h124_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h124_hdr h124_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h124_hdr h124_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc6 := checkCells_cons_sound h124_hdr h124_c6 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h124_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (intervalNeg_trans hc5 (hc6)))))))

private def p129 : LeafParams :=
  ⟨240123904, 2768896, 2981888, 0, 106496, 385024, 577536, 342712, 565738, 13592, [(104857600, 112721920, 152535), (112721920, 119275520, 254643), (119275520, 124518400, 372701), (124518400, 127795200, 539707), (127795200, 129761280, 914143), (129761280, 130547712, 1396100), (130547712, 130940928, 1396100), (130940928, 131072000, 1396100)]⟩
private theorem h129_hdr : checkLeafHeader p129 = true := by decide
private theorem h129_c0 : checkCells p129 (-131072000) [((-128980736), true), ((-126889472), false), ((-122706944), false), ((-114341888), false), ((-97611776), false), ((-64151552), false), (2768896, false), (2981888, false), (53919744, false), (79388672, false), (92123136, false), (98490368, false)] 98490368 = true := by decide
private theorem h129_c1 : checkCells p129 98490368 [(101673984, false), (103265792, false), (104061696, false), (104260672, false), (104459648, true), (104857600, true), (108789760, false), (110755840, false), (111738880, false), (111984640, false), (112230400, true), (112476160, true)] 112476160 = true := by decide
private theorem h129_c2 : checkCells p129 112476160 [(112721920, false), (113541120, false), (114360320, false), (115998720, false), (117637120, false), (118456320, false), (118661120, false), (118865920, true), (119275520, true), (119930880, false), (120586240, false), (121896960, false)] 121896960 = true := by decide
private theorem h129_c3 : checkCells p129 121896960 [(123207680, false), (123863040, false), (124026880, true), (124190720, true), (124518400, true), (125337600, true), (126156800, false), (126976000, false), (127180800, false), (127283200, true), (127385600, true), (127590400, false)] 127590400 = true := by decide
private theorem h129_c4 : checkCells p129 127590400 [(127795200, false), (128286720, false), (128778240, false), (129024000, false), (129146880, false), (129269760, true), (129392640, true), (129515520, true), (129638400, true), (129761280, true), (129957888, false), (130154496, false)] 130154496 = true := by decide
private theorem h129_c5 : checkCells p129 130154496 [(130351104, false), (130449408, false), (130547712, true), (130596864, true), (130646016, true), (130695168, true), (130719744, true), (130732032, true), (130744320, true), (130756608, true), (130768896, true), (130781184, true)] 130781184 = true := by decide
private theorem h129_c6 : checkCells p129 130781184 [(130793472, true), (130805760, true), (130818048, true), (130842624, false), (130891776, false), (130940928, false), (131006464, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_129 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((2768896 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((2981888 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((106496 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((385024 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((577536 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h129_hdr h129_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h129_hdr h129_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h129_hdr h129_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h129_hdr h129_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h129_hdr h129_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h129_hdr h129_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc6 := checkCells_cons_sound h129_hdr h129_c6 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h129_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (intervalNeg_trans hc5 (hc6)))))))

private def p132 : LeafParams :=
  ⟨240123904, 2555904, 2768896, 212992, 425984, 385024, 577536, 282523, 647782, 18777, [(112721920, 119275520, 166267), (119275520, 124518400, 295549), (124518400, 127795200, 454906), (127795200, 129761280, 701472), (129761280, 130547712, 888785), (130547712, 130940928, 888785), (130940928, 131072000, 888785)]⟩
private theorem h132_hdr : checkLeafHeader p132 = true := by decide
private theorem h132_c0 : checkCells p132 (-131072000) [((-126896128), true), ((-122720256), false), ((-114368512), false), ((-97665024), false), ((-64258048), false), (2555904, false), (2768896, false), (57745408, false), (85233664, false), (98977792, false), (105849856, false), (109285888, false)] 109285888 = true := by decide
private theorem h132_c1 : checkCells p132 109285888 [(111003904, false), (112721920, true), (115998720, false), (117637120, false), (118456320, false), (118661120, false), (118865920, true), (119275520, true), (120586240, true), (121896960, false), (123207680, false), (123863040, false)] 123863040 = true := by decide
private theorem h132_c2 : checkCells p132 123863040 [(124190720, true), (124518400, true), (125337600, true), (126156800, false), (126976000, false), (127180800, false), (127385600, true), (127590400, true), (127795200, false), (128286720, false), (128778240, false), (129269760, true)] 129269760 = true := by decide
private theorem h132_c3 : checkCells p132 129269760 [(129515520, true), (129638400, true), (129761280, true), (129859584, true), (129957888, false), (130154496, false), (130351104, true), (130449408, false), (130547712, true), (130572288, true), (130596864, false), (130646016, false)] 130646016 = true := by decide
private theorem h132_c4 : checkCells p132 130646016 [(130695168, false), (130744320, false), (130842624, false), (130940928, false), (131006464, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_132 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((2555904 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((2768896 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((212992 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((425984 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((385024 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((577536 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h132_hdr h132_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h132_hdr h132_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h132_hdr h132_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h132_hdr h132_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h132_hdr h132_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h132_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (hc4)))))

private def p135 : LeafParams :=
  ⟨240123904, 2768896, 2981888, 212992, 425984, 577536, 770048, 343477, 563281, 21249, [(104857600, 112721920, 150803), (112721920, 119275520, 250410), (119275520, 124518400, 365819), (124518400, 127795200, 539732), (127795200, 129761280, 805319), (129761280, 130547712, 1021927), (130547712, 130940928, 1021927), (130940928, 131072000, 1021927)]⟩
private theorem h135_hdr : checkLeafHeader p135 = true := by decide
private theorem h135_c0 : checkCells p135 (-131072000) [((-126889472), true), ((-122706944), false), ((-114341888), false), ((-97611776), false), ((-64151552), false), (2768896, false), (2981888, false), (53919744, false), (79388672, false), (92123136, false), (98490368, false), (101673984, false)] 101673984 = true := by decide
private theorem h135_c1 : checkCells p135 101673984 [(103265792, false), (104857600, true), (108789760, false), (110755840, false), (111738880, false), (112230400, true), (112721920, true), (114360320, true), (115998720, false), (117637120, false), (118456320, false), (118865920, true)] 118865920 = true := by decide
private theorem h135_c2 : checkCells p135 118865920 [(119275520, false), (120586240, true), (121896960, false), (123207680, false), (123535360, false), (123863040, true), (124190720, true), (124518400, false), (125337600, false), (126156800, false), (126976000, false), (127385600, true)] 127385600 = true := by decide
private theorem h135_c3 : checkCells p135 127385600 [(127795200, true), (128286720, false), (128778240, false), (129024000, false), (129269760, true), (129515520, true), (129638400, true), (129699840, true), (129761280, true), (129859584, true), (129957888, false), (130154496, false)] 130154496 = true := by decide
private theorem h135_c4 : checkCells p135 130154496 [(130351104, false), (130449408, false), (130547712, true), (130596864, true), (130646016, false), (130744320, false), (130842624, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_135 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((2768896 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((2981888 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((212992 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((425984 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((577536 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((770048 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h135_hdr h135_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h135_hdr h135_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h135_hdr h135_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h135_hdr h135_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h135_hdr h135_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h135_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (hc4)))))

private def p189 : LeafParams :=
  ⟨240123904, 3288064, 3301376, 0, 106496, 48128, 96256, 344477, 565721, 12313, [(104857600, 112721920, 155110), (112721920, 119275520, 255979), (119275520, 124518400, 386476), (124518400, 127795200, 544126), (127795200, 129761280, 842617), (129761280, 130547712, 1274077), (130547712, 130940928, 1509401), (130940928, 131072000, 1509401)]⟩
private theorem h189_hdr : checkLeafHeader p189 = true := by decide
private theorem h189_c0 : checkCells p189 (-131072000) [((-126873248), false), ((-122674496), false), ((-114276992), false), ((-97481984), false), ((-63891968), false), (3288064, false), (3301376, false), (54079488, false), (79468544, false), (92163072, false), (98510336, false), (101683968, false)] 101683968 = true := by decide
private theorem h189_c1 : checkCells p189 101683968 [(103270784, false), (104064192, false), (104460896, false), (104857600, false), (108789760, false), (110755840, true), (111738880, false), (112230400, false), (112721920, false), (113541120, false), (114360320, false), (115998720, false)] 115998720 = true := by decide
private theorem h189_c2 : checkCells p189 115998720 [(116817920, false), (117637120, false), (118456320, true), (118865920, false), (119275520, false), (119930880, false), (120586240, false), (121896960, false), (122552320, false), (123207680, false), (123863040, true), (124190720, false)] 124190720 = true := by decide
private theorem h189_c3 : checkCells p189 124190720 [(124354560, false), (124518400, false), (124928000, false), (125337600, false), (126156800, false), (126566400, false), (126976000, false), (127385600, true), (127590400, false), (127692800, false), (127795200, false), (128286720, true)] 128286720 = true := by decide
private theorem h189_c4 : checkCells p189 128286720 [(128778240, false), (129269760, false), (129515520, false), (129638400, false), (129699840, false), (129761280, false), (129957888, false), (130154496, false), (130351104, false), (130449408, false), (130498560, false), (130547712, true)] 130547712 = true := by decide
private theorem h189_c5 : checkCells p189 130547712 [(130596864, false), (130646016, false), (130744320, false), (130842624, false), (130940928, false), (131006464, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_189 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3288064 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3301376 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((106496 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((48128 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((96256 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h189_hdr h189_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h189_hdr h189_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h189_hdr h189_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h189_hdr h189_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h189_hdr h189_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h189_hdr h189_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h189_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p209 : LeafParams :=
  ⟨240123904, 3221504, 3248128, 106496, 212992, 0, 192512, 344774, 564723, 14628, [(104857600, 112721920, 154348), (112721920, 119275520, 253590), (119275520, 124518400, 382873), (124518400, 127795200, 532765), (127795200, 129761280, 832809), (129761280, 130547712, 1188408), (130547712, 130940928, 1419548), (130940928, 131072000, 1419548)]⟩
private theorem h209_hdr : checkLeafHeader p209 = true := by decide
private theorem h209_c0 : checkCells p209 (-131072000) [((-126875328), true), ((-122678656), false), ((-114285312), false), ((-97498624), false), ((-63925248), false), (3221504, false), (3248128, false), (54052864, false), (79455232, false), (92156416, false), (98507008, false), (101682304, false)] 101682304 = true := by decide
private theorem h209_c1 : checkCells p209 101682304 [(103269952, true), (103666864, true), (104063776, true), (104460688, true), (104659144, false), (104857600, false), (108789760, false), (109772800, false), (110755840, true), (111247360, true), (111738880, true), (112230400, true)] 112230400 = true := by decide
private theorem h209_c2 : checkCells p209 112230400 [(112476160, true), (112721920, true), (113541120, true), (114360320, false), (115998720, false), (116817920, false), (117637120, true), (118046720, true), (118456320, true), (118865920, true), (119070720, false), (119275520, true)] 119275520 = true := by decide
private theorem h209_c3 : checkCells p209 119275520 [(119930880, true), (120586240, false), (121896960, false), (122552320, false), (123207680, true), (123863040, true), (124190720, true), (124272640, false), (124354560, true), (124518400, true), (124723200, false), (124928000, false)] 124928000 = true := by decide
private theorem h209_c4 : checkCells p209 124928000 [(125337600, false), (126156800, false), (126566400, false), (126976000, false), (127385600, true), (127590400, false), (127692800, true), (127795200, false), (128040960, false), (128286720, false), (128778240, false), (129269760, false)] 129269760 = true := by decide
private theorem h209_c5 : checkCells p209 129269760 [(129515520, false), (129638400, true), (129699840, true), (129761280, true), (129957888, true), (130154496, false), (130351104, false), (130400256, true), (130449408, true), (130473984, true), (130486272, true), (130498560, true)] 130498560 = true := by decide
private theorem h209_c6 : checkCells p209 130498560 [(130510848, true), (130523136, true), (130535424, true), (130547712, true), (130572288, true), (130596864, true), (130646016, true), (130695168, true), (130744320, true), (130793472, true), (130842624, true), (130867200, true)] 130867200 = true := by decide
private theorem h209_c7 : checkCells p209 130867200 [(130891776, true), (130916352, false), (130940928, false), (130957312, false), (130973696, false), (131006464, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_209 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3221504 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3248128 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((106496 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((212992 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((192512 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h209_hdr h209_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h209_hdr h209_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h209_hdr h209_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h209_hdr h209_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h209_hdr h209_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h209_hdr h209_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc6 := checkCells_cons_sound h209_hdr h209_c6 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc7 := checkCells_cons_sound h209_hdr h209_c7 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h209_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (intervalNeg_trans hc5 (intervalNeg_trans hc6 (hc7))))))))

private def p226 : LeafParams :=
  ⟨240123904, 3194880, 3407872, 0, 212992, 385024, 481280, 345038, 563327, 17803, [(104857600, 112721920, 152332), (112721920, 119275520, 253363), (119275520, 124518400, 373373), (124518400, 127795200, 542531), (127795200, 129761280, 848369), (129761280, 130547712, 1080015), (130547712, 130940928, 1080015), (130940928, 131072000, 1080015)]⟩
private theorem h226_hdr : checkLeafHeader p226 = true := by decide
private theorem h226_c0 : checkCells p226 (-131072000) [((-126876160), true), ((-122680320), false), ((-114288640), false), ((-97505280), false), ((-63938560), false), (3194880, false), (3407872, false), (54132736, false), (79495168, false), (92176384, false), (98516992, false), (101687296, false)] 101687296 = true := by decide
private theorem h226_c1 : checkCells p226 101687296 [(103272448, false), (104065024, false), (104263168, false), (104461312, true), (104857600, true), (108789760, false), (110755840, false), (111738880, false), (112230400, false), (112476160, true), (112721920, false), (113541120, false)] 113541120 = true := by decide
private theorem h226_c2 : checkCells p226 113541120 [(114360320, false), (115998720, false), (117637120, true), (118456320, false), (118661120, false), (118865920, true), (119275520, true), (119930880, false), (120586240, false), (121896960, false), (123207680, false), (123863040, false)] 123863040 = true := by decide
private theorem h226_c3 : checkCells p226 123863040 [(124026880, false), (124190720, true), (124518400, true), (124928000, false), (125337600, false), (126156800, false), (126976000, false), (127180800, false), (127283200, false), (127385600, true), (127590400, true), (127795200, false)] 127795200 = true := by decide
private theorem h226_c4 : checkCells p226 127795200 [(128286720, false), (128778240, false), (129269760, false), (129515520, true), (129638400, true), (129699840, true), (129761280, true), (129859584, true), (129957888, false), (130154496, false), (130351104, true), (130449408, true)] 130449408 = true := by decide
private theorem h226_c5 : checkCells p226 130449408 [(130498560, false), (130523136, false), (130547712, false), (130572288, false), (130596864, false), (130646016, false), (130744320, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_226 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3194880 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3407872 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((212992 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((385024 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((481280 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h226_hdr h226_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h226_hdr h226_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h226_hdr h226_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h226_hdr h226_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h226_hdr h226_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h226_hdr h226_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h226_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p271 : LeafParams :=
  ⟨240123904, 2555904, 2981888, 851968, 1277952, 1155072, 1540096, 345945, 555010, 36233, [(104857600, 112721920, 147382), (112721920, 119275520, 242665), (119275520, 124518400, 357933), (124518400, 127795200, 498560), (127795200, 129761280, 602196), (129761280, 130547712, 602196), (130547712, 130940928, 602196), (130940928, 131072000, 602196)]⟩
private theorem h271_hdr : checkLeafHeader p271 = true := by decide
private theorem h271_c0 : checkCells p271 (-131072000) [((-122720256), true), ((-114368512), false), ((-97665024), false), ((-64258048), false), (2555904, false), (2981888, false), (53919744, false), (79388672, false), (92123136, false), (98490368, false), (101673984, false), (104857600, true)] 104857600 = true := by decide
private theorem h271_c1 : checkCells p271 104857600 [(108789760, false), (110755840, false), (112721920, true), (114360320, false), (115998720, false), (117637120, false), (118456320, true), (119275520, false), (120586240, false), (121896960, false), (123207680, true), (123863040, true)] 123863040 = true := by decide
private theorem h271_c2 : checkCells p271 123863040 [(124518400, true), (125337600, false), (126156800, false), (126976000, true), (127385600, true), (127795200, true), (128286720, true), (128778240, false), (129269760, false), (129515520, false), (129761280, true), (129957888, true)] 129957888 = true := by decide
private theorem h271_c3 : checkCells p271 129957888 [(130154496, false), (130351104, false), (130547712, false), (130744320, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_271 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((2555904 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((2981888 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((851968 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((1277952 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((1155072 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((1540096 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h271_hdr h271_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h271_hdr h271_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h271_hdr h271_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h271_hdr h271_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h271_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (hc3))))

private def p276 : LeafParams :=
  ⟨240123904, 1703936, 2129920, 425984, 851968, 1540096, 2310144, 287381, 634499, 29268, [(112721920, 119275520, 171927), (119275520, 124518400, 318906), (124518400, 127795200, 489374), (127795200, 129761280, 610628), (129761280, 130547712, 610628), (130547712, 130940928, 610628), (130940928, 131072000, 610628)]⟩
private theorem h276_hdr : checkLeafHeader p276 = true := by decide
private theorem h276_c0 : checkCells p276 (-131072000) [((-122773504), true), ((-114475008), false), ((-97878016), false), ((-64684032), false), (1703936, false), (2129920, false), (57425920, false), (85073920, false), (98897920, false), (105809920, false), (109265920, false), (112721920, true)] 112721920 = true := by decide
private theorem h276_c1 : checkCells p276 112721920 [(115998720, false), (117637120, true), (119275520, true), (121896960, false), (123207680, true), (124518400, true), (125337600, false), (126156800, true), (126976000, true), (127385600, true), (127795200, true), (128286720, true)] 128286720 = true := by decide
private theorem h276_c2 : checkCells p276 128286720 [(128778240, false), (129269760, true), (129515520, true), (129761280, true), (129957888, true), (130154496, true), (130351104, true), (130547712, false), (130744320, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_276 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((1703936 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((2129920 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((425984 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((851968 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((1540096 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((2310144 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h276_hdr h276_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h276_hdr h276_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h276_hdr h276_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h276_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (hc2)))

private def p290 : LeafParams :=
  ⟨240123904, 2981888, 3407872, 851968, 1703936, 1540096, 2310144, 352476, 543953, 43302, [(104857600, 112721920, 148375), (112721920, 119275520, 245722), (119275520, 124518400, 361508), (124518400, 127795200, 482550), (127795200, 129761280, 502220), (129761280, 130547712, 502220), (130547712, 130940928, 502220), (130940928, 131072000, 502220)]⟩
private theorem h290_hdr : checkLeafHeader p290 = true := by decide
private theorem h290_c0 : checkCells p290 (-131072000) [((-122693632), true), ((-114315264), false), ((-97558528), false), ((-64045056), false), (2981888, false), (3407872, false), (54132736, false), (79495168, false), (92176384, false), (98516992, false), (101687296, false), (102479872, false)] 102479872 = true := by decide
private theorem h290_c1 : checkCells p290 102479872 [(103272448, true), (104065024, true), (104857600, true), (108789760, true), (110755840, true), (111738880, true), (112721920, true), (114360320, true), (115998720, false), (116817920, false), (117637120, true), (118456320, true)] 118456320 = true := by decide
private theorem h290_c2 : checkCells p290 118456320 [(119275520, true), (120586240, true), (121896960, false), (122552320, true), (123207680, true), (123863040, true), (124518400, true), (125337600, true), (126156800, false), (126976000, true), (127385600, true), (127795200, true)] 127795200 = true := by decide
private theorem h290_c3 : checkCells p290 127795200 [(128040960, true), (128286720, true), (128778240, true), (129024000, true), (129269760, true), (129515520, true), (129638400, true), (129761280, true), (129859584, true), (129957888, true), (130154496, true), (130351104, true)] 130351104 = true := by decide
private theorem h290_c4 : checkCells p290 130351104 [(130547712, false), (130744320, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_290 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((2981888 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3407872 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((851968 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((1703936 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((1540096 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((2310144 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h290_hdr h290_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h290_hdr h290_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h290_hdr h290_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h290_hdr h290_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h290_hdr h290_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h290_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (hc4)))))

private def p315 : LeafParams :=
  ⟨240123904, 1703936, 2555904, 851968, 1703936, 3080192, 4620288, 355053, 532473, 47129, [(104857600, 112721920, 173710), (112721920, 119275520, 286231), (119275520, 124518400, 405239), (124518400, 127795200, 488015), (127795200, 129761280, 488015), (129761280, 130547712, 488015), (130547712, 130940928, 488015), (130940928, 131072000, 488015)]⟩
private theorem h315_hdr : checkLeafHeader p315 = true := by decide
private theorem h315_c0 : checkCells p315 (-131072000) [((-122773504), true), ((-114475008), false), ((-97878016), false), ((-64684032), false), (1703936, false), (2555904, false), (53706752, false), (79282176, false), (92069888, false), (98463744, false), (100062208, false), (101660672, true)] 101660672 = true := by decide
private theorem h315_c1 : checkCells p315 101660672 [(103259136, true), (104857600, true), (106823680, false), (107806720, false), (108789760, true), (110755840, true), (112721920, true), (114360320, false), (115998720, true), (117637120, true), (119275520, true), (119603200, false)] 119603200 = true := by decide
private theorem h315_c2 : checkCells p315 119603200 [(119930880, true), (120586240, true), (121896960, true), (123207680, true), (124518400, true), (125337600, true), (126156800, false), (126976000, true), (127795200, true), (128286720, true), (128778240, true), (129269760, true)] 129269760 = true := by decide
private theorem h315_c3 : checkCells p315 129269760 [(129761280, true), (130154496, true), (130547712, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_315 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((1703936 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((2555904 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((851968 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((1703936 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((3080192 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((4620288 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h315_hdr h315_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h315_hdr h315_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h315_hdr h315_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h315_hdr h315_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h315_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (hc3))))

private def p339 : LeafParams :=
  ⟨240123904, 3434496, 3447808, 0, 106496, 0, 48128, 344798, 565884, 50, [(104857600, 112721920, 155087), (112721920, 119275520, 258226), (119275520, 124518400, 386717), (124518400, 127795200, 565358), (127795200, 129761280, 822382), (129761280, 130547712, 1329033), (130547712, 130940928, 1499351), (130940928, 131072000, 12640899)]⟩
private theorem h339_hdr : checkLeafHeader p339 = true := by decide
private theorem h339_c0 : checkCells p339 (-131072000) [((-126868672), false), ((-122665344), false), ((-114258688), false), ((-97445376), false), ((-63818752), false), (3434496, false), (3447808, false), (54152704, false), (79505152, false), (92181376, false), (98519488, false), (101688544, false)] 101688544 = true := by decide
private theorem h339_c1 : checkCells p339 101688544 [(103273072, false), (104857600, false), (108789760, false), (110755840, false), (111738880, false), (112230400, false), (112721920, false), (114360320, false), (115998720, false), (116817920, false), (117637120, false), (118456320, false)] 118456320 = true := by decide
private theorem h339_c2 : checkCells p339 118456320 [(118865920, false), (119275520, false), (119930880, false), (120586240, false), (121896960, false), (122552320, false), (123207680, false), (123863040, false), (124190720, false), (124518400, false), (124928000, false), (125337600, false)] 125337600 = true := by decide
private theorem h339_c3 : checkCells p339 125337600 [(126156800, false), (126976000, true), (127385600, false), (127590400, false), (127795200, false), (128040960, false), (128286720, false), (128778240, false), (129024000, false), (129269760, false), (129392640, false), (129515520, false)] 129515520 = true := by decide
private theorem h339_c4 : checkCells p339 129515520 [(129638400, false), (129699840, false), (129761280, false), (129957888, false), (130154496, false), (130351104, false), (130547712, false), (130744320, false), (130842624, false), (130891776, false), (130916352, false), (130940928, false)] 130940928 = true := by decide
private theorem h339_c5 : checkCells p339 130940928 [(131072000, false)] 131072000 = true := by decide
theorem s2_leaf_339 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3434496 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3447808 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((106496 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((48128 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h339_hdr h339_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h339_hdr h339_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h339_hdr h339_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h339_hdr h339_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h339_hdr h339_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h339_hdr h339_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h339_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p393 : LeafParams :=
  ⟨240123904, 4046848, 4153344, 106496, 212992, 0, 192512, 349081, 560338, 14646, [(104857600, 112721920, 154097), (112721920, 119275520, 253790), (119275520, 124518400, 383319), (124518400, 127795200, 533416), (127795200, 129761280, 833830), (129761280, 130547712, 1189862), (130547712, 130940928, 1421283), (130940928, 131072000, 1421283)]⟩
private theorem h393_hdr : checkLeafHeader p393 = true := by decide
private theorem h393_c0 : checkCells p393 (-131072000) [((-126849536), true), ((-122627072), false), ((-114182144), false), ((-97292288), false), ((-63512576), false), (4046848, false), (4153344, false), (54505472, false), (79681536, false), (92269568, false), (98563584, false), (101710592, false)] 101710592 = true := by decide
private theorem h393_c1 : checkCells p393 101710592 [(103284096, false), (104070848, false), (104464224, false), (104857600, false), (108789760, false), (110755840, true), (111738880, true), (112230400, false), (112721920, true), (113541120, false), (114360320, false), (115998720, false)] 115998720 = true := by decide
private theorem h393_c2 : checkCells p393 115998720 [(116817920, false), (117637120, true), (118456320, true), (118865920, false), (119275520, true), (119930880, false), (120586240, false), (121896960, false), (123207680, true), (123863040, true), (124190720, false), (124354560, true)] 124354560 = true := by decide
private theorem h393_c3 : checkCells p393 124354560 [(124518400, true), (124928000, true), (125337600, false), (126156800, false), (126976000, true), (127385600, false), (127590400, false), (127795200, true), (128286720, true), (128778240, false), (129269760, false), (129515520, false)] 129515520 = true := by decide
private theorem h393_c4 : checkCells p393 129515520 [(129638400, true), (129761280, true), (129957888, false), (130154496, false), (130351104, false), (130449408, true), (130498560, true), (130547712, true), (130596864, true), (130646016, false), (130744320, false), (130842624, false)] 130842624 = true := by decide
private theorem h393_c5 : checkCells p393 130842624 [(130891776, false), (130940928, false), (130973696, false), (131006464, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_393 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((4046848 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((4153344 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((106496 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((212992 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((192512 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h393_hdr h393_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h393_hdr h393_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h393_hdr h393_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h393_hdr h393_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h393_hdr h393_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h393_hdr h393_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h393_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p431 : LeafParams :=
  ⟨240123904, 4259840, 4472832, 0, 212992, 96256, 192512, 350453, 558730, 10616, [(104857600, 112721920, 153098), (112721920, 119275520, 258443), (119275520, 124518400, 367094), (124518400, 127795200, 565219), (127795200, 129761280, 691636), (129761280, 130547712, 997514), (130547712, 130940928, 3229785), (130940928, 131072000, 3229785)]⟩
private theorem h431_hdr : checkLeafHeader p431 = true := by decide
private theorem h431_c0 : checkCells p431 (-131072000) [((-126842880), true), ((-122613760), false), ((-114155520), false), ((-97239040), false), ((-63406080), false), (4259840, false), (4472832, false), (54665216, false), (79761408, false), (92309504, false), (98583552, false), (101720576, false)] 101720576 = true := by decide
private theorem h431_c1 : checkCells p431 101720576 [(103289088, false), (104073344, false), (104465472, false), (104857600, true), (108789760, false), (109772800, false), (110755840, false), (111738880, true), (112230400, true), (112476160, false), (112721920, false), (113541120, false)] 113541120 = true := by decide
private theorem h431_c2 : checkCells p431 113541120 [(114360320, false), (115998720, false), (116817920, false), (117637120, true), (118046720, true), (118456320, true), (118865920, true), (119070720, false), (119275520, true), (119930880, true), (120586240, false), (121896960, true)] 121896960 = true := by decide
private theorem h431_c3 : checkCells p431 121896960 [(122552320, true), (122880000, true), (123207680, true), (123535360, true), (123863040, true), (124190720, true), (124272640, false), (124354560, true), (124518400, true), (124928000, false), (125337600, false), (126156800, false)] 126156800 = true := by decide
private theorem h431_c4 : checkCells p431 126156800 [(126976000, false), (127385600, false), (127590400, false), (127692800, true), (127795200, true), (127918080, true), (128040960, false), (128286720, false), (128778240, true), (129024000, true), (129269760, true), (129515520, true)] 129515520 = true := by decide
private theorem h431_c5 : checkCells p431 129515520 [(129576960, true), (129638400, true), (129761280, false), (129957888, false), (130154496, false), (130351104, false), (130400256, true), (130449408, false), (130547712, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_431 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((4259840 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((4472832 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((212992 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((96256 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((192512 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h431_hdr h431_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h431_hdr h431_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h431_hdr h431_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h431_hdr h431_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h431_hdr h431_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h431_hdr h431_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h431_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p476 : LeafParams :=
  ⟨240123904, 4952064, 4978688, 0, 212992, 0, 96256, 387196, 506805, 113, [(91750400, 104857600, 69086), (104857600, 112721920, 201903), (112721920, 119275520, 293170), (119275520, 124518400, 412605), (124518400, 127795200, 589552), (127795200, 129761280, 852223), (129761280, 130547712, 852698), (130547712, 130940928, 3335165), (130940928, 131072000, 13056915)]⟩
private theorem h476_hdr : checkLeafHeader p476 = true := by decide
private theorem h476_c0 : checkCells p476 (-131072000) [((-122570496), false), ((-114068992), false), ((-97065984), false), ((-63059968), false), (4952064, false), (4978688, false), (48364544, false), (70057472, false), (91750400, false), (98304000, false), (101580800, false), (103219200, false)] 103219200 = true := by decide
private theorem h476_c1 : checkCells p476 103219200 [(104857600, false), (108789760, true), (110755840, false), (111738880, false), (112721920, false), (114360320, false), (115998720, false), (117637120, false), (118456320, false), (119275520, false), (119930880, false), (120586240, false)] 120586240 = true := by decide
private theorem h476_c2 : checkCells p476 120586240 [(121896960, false), (122552320, false), (123207680, false), (123863040, false), (124190720, false), (124518400, false), (124928000, false), (125337600, false), (126156800, false), (126976000, false), (127385600, false), (127590400, false)] 127590400 = true := by decide
private theorem h476_c3 : checkCells p476 127590400 [(127795200, false), (128286720, false), (128778240, false), (129269760, false), (129515520, false), (129761280, true), (129957888, false), (130154496, false), (130351104, false), (130547712, false), (130744320, false), (130842624, false)] 130842624 = true := by decide
private theorem h476_c4 : checkCells p476 130842624 [(130940928, false), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_476 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((4952064 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((4978688 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((212992 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((96256 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h476_hdr h476_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h476_hdr h476_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h476_hdr h476_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h476_hdr h476_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h476_hdr h476_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h476_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (hc4)))))

private def p479 : LeafParams :=
  ⟨240123904, 4978688, 5005312, 0, 212992, 96256, 192512, 386777, 506955, 11383, [(91750400, 104857600, 57635), (104857600, 112721920, 219817), (112721920, 119275520, 284830), (119275520, 124518400, 398254), (124518400, 127795200, 601606), (127795200, 129761280, 736975), (129761280, 130547712, 1054550), (130547712, 130940928, 3334656), (130940928, 131072000, 3334656)]⟩
private theorem h479_hdr : checkLeafHeader p479 = true := by decide
private theorem h479_c0 : checkCells p479 (-131072000) [((-122568832), false), ((-114065664), false), ((-97059328), false), ((-63046656), false), (4978688, false), (5005312, false), (48377856, false), (70064128, false), (91750400, false), (98304000, false), (101580800, false), (103219200, false)] 103219200 = true := by decide
private theorem h479_c1 : checkCells p479 103219200 [(104038400, false), (104857600, false), (108789760, false), (110755840, false), (112721920, false), (114360320, false), (115998720, false), (117637120, false), (118456320, false), (118865920, false), (119275520, false), (119930880, false)] 119930880 = true := by decide
private theorem h479_c2 : checkCells p479 119930880 [(120586240, false), (121896960, false), (122552320, false), (123207680, false), (123863040, false), (124190720, false), (124518400, true), (125337600, true), (126156800, false), (126976000, false), (127385600, false), (127590400, false)] 127590400 = true := by decide
private theorem h479_c3 : checkCells p479 127590400 [(127795200, false), (128040960, false), (128286720, false), (128778240, false), (129269760, false), (129515520, false), (129761280, true), (130154496, false), (130351104, false), (130449408, false), (130547712, false), (130940928, false)] 130940928 = true := by decide
private theorem h479_c4 : checkCells p479 130940928 [(131072000, false)] 131072000 = true := by decide
theorem s2_leaf_479 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((4978688 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((5005312 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((212992 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((96256 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((192512 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h479_hdr h479_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h479_hdr h479_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h479_hdr h479_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h479_hdr h479_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h479_hdr h479_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h479_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (hc4)))))

private def p514 : LeafParams :=
  ⟨240123904, 4259840, 5111808, 1703936, 2555904, 770048, 1540096, 378265, 508032, 2218, [(91750400, 104857600, 43899), (104857600, 112721920, 162835), (112721920, 119275520, 172219), (119275520, 124518400, 172219), (124518400, 127795200, 554193), (127795200, 129761280, 2718792), (129761280, 130547712, 2718792), (130547712, 130940928, 2718792), (130940928, 131072000, 2718792)]⟩
private theorem h514_hdr : checkLeafHeader p514 = true := by decide
private theorem h514_c0 : checkCells p514 (-131072000) [((-122613760), true), ((-114155520), false), ((-97239040), false), ((-63406080), false), (4259840, false), (5111808, false), (48431104, false), (70090752, false), (91750400, false), (98304000, false), (101580800, false), (104857600, true)] 104857600 = true := by decide
private theorem h514_c1 : checkCells p514 104857600 [(108789760, false), (110755840, false), (112721920, true), (114360320, true), (115998720, false), (119275520, true), (121896960, false), (124518400, false), (126156800, false), (126259200, true), (126361600, false), (126566400, false)] 126566400 = true := by decide
private theorem h514_c2 : checkCells p514 126566400 [(126976000, false), (127795200, false), (129761280, false), (130547712, false), (130940928, false), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_514 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((4259840 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((5111808 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((1703936 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((2555904 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((770048 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((1540096 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h514_hdr h514_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h514_hdr h514_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h514_hdr h514_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h514_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (hc2)))

private def p536 : LeafParams :=
  ⟨240123904, 5111808, 5963776, 851968, 1703936, 770048, 1540096, 407444, 468584, 45705, [(91750400, 104857600, 100619), (104857600, 112721920, 202922), (112721920, 119275520, 285738), (119275520, 124518400, 389612), (124518400, 127795200, 498487), (127795200, 129761280, 547844), (129761280, 130547712, 547844), (130547712, 130940928, 547844), (130940928, 131072000, 547844)]⟩
private theorem h536_hdr : checkLeafHeader p536 = true := by decide
private theorem h536_c0 : checkCells p536 (-131072000) [((-122560512), true), ((-114049024), true), ((-97026048), false), ((-62980096), false), (5111808, false), (5963776, false), (48857088, false), (70303744, false), (81027072, false), (91750400, false), (98304000, false), (101580800, false)] 101580800 = true := by decide
private theorem h536_c1 : checkCells p536 101580800 [(103219200, false), (104857600, true), (106823680, true), (108789760, false), (110755840, false), (111738880, true), (112721920, true), (114360320, true), (115998720, false), (117637120, false), (118456320, true), (119275520, true)] 119275520 = true := by decide
private theorem h536_c2 : checkCells p536 119275520 [(120586240, true), (121896960, false), (123207680, true), (123863040, true), (124518400, true), (125337600, true), (126156800, false), (126976000, true), (127385600, true), (127795200, true), (128040960, true), (128286720, true)] 128286720 = true := by decide
private theorem h536_c3 : checkCells p536 128286720 [(128778240, true), (129269760, true), (129515520, true), (129761280, true), (129957888, true), (130154496, true), (130351104, false), (130547712, false), (130744320, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_536 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((5111808 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((5963776 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((851968 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((1703936 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((770048 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((1540096 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h536_hdr h536_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h536_hdr h536_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h536_hdr h536_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h536_hdr h536_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h536_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (hc3))))

private def p553 : LeafParams :=
  ⟨240123904, 3407872, 5111808, 3407872, 5111808, 1540096, 3080192, 369474, 509067, 4368, [(104857600, 112721920, 26508), (112721920, 119275520, 26508), (119275520, 124518400, 466310), (124518400, 127795200, 1910446), (127795200, 129761280, 1910446), (129761280, 130547712, 1910446), (130547712, 130940928, 1910446), (130940928, 131072000, 1910446)]⟩
private theorem h553_hdr : checkLeafHeader p553 = true := by decide
private theorem h553_c0 : checkCells p553 (-131072000) [((-122667008), true), ((-114262016), false), ((-97452032), false), ((-63832064), false), (3407872, false), (5111808, false), (54984704, false), (79921152, false), (92389376, false), (98623488, false), (104857600, true), (108789760, false)] 108789760 = true := by decide
private theorem h553_c1 : checkCells p553 108789760 [(112721920, false), (115998720, false), (119275520, false), (120586240, false), (121241600, false), (121405440, false), (121569280, true), (121896960, false), (124518400, true), (127795200, false), (129761280, false), (130547712, false)] 130547712 = true := by decide
private theorem h553_c2 : checkCells p553 130547712 [(130940928, false), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_553 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3407872 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((5111808 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((3407872 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((5111808 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((1540096 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((3080192 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h553_hdr h553_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h553_hdr h553_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h553_hdr h553_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h553_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (hc2)))

private def p561 : LeafParams :=
  ⟨240123904, 0, 3407872, 6815744, 10223616, 0, 3080192, 368368, 502737, 0, [(91750400, 104857600, 17088), (104857600, 112721920, 49934), (112721920, 119275520, 49934), (119275520, 124518400, 466876), (124518400, 127795200, 2060376), (127795200, 129761280, 2060376), (129761280, 130547712, 2060376), (130547712, 130940928, 2060376), (130940928, 131072000, 2060376)]⟩
private theorem h561_hdr : checkLeafHeader p561 = true := by decide
private theorem h561_c0 : checkCells p561 (-131072000) [((-114688000), true), ((-98304000), false), ((-65536000), false), (0, false), (3407872, false), (47579136, false), (69664768, false), (91750400, false), (98304000, false), (104857600, true), (112721920, true), (115998720, false)] 115998720 = true := by decide
private theorem h561_c1 : checkCells p561 115998720 [(119275520, false), (120586240, false), (121241600, false), (121896960, true), (124518400, false), (127795200, false), (129761280, false), (130547712, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_561 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3407872 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((6815744 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((10223616 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((3080192 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h561_hdr h561_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h561_hdr h561_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h561_hdr hbR (intervalNeg_trans hc0 (hc1))

private def p571 : LeafParams :=
  ⟨240123904, 6815744, 7667712, 851968, 1703936, 0, 1540096, 410358, 468209, 45439, [(91750400, 104857600, 87919), (104857600, 112721920, 196430), (112721920, 119275520, 280938), (119275520, 124518400, 385381), (124518400, 127795200, 494370), (127795200, 129761280, 543824), (129761280, 130547712, 543824), (130547712, 130940928, 543824), (130940928, 131072000, 543824)]⟩
private theorem h571_hdr : checkLeafHeader p571 = true := by decide
private theorem h571_c0 : checkCells p571 (-131072000) [((-122454016), true), ((-113836032), true), ((-96600064), false), ((-62128128), false), ((-27656192), false), (6815744, false), (7667712, false), (49709056, false), (70729728, false), (91750400, false), (98304000, false), (101580800, false)] 101580800 = true := by decide
private theorem h571_c1 : checkCells p571 101580800 [(103219200, false), (104857600, true), (108789760, true), (110755840, true), (112721920, true), (114360320, true), (115998720, false), (117637120, false), (118456320, true), (119275520, true), (120586240, true), (121896960, false)] 121896960 = true := by decide
private theorem h571_c2 : checkCells p571 121896960 [(123207680, true), (123863040, true), (124518400, true), (125337600, true), (126156800, true), (126976000, true), (127385600, true), (127795200, true), (128040960, true), (128286720, true), (128778240, true), (129269760, true)] 129269760 = true := by decide
private theorem h571_c3 : checkCells p571 129269760 [(129515520, true), (129761280, true), (129957888, true), (130154496, true), (130351104, true), (130547712, true), (130744320, true), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_571 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((6815744 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((7667712 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((851968 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((1703936 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((1540096 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h571_hdr h571_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h571_hdr h571_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h571_hdr h571_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h571_hdr h571_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h571_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (hc3))))

private def p611 : LeafParams :=
  ⟨240123904, 0, 13631488, 81788928, 95420416, 0, 6160384, 444726, 278950, 0, [(52428800, 73400320, 92239), (73400320, 91750400, 102610), (91750400, 104857600, 102610), (104857600, 112721920, 102610), (112721920, 119275520, 1094948), (119275520, 124518400, 1955952), (124518400, 127795200, 1955952), (127795200, 129761280, 1955952), (129761280, 130547712, 1955952), (130547712, 130940928, 1955952), (130940928, 131072000, 1955952)]⟩
private theorem h611_hdr : checkLeafHeader p611 = true := by decide
private theorem h611_c0 : checkCells p611 (-131072000) [(0, false), (13631488, false), (52428800, false), (73400320, false), (91750400, false), (104857600, false), (112721920, false), (119275520, false), (124518400, false), (127795200, false), (129761280, false), (130547712, false)] 130547712 = true := by decide
private theorem h611_c1 : checkCells p611 130547712 [(130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_611 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((13631488 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((81788928 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((95420416 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((6160384 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h611_hdr h611_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h611_hdr h611_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h611_hdr hbR (intervalNeg_trans hc0 (hc1))

end Erdos1038.Stage2Cert19
