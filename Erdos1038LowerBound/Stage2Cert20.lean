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
# Stage 2 Pure-Kernel Leaf Certificates — Shard 20

Verifies 26 Stage-2 leaves (1398 adaptive `t`-cells) using pure-kernel `by decide`.
-/

@[expose] public section

open scoped Real
open Polynomial Erdos1038.Canonical Erdos1038.CellEval

namespace Erdos1038.Stage2Cert20

private def p109 : LeafParams :=
  ⟨240123904, 2768896, 2875392, 0, 106496, 0, 96256, 280500, 653027, 10959, [(112721920, 119275520, 167642), (119275520, 124518400, 310187), (124518400, 127795200, 462613), (127795200, 129761280, 736891), (129761280, 130547712, 1125677), (130547712, 130940928, 1338068), (130940928, 131072000, 1338068)]⟩
private theorem h109_hdr : checkLeafHeader p109 = true := by decide
private theorem h109_c0 : checkCells p109 (-131072000) [((-128980736), true), ((-126889472), false), ((-122706944), false), ((-114341888), false), ((-97611776), false), ((-64151552), false), (2768896, false), (2875392, false), (57798656, false), (85260288, false), (98991104, false), (105856512, false)] 105856512 = true := by decide
private theorem h109_c1 : checkCells p109 105856512 [(109289216, false), (111005568, false), (111434656, false), (111863744, true), (112292832, true), (112507376, false), (112721920, false), (115998720, false), (116817920, false), (117637120, true), (118046720, true), (118456320, true)] 118456320 = true := by decide
private theorem h109_c2 : checkCells p109 118456320 [(118865920, true), (119070720, false), (119275520, false), (120586240, true), (121896960, false), (122552320, false), (123207680, false), (123535360, true), (123863040, true), (124190720, true), (124354560, false), (124518400, true)] 124518400 = true := by decide
private theorem h109_c3 : checkCells p109 124518400 [(124928000, true), (125337600, false), (126156800, false), (126566400, false), (126976000, true), (127180800, true), (127385600, true), (127590400, true), (127692800, false), (127795200, false), (128040960, false), (128286720, false)] 128286720 = true := by decide
private theorem h109_c4 : checkCells p109 128286720 [(128778240, false), (129269760, false), (129515520, false), (129638400, false), (129699840, true), (129761280, true), (129957888, true), (130154496, false), (130351104, false), (130449408, false), (130498560, true), (130523136, true)] 130523136 = true := by decide
private theorem h109_c5 : checkCells p109 130523136 [(130547712, true), (130572288, true), (130596864, false), (130646016, false), (130695168, false), (130744320, false), (130793472, false), (130842624, false), (130891776, false), (130940928, false), (131006464, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_109 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((2768896 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((2875392 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((106496 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((96256 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h109_hdr h109_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h109_hdr h109_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h109_hdr h109_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h109_hdr h109_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h109_hdr h109_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h109_hdr h109_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h109_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p110 : LeafParams :=
  ⟨240123904, 2768896, 2875392, 0, 106496, 96256, 192512, 282077, 650645, 11118, [(112721920, 119275520, 171231), (119275520, 124518400, 311636), (124518400, 127795200, 459164), (127795200, 129761280, 754081), (129761280, 130547712, 1146175), (130547712, 130940928, 1366422), (130940928, 131072000, 1366422)]⟩
private theorem h110_hdr : checkLeafHeader p110 = true := by decide
private theorem h110_c0 : checkCells p110 (-131072000) [((-126889472), true), ((-122706944), false), ((-114341888), false), ((-97611776), false), ((-64151552), false), (2768896, false), (2875392, false), (57798656, false), (85260288, false), (98991104, false), (105856512, false), (109289216, false)] 109289216 = true := by decide
private theorem h110_c1 : checkCells p110 109289216 [(111005568, false), (111434656, false), (111863744, true), (112292832, true), (112507376, false), (112721920, true), (115998720, false), (117637120, true), (118456320, false), (118865920, false), (119275520, true), (120586240, false)] 120586240 = true := by decide
private theorem h110_c2 : checkCells p110 120586240 [(121896960, false), (123207680, true), (123863040, true), (124190720, false), (124354560, true), (124518400, true), (124928000, false), (125337600, false), (126156800, false), (126976000, true), (127385600, false), (127590400, false)] 127590400 = true := by decide
private theorem h110_c3 : checkCells p110 127590400 [(127692800, true), (127795200, false), (128286720, false), (128778240, false), (129269760, false), (129515520, false), (129638400, true), (129761280, true), (129957888, false), (130154496, false), (130351104, false), (130449408, true)] 130449408 = true := by decide
private theorem h110_c4 : checkCells p110 130449408 [(130498560, true), (130523136, true), (130547712, true), (130572288, true), (130596864, false), (130646016, false), (130744320, false), (130842624, false), (130891776, false), (130940928, false), (131006464, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_110 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((2768896 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((2875392 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((106496 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((96256 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((192512 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h110_hdr h110_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h110_hdr h110_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h110_hdr h110_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h110_hdr h110_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h110_hdr h110_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h110_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (hc4)))))

private def p123 : LeafParams :=
  ⟨240123904, 2875392, 2981888, 212992, 425984, 0, 192512, 342461, 567059, 297, [(104857600, 112721920, 151455), (112721920, 119275520, 256978), (119275520, 124518400, 365127), (124518400, 127795200, 559129), (127795200, 129761280, 608492), (129761280, 130547712, 844953), (130547712, 130940928, 6366448), (130940928, 131072000, 6366448)]⟩
private theorem h123_hdr : checkLeafHeader p123 = true := by decide
private theorem h123_c0 : checkCells p123 (-131072000) [((-126886144), true), ((-122700288), false), ((-114328576), false), ((-97585152), false), ((-64098304), false), (2875392, false), (2981888, false), (53919744, false), (79388672, false), (92123136, false), (98490368, false), (101673984, false)] 101673984 = true := by decide
private theorem h123_c1 : checkCells p123 101673984 [(103265792, false), (104061696, false), (104459648, false), (104857600, true), (108789760, false), (109772800, false), (110755840, false), (111247360, true), (111738880, true), (112230400, true), (112476160, false), (112721920, false)] 112721920 = true := by decide
private theorem h123_c2 : checkCells p123 112721920 [(113541120, false), (114360320, false), (115998720, false), (116817920, false), (117637120, true), (118046720, true), (118456320, true), (118865920, true), (119070720, false), (119275520, true), (119603200, false), (119930880, false)] 119930880 = true := by decide
private theorem h123_c3 : checkCells p123 119930880 [(120586240, false), (121896960, false), (122552320, true), (122880000, true), (123043840, true), (123207680, true), (123371520, true), (123535360, true), (123699200, true), (123863040, true), (124190720, true), (124272640, false)] 124272640 = true := by decide
private theorem h123_c4 : checkCells p123 124272640 [(124354560, true), (124518400, true), (124928000, false), (125337600, false), (126156800, false), (126976000, false), (127385600, false), (127590400, false), (127692800, true), (127744000, true), (127795200, true), (127856640, true)] 127856640 = true := by decide
private theorem h123_c5 : checkCells p123 127856640 [(127918080, true), (128040960, true), (128286720, true), (128532480, true), (128778240, true), (129024000, false), (129269760, false), (129515520, false), (129761280, false), (130154496, false), (130351104, false), (130354176, false)] 130354176 = true := by decide
private theorem h123_c6 : checkCells p123 130354176 [(130357248, true), (130363392, true), (130375680, false), (130400256, false), (130449408, false), (130547712, false), (130940928, false), (131006464, false), (131039232, false), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_123 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((2875392 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((2981888 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((212992 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((425984 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((192512 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h123_hdr h123_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h123_hdr h123_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h123_hdr h123_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h123_hdr h123_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h123_hdr h123_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h123_hdr h123_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc6 := checkCells_cons_sound h123_hdr h123_c6 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h123_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (intervalNeg_trans hc5 (hc6)))))))

private def p130 : LeafParams :=
  ⟨240123904, 2768896, 2981888, 106496, 212992, 385024, 577536, 342790, 565364, 16008, [(104857600, 112721920, 152125), (112721920, 119275520, 253556), (119275520, 124518400, 371536), (124518400, 127795200, 539448), (127795200, 129761280, 871978), (129761280, 130547712, 1260512), (130547712, 130940928, 1260512), (130940928, 131072000, 1260512)]⟩
private theorem h130_hdr : checkLeafHeader p130 = true := by decide
private theorem h130_c0 : checkCells p130 (-131072000) [((-126889472), true), ((-122706944), false), ((-114341888), false), ((-97611776), false), ((-64151552), false), (2768896, false), (2981888, false), (53919744, false), (79388672, false), (92123136, false), (98490368, false), (101673984, false)] 101673984 = true := by decide
private theorem h130_c1 : checkCells p130 101673984 [(103265792, false), (104061696, false), (104459648, true), (104857600, false), (108789760, false), (110755840, false), (111738880, false), (112230400, true), (112721920, true), (113541120, false), (114360320, false), (115998720, false)] 115998720 = true := by decide
private theorem h130_c2 : checkCells p130 115998720 [(117637120, false), (118456320, false), (118865920, true), (119275520, true), (119930880, false), (120586240, false), (121896960, false), (123207680, false), (123863040, false), (124190720, true), (124518400, true), (125337600, true)] 125337600 = true := by decide
private theorem h130_c3 : checkCells p130 125337600 [(126156800, false), (126976000, false), (127180800, false), (127385600, true), (127590400, false), (127795200, false), (128286720, false), (128778240, false), (129024000, false), (129269760, true), (129392640, true), (129515520, true)] 129515520 = true := by decide
private theorem h130_c4 : checkCells p130 129515520 [(129638400, true), (129761280, true), (129957888, true), (130154496, false), (130351104, false), (130449408, false), (130547712, true), (130596864, false), (130646016, false), (130695168, true), (130744320, true), (130793472, true)] 130793472 = true := by decide
private theorem h130_c5 : checkCells p130 130793472 [(130842624, false), (130891776, false), (130940928, false), (131006464, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_130 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((2768896 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((2981888 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((106496 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((212992 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((385024 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((577536 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h130_hdr h130_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h130_hdr h130_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h130_hdr h130_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h130_hdr h130_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h130_hdr h130_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h130_hdr h130_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h130_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p178 : LeafParams :=
  ⟨240123904, 3088384, 3194880, 0, 106496, 192512, 385024, 344379, 564681, 12734, [(104857600, 112721920, 154596), (112721920, 119275520, 253894), (119275520, 124518400, 380880), (124518400, 127795200, 538645), (127795200, 129761280, 876014), (129761280, 130547712, 1346474), (130547712, 130940928, 1578789), (130940928, 131072000, 1578789)]⟩
private theorem h178_hdr : checkLeafHeader p178 = true := by decide
private theorem h178_c0 : checkCells p178 (-131072000) [((-128975744), true), ((-126879488), false), ((-122686976), false), ((-114301952), false), ((-97531904), false), ((-63991808), false), (3088384, false), (3194880, false), (54026240, false), (79441920, false), (92149760, false), (98503680, false)] 98503680 = true := by decide
private theorem h178_c1 : checkCells p178 98503680 [(101680640, false), (103269120, false), (104063360, false), (104460480, false), (104659040, true), (104857600, false), (108789760, false), (110755840, true), (111738880, true), (112230400, false), (112353280, true), (112476160, true)] 112476160 = true := by decide
private theorem h178_c2 : checkCells p178 112476160 [(112721920, true), (113541120, true), (114360320, false), (115998720, false), (116817920, false), (117637120, false), (118456320, true), (118865920, false), (119070720, true), (119275520, true), (119930880, true), (120586240, false)] 120586240 = true := by decide
private theorem h178_c3 : checkCells p178 120586240 [(121896960, false), (123207680, true), (123863040, false), (124026880, false), (124108800, false), (124190720, true), (124354560, true), (124518400, true), (124928000, false), (125337600, false), (126156800, false), (126976000, false)] 126976000 = true := by decide
private theorem h178_c4 : checkCells p178 126976000 [(127385600, false), (127488000, true), (127590400, true), (127795200, true), (128286720, false), (128778240, false), (129269760, false), (129392640, true), (129515520, true), (129638400, true), (129761280, true), (129957888, false)] 129957888 = true := by decide
private theorem h178_c5 : checkCells p178 129957888 [(130154496, false), (130351104, true), (130400256, true), (130449408, true), (130473984, true), (130486272, true), (130498560, true), (130504704, true), (130510848, true), (130516992, true), (130523136, true), (130535424, true)] 130535424 = true := by decide
private theorem h178_c6 : checkCells p178 130535424 [(130547712, true), (130560000, true), (130572288, true), (130596864, true), (130646016, true), (130695168, true), (130719744, true), (130744320, true), (130768896, true), (130793472, true), (130805760, true), (130818048, true)] 130818048 = true := by decide
private theorem h178_c7 : checkCells p178 130818048 [(130830336, true), (130842624, false), (130867200, false), (130891776, false), (130940928, false), (131006464, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_178 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3088384 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3194880 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((106496 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((192512 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((385024 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h178_hdr h178_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h178_hdr h178_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h178_hdr h178_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h178_hdr h178_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h178_hdr h178_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h178_hdr h178_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc6 := checkCells_cons_sound h178_hdr h178_c6 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc7 := checkCells_cons_sound h178_hdr h178_c7 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h178_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (intervalNeg_trans hc5 (intervalNeg_trans hc6 (hc7))))))))

private def p225 : LeafParams :=
  ⟨240123904, 2981888, 3194880, 0, 212992, 577536, 770048, 344425, 562948, 18124, [(104857600, 112721920, 151693), (112721920, 119275520, 252504), (119275520, 124518400, 368204), (124518400, 127795200, 555422), (127795200, 129761280, 872527), (129761280, 130547712, 1107487), (130547712, 130940928, 1107487), (130940928, 131072000, 1107487)]⟩
private theorem h225_hdr : checkLeafHeader p225 = true := by decide
private theorem h225_c0 : checkCells p225 (-131072000) [((-126882816), true), ((-122693632), false), ((-114315264), false), ((-97558528), false), ((-64045056), false), (2981888, false), (3194880, false), (54026240, false), (79441920, false), (92149760, false), (98503680, false), (101680640, false)] 101680640 = true := by decide
private theorem h225_c1 : checkCells p225 101680640 [(103269120, false), (104063360, false), (104857600, true), (108789760, false), (110755840, false), (111738880, false), (112230400, true), (112721920, true), (114360320, true), (115998720, false), (117637120, false), (118456320, false)] 118456320 = true := by decide
private theorem h225_c2 : checkCells p225 118456320 [(118865920, true), (119275520, true), (119930880, false), (120586240, false), (121896960, false), (123207680, false), (123535360, false), (123699200, false), (123863040, true), (124190720, true), (124518400, false), (125337600, false)] 125337600 = true := by decide
private theorem h225_c3 : checkCells p225 125337600 [(126156800, false), (126976000, false), (127180800, true), (127385600, true), (127795200, true), (128286720, false), (128778240, false), (129024000, false), (129269760, true), (129392640, true), (129515520, true), (129576960, true)] 129576960 = true := by decide
private theorem h225_c4 : checkCells p225 129576960 [(129638400, true), (129699840, true), (129761280, true), (129810432, true), (129859584, false), (129957888, false), (130154496, false), (130351104, true), (130449408, true), (130498560, true), (130523136, true), (130547712, true)] 130547712 = true := by decide
private theorem h225_c5 : checkCells p225 130547712 [(130572288, true), (130596864, false), (130646016, false), (130744320, false), (130842624, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_225 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((2981888 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3194880 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((212992 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((577536 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((770048 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h225_hdr h225_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h225_hdr h225_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h225_hdr h225_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h225_hdr h225_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h225_hdr h225_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h225_hdr h225_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h225_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p230 : LeafParams :=
  ⟨240123904, 2981888, 3194880, 212992, 425984, 577536, 770048, 344647, 562066, 21258, [(104857600, 112721920, 150896), (112721920, 119275520, 250549), (119275520, 124518400, 366003), (124518400, 127795200, 539982), (127795200, 129761280, 805673), (129761280, 130547712, 1022366), (130547712, 130940928, 1022366), (130940928, 131072000, 1022366)]⟩
private theorem h230_hdr : checkLeafHeader p230 = true := by decide
private theorem h230_c0 : checkCells p230 (-131072000) [((-126882816), true), ((-122693632), false), ((-114315264), false), ((-97558528), false), ((-64045056), false), (2981888, false), (3194880, false), (54026240, false), (79441920, false), (92149760, false), (98503680, false), (101680640, false)] 101680640 = true := by decide
private theorem h230_c1 : checkCells p230 101680640 [(103269120, false), (104857600, true), (108789760, false), (110755840, false), (111738880, false), (112721920, true), (114360320, true), (115998720, false), (117637120, false), (118456320, false), (118865920, true), (119275520, false)] 119275520 = true := by decide
private theorem h230_c2 : checkCells p230 119275520 [(120586240, true), (121896960, false), (123207680, false), (123863040, true), (124190720, false), (124518400, false), (125337600, false), (126156800, false), (126976000, false), (127385600, true), (127795200, true), (128286720, false)] 128286720 = true := by decide
private theorem h230_c3 : checkCells p230 128286720 [(128778240, false), (129024000, false), (129269760, true), (129515520, true), (129638400, true), (129761280, true), (129859584, true), (129957888, false), (130154496, false), (130351104, false), (130449408, false), (130547712, true)] 130547712 = true := by decide
private theorem h230_c4 : checkCells p230 130547712 [(130596864, false), (130646016, false), (130744320, false), (130842624, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_230 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((2981888 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3194880 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((212992 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((425984 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((577536 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((770048 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h230_hdr h230_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h230_hdr h230_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h230_hdr h230_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h230_hdr h230_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h230_hdr h230_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h230_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (hc4)))))

private def p240 : LeafParams :=
  ⟨240123904, 2555904, 2768896, 638976, 851968, 385024, 770048, 284805, 643078, 25886, [(112721920, 119275520, 162901), (119275520, 124518400, 288615), (124518400, 127795200, 436767), (127795200, 129761280, 601564), (129761280, 130547712, 659943), (130547712, 130940928, 659943), (130940928, 131072000, 659943)]⟩
private theorem h240_hdr : checkLeafHeader p240 = true := by decide
private theorem h240_c0 : checkCells p240 (-131072000) [((-126896128), true), ((-122720256), false), ((-114368512), false), ((-97665024), false), ((-64258048), false), (2555904, false), (2768896, false), (57745408, false), (85233664, false), (98977792, false), (105849856, false), (109285888, false)] 109285888 = true := by decide
private theorem h240_c1 : checkCells p240 109285888 [(111003904, false), (112721920, true), (115998720, false), (117637120, false), (118456320, false), (118865920, true), (119275520, true), (120586240, true), (121896960, false), (123207680, false), (123535360, false), (123863040, true)] 123863040 = true := by decide
private theorem h240_c2 : checkCells p240 123863040 [(124190720, true), (124518400, true), (125337600, true), (126156800, false), (126976000, false), (127180800, true), (127385600, true), (127590400, true), (127795200, true), (128040960, false), (128286720, false), (128778240, false)] 128778240 = true := by decide
private theorem h240_c3 : checkCells p240 128778240 [(129269760, true), (129515520, true), (129638400, true), (129699840, true), (129761280, true), (129810432, true), (129859584, true), (129957888, true), (130056192, true), (130154496, true), (130252800, true), (130351104, true)] 130351104 = true := by decide
private theorem h240_c4 : checkCells p240 130351104 [(130449408, true), (130547712, true), (130596864, true), (130646016, true), (130744320, true), (130842624, true), (130940928, false), (131006464, false), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_240 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((2555904 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((2768896 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((638976 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((851968 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((385024 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((770048 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h240_hdr h240_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h240_hdr h240_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h240_hdr h240_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h240_hdr h240_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h240_hdr h240_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h240_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (hc4)))))

private def p248 : LeafParams :=
  ⟨240123904, 3194880, 3407872, 425984, 638976, 385024, 770048, 346541, 559357, 25292, [(104857600, 112721920, 150180), (112721920, 119275520, 248225), (119275520, 124518400, 362937), (124518400, 127795200, 526578), (127795200, 129761280, 741389), (129761280, 130547712, 858422), (130547712, 130940928, 858422), (130940928, 131072000, 858422)]⟩
private theorem h248_hdr : checkLeafHeader p248 = true := by decide
private theorem h248_c0 : checkCells p248 (-131072000) [((-126876160), true), ((-122680320), false), ((-114288640), false), ((-97505280), false), ((-63938560), false), (3194880, false), (3407872, false), (54132736, false), (79495168, false), (92176384, false), (98516992, false), (101687296, false)] 101687296 = true := by decide
private theorem h248_c1 : checkCells p248 101687296 [(103272448, false), (104065024, false), (104857600, true), (108789760, false), (110755840, false), (111738880, false), (112230400, true), (112721920, true), (114360320, true), (115998720, false), (117637120, false), (118456320, false)] 118456320 = true := by decide
private theorem h248_c2 : checkCells p248 118456320 [(118865920, true), (119275520, true), (119930880, false), (120586240, false), (121896960, false), (123207680, false), (123535360, false), (123863040, true), (124190720, true), (124518400, true), (125337600, true), (126156800, false)] 126156800 = true := by decide
private theorem h248_c3 : checkCells p248 126156800 [(126976000, false), (127180800, true), (127385600, true), (127590400, true), (127795200, true), (128286720, true), (128778240, false), (129024000, true), (129269760, true), (129392640, true), (129515520, true), (129576960, true)] 129576960 = true := by decide
private theorem h248_c4 : checkCells p248 129576960 [(129638400, true), (129699840, true), (129761280, true), (129810432, true), (129859584, true), (129957888, true), (130154496, true), (130252800, true), (130351104, true), (130449408, true), (130498560, true), (130547712, true)] 130547712 = true := by decide
private theorem h248_c5 : checkCells p248 130547712 [(130572288, true), (130596864, true), (130646016, true), (130695168, true), (130744320, true), (130842624, true), (130940928, true), (131006464, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_248 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3194880 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3407872 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((425984 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((638976 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((385024 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((770048 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h248_hdr h248_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h248_hdr h248_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h248_hdr h248_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h248_hdr h248_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h248_hdr h248_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h248_hdr h248_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h248_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p279 : LeafParams :=
  ⟨240123904, 1703936, 2129920, 0, 851968, 2310144, 3080192, 291413, 627367, 33943, [(112721920, 119275520, 190188), (119275520, 124518400, 341929), (124518400, 127795200, 481804), (127795200, 129761280, 481804), (129761280, 130547712, 481804), (130547712, 130940928, 481804), (130940928, 131072000, 481804)]⟩
private theorem h279_hdr : checkLeafHeader p279 = true := by decide
private theorem h279_c0 : checkCells p279 (-131072000) [((-122773504), true), ((-114475008), false), ((-97878016), false), ((-64684032), false), (1703936, false), (2129920, false), (57425920, false), (85073920, false), (98897920, false), (105809920, false), (109265920, false), (112721920, true)] 112721920 = true := by decide
private theorem h279_c1 : checkCells p279 112721920 [(115998720, false), (117637120, true), (119275520, true), (120586240, false), (121241600, false), (121896960, true), (123207680, true), (123863040, true), (124518400, true), (125337600, true), (126156800, false), (126976000, false)] 126976000 = true := by decide
private theorem h279_c2 : checkCells p279 126976000 [(127795200, true), (128286720, true), (128778240, true), (129024000, true), (129269760, true), (129515520, true), (129761280, false), (129957888, false), (130154496, false), (130547712, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_279 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((1703936 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((2129920 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((851968 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((2310144 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((3080192 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h279_hdr h279_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h279_hdr h279_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h279_hdr h279_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h279_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (hc2)))

private def p291 : LeafParams :=
  ⟨240123904, 2555904, 3407872, 851968, 1703936, 2310144, 3080192, 353081, 540360, 44009, [(104857600, 112721920, 153224), (112721920, 119275520, 256554), (119275520, 124518400, 381793), (124518400, 127795200, 505147), (127795200, 129761280, 505147), (129761280, 130547712, 505147), (130547712, 130940928, 505147), (130940928, 131072000, 505147)]⟩
private theorem h291_hdr : checkLeafHeader p291 = true := by decide
private theorem h291_c0 : checkCells p291 (-131072000) [((-122720256), true), ((-114368512), false), ((-97665024), false), ((-64258048), false), (2555904, false), (3407872, false), (54132736, false), (79495168, false), (92176384, false), (98516992, false), (101687296, false), (104857600, true)] 104857600 = true := by decide
private theorem h291_c1 : checkCells p291 104857600 [(108789760, false), (110755840, true), (112721920, true), (115998720, false), (117637120, true), (119275520, true), (120586240, false), (121896960, true), (123207680, true), (124518400, true), (125337600, false), (126156800, false)] 126156800 = true := by decide
private theorem h291_c2 : checkCells p291 126156800 [(126976000, false), (127795200, true), (128286720, false), (128778240, false), (129269760, true), (129761280, true), (129957888, true), (130154496, false), (130547712, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_291 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((2555904 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3407872 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((851968 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((1703936 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((2310144 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((3080192 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h291_hdr h291_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h291_hdr h291_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h291_hdr h291_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h291_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (hc2)))

private def p293 : LeafParams :=
  ⟨240123904, 1703936, 2129920, 1703936, 2555904, 770048, 1540096, 287280, 632360, 1672, [(112721920, 119275520, 78934), (119275520, 124518400, 78934), (124518400, 127795200, 483598), (127795200, 129761280, 2379748), (129761280, 130547712, 2379748), (130547712, 130940928, 2379748), (130940928, 131072000, 2379748)]⟩
private theorem h293_hdr : checkLeafHeader p293 = true := by decide
private theorem h293_c0 : checkCells p293 (-131072000) [((-126922752), true), ((-122773504), false), ((-114475008), false), ((-97878016), false), ((-64684032), false), (1703936, false), (2129920, false), (57425920, false), (85073920, false), (98897920, false), (105809920, false), (109265920, false)] 109265920 = true := by decide
private theorem h293_c1 : checkCells p293 109265920 [(110993920, false), (111857920, true), (112073920, true), (112289920, true), (112505920, true), (112721920, true), (114360320, true), (115179520, true), (115998720, true), (116817920, true), (117637120, true), (119275520, true)] 119275520 = true := by decide
private theorem h293_c2 : checkCells p293 119275520 [(121896960, true), (122552320, false), (123207680, false), (124518400, false), (126156800, false), (126208000, false), (126233600, false), (126246400, false), (126259200, true), (126361600, true), (126566400, false), (126976000, false)] 126976000 = true := by decide
private theorem h293_c3 : checkCells p293 126976000 [(127795200, false), (129761280, false), (130547712, false), (130940928, false), (131006464, false), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_293 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((1703936 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((2129920 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((1703936 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((2555904 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((770048 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((1540096 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h293_hdr h293_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h293_hdr h293_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h293_hdr h293_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h293_hdr h293_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h293_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (hc3))))

private def p321 : LeafParams :=
  ⟨240123904, 0, 1703936, 3407872, 5111808, 0, 1540096, 277774, 641839, 0, [(112721920, 119275520, 75392), (119275520, 124518400, 75392), (124518400, 127795200, 482568), (127795200, 129761280, 2461495), (129761280, 130547712, 2461495), (130547712, 130940928, 2461495), (130940928, 131072000, 2461495)]⟩
private theorem h321_hdr : checkLeafHeader p321 = true := by decide
private theorem h321_c0 : checkCells p321 (-131072000) [((-122880000), true), ((-114688000), false), ((-98304000), false), ((-65536000), false), (0, false), (1703936, false), (57212928, false), (84967424, false), (98844672, false), (105783296, false), (109252608, false), (110987264, false)] 110987264 = true := by decide
private theorem h321_c1 : checkCells p321 110987264 [(112721920, true), (115998720, true), (119275520, true), (121896960, false), (123207680, true), (124518400, false), (126156800, false), (126208000, false), (126259200, true), (126361600, false), (126566400, false), (126976000, false)] 126976000 = true := by decide
private theorem h321_c2 : checkCells p321 126976000 [(127795200, false), (129761280, false), (130547712, false), (130940928, false), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_321 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((1703936 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((3407872 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((5111808 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((1540096 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h321_hdr h321_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h321_hdr h321_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h321_hdr h321_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h321_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (hc2)))

private def p324 : LeafParams :=
  ⟨240123904, 0, 1703936, 4259840, 5111808, 1540096, 3080192, 343690, 539224, 4432, [(119275520, 124518400, 465848), (124518400, 127795200, 1880396), (127795200, 129761280, 1880396), (129761280, 130547712, 1880396), (130547712, 130940928, 1880396), (130940928, 131072000, 1880396)]⟩
private theorem h324_hdr : checkLeafHeader p324 = true := by decide
private theorem h324_c0 : checkCells p324 (-131072000) [((-122880000), true), ((-114688000), false), ((-98304000), false), ((-65536000), false), (0, false), (1703936, false), (60489728, false), (89882624, false), (97230848, false), (104579072, false), (111927296, true), (115601408, false)] 115601408 = true := by decide
private theorem h324_c1 : checkCells p324 115601408 [(116060672, false), (116519936, false), (117438464, false), (119275520, false), (120586240, false), (121241600, false), (121405440, false), (121569280, true), (121896960, false), (124518400, true), (127795200, false), (129761280, false)] 129761280 = true := by decide
private theorem h324_c2 : checkCells p324 129761280 [(130547712, false), (130940928, false), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_324 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((1703936 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((4259840 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((5111808 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((1540096 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((3080192 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h324_hdr h324_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h324_hdr h324_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h324_hdr h324_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h324_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (hc2)))

private def p341 : LeafParams :=
  ⟨240123904, 3447808, 3461120, 0, 106496, 0, 48128, 344805, 565901, 50, [(104857600, 112721920, 154909), (112721920, 119275520, 258215), (119275520, 124518400, 386495), (124518400, 127795200, 565352), (127795200, 129761280, 822316), (129761280, 130547712, 1328920), (130547712, 130940928, 1499229), (130940928, 131072000, 12639846)]⟩
private theorem h341_hdr : checkLeafHeader p341 = true := by decide
private theorem h341_c0 : checkCells p341 (-131072000) [((-126868256), false), ((-122664512), false), ((-114257024), false), ((-97442048), false), ((-63812096), false), (3447808, false), (3461120, false), (54159360, false), (79508480, false), (92183040, false), (98520320, false), (101688960, false)] 101688960 = true := by decide
private theorem h341_c1 : checkCells p341 101688960 [(103273280, false), (104857600, false), (108789760, false), (110755840, false), (111738880, false), (112230400, false), (112721920, false), (114360320, false), (115998720, false), (116817920, false), (117637120, false), (118456320, false)] 118456320 = true := by decide
private theorem h341_c2 : checkCells p341 118456320 [(118865920, false), (119275520, false), (119930880, false), (120586240, false), (121896960, false), (122552320, false), (123207680, false), (123863040, false), (124190720, false), (124518400, false), (124928000, false), (125337600, false)] 125337600 = true := by decide
private theorem h341_c3 : checkCells p341 125337600 [(126156800, false), (126976000, true), (127385600, false), (127590400, false), (127795200, false), (128040960, false), (128286720, false), (128778240, false), (129024000, false), (129269760, false), (129392640, false), (129515520, false)] 129515520 = true := by decide
private theorem h341_c4 : checkCells p341 129515520 [(129638400, false), (129699840, false), (129761280, false), (129957888, false), (130154496, false), (130351104, false), (130547712, false), (130744320, false), (130842624, false), (130891776, false), (130916352, false), (130940928, false)] 130940928 = true := by decide
private theorem h341_c5 : checkCells p341 130940928 [(131072000, false)] 131072000 = true := by decide
theorem s2_leaf_341 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3447808 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3461120 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((106496 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((48128 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h341_hdr h341_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h341_hdr h341_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h341_hdr h341_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h341_hdr h341_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h341_hdr h341_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h341_hdr h341_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h341_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p354 : LeafParams :=
  ⟨240123904, 3540992, 3567616, 0, 106496, 0, 192512, 346272, 563564, 12455, [(104857600, 112721920, 154758), (112721920, 119275520, 254463), (119275520, 124518400, 386543), (124518400, 127795200, 537870), (127795200, 129761280, 859106), (129761280, 130547712, 1293041), (130547712, 130940928, 1536677), (130940928, 131072000, 1536677)]⟩
private theorem h354_hdr : checkLeafHeader p354 = true := by decide
private theorem h354_c0 : checkCells p354 (-131072000) [((-128968672), true), ((-126865344), false), ((-122658688), false), ((-114245376), false), ((-97418752), false), ((-63765504), false), (3540992, false), (3567616, false), (54212608, false), (79535104, false), (92196352, false), (98526976, false)] 98526976 = true := by decide
private theorem h354_c1 : checkCells p354 98526976 [(101692288, false), (103274944, true), (103670608, false), (104066272, true), (104461936, true), (104659768, false), (104857600, false), (108789760, false), (109772800, false), (110755840, true), (111247360, true), (111738880, true)] 111738880 = true := by decide
private theorem h354_c2 : checkCells p354 111738880 [(112230400, true), (112476160, true), (112721920, true), (113541120, true), (114360320, false), (115998720, false), (116817920, true), (117227520, true), (117637120, true), (118046720, true), (118456320, true), (118865920, true)] 118865920 = true := by decide
private theorem h354_c3 : checkCells p354 118865920 [(119070720, false), (119275520, true), (119930880, true), (120586240, false), (121896960, false), (122552320, false), (123207680, true), (123535360, true), (123863040, true), (124190720, true), (124272640, false), (124354560, true)] 124354560 = true := by decide
private theorem h354_c4 : checkCells p354 124354560 [(124518400, true), (124723200, false), (124928000, false), (125337600, false), (126156800, false), (126566400, false), (126976000, true), (127385600, true), (127590400, false), (127692800, true), (127795200, false), (128040960, false)] 128040960 = true := by decide
private theorem h354_c5 : checkCells p354 128040960 [(128286720, false), (128778240, false), (129269760, false), (129515520, false), (129576960, true), (129638400, true), (129699840, true), (129761280, false), (129957888, true), (130154496, false), (130351104, false), (130400256, true)] 130400256 = true := by decide
private theorem h354_c6 : checkCells p354 130400256 [(130449408, true), (130473984, true), (130486272, true), (130498560, true), (130510848, true), (130523136, true), (130535424, true), (130547712, true), (130560000, true), (130572288, true), (130596864, true), (130646016, true)] 130646016 = true := by decide
private theorem h354_c7 : checkCells p354 130646016 [(130695168, true), (130744320, true), (130768896, true), (130793472, true), (130818048, true), (130842624, true), (130867200, false), (130891776, false), (130940928, false), (131006464, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_354 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3540992 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3567616 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((106496 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((192512 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h354_hdr h354_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h354_hdr h354_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h354_hdr h354_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h354_hdr h354_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h354_hdr h354_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h354_hdr h354_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc6 := checkCells_cons_sound h354_hdr h354_c6 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc7 := checkCells_cons_sound h354_hdr h354_c7 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h354_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (intervalNeg_trans hc5 (intervalNeg_trans hc6 (hc7))))))))

private def p424 : LeafParams :=
  ⟨240123904, 3833856, 4259840, 1277952, 1703936, 0, 770048, 351480, 551999, 0, [(104857600, 112721920, 145444), (112721920, 119275520, 245587), (119275520, 124518400, 277180), (124518400, 127795200, 277180), (127795200, 129761280, 921513), (129761280, 130547712, 4367544), (130547712, 130940928, 4367544), (130940928, 131072000, 4367544)]⟩
private theorem h424_hdr : checkLeafHeader p424 = true := by decide
private theorem h424_c0 : checkCells p424 (-131072000) [((-122640384), true), ((-114208768), false), ((-97345536), false), ((-63619072), false), (3833856, false), (4259840, false), (54558720, false), (79708160, false), (92282880, false), (98570240, false), (101713920, false), (103285760, false)] 103285760 = true := by decide
private theorem h424_c1 : checkCells p424 103285760 [(104857600, true), (108789760, false), (110755840, false), (111738880, false), (112721920, true), (114360320, true), (115998720, false), (117637120, false), (118456320, false), (118865920, true), (119275520, true), (119930880, true)] 119930880 = true := by decide
private theorem h424_c2 : checkCells p424 119930880 [(120586240, true), (121896960, true), (123207680, true), (124518400, true), (126156800, true), (126976000, false), (127795200, false), (128778240, false), (128901120, false), (128962560, false), (129024000, true), (129269760, false)] 129269760 = true := by decide
private theorem h424_c3 : checkCells p424 129269760 [(129761280, false), (130547712, false), (130940928, false), (131006464, false), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_424 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3833856 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((4259840 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((1277952 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((1703936 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((770048 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h424_hdr h424_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h424_hdr h424_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h424_hdr h424_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h424_hdr h424_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h424_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (hc3))))

private def p429 : LeafParams :=
  ⟨240123904, 4259840, 4366336, 0, 212992, 0, 96256, 350293, 559505, 102, [(104857600, 112721920, 155498), (112721920, 119275520, 260511), (119275520, 124518400, 379179), (124518400, 127795200, 552311), (127795200, 129761280, 800270), (129761280, 130547712, 800826), (130547712, 130940928, 3279619), (130940928, 131072000, 12122241)]⟩
private theorem h429_hdr : checkLeafHeader p429 = true := by decide
private theorem h429_c0 : checkCells p429 (-131072000) [((-126842880), true), ((-122613760), false), ((-114155520), false), ((-97239040), false), ((-63406080), false), (4259840, false), (4366336, false), (54611968, false), (79734784, false), (92296192, false), (98576896, false), (101717248, false)] 101717248 = true := by decide
private theorem h429_c1 : checkCells p429 101717248 [(103287424, false), (104072512, false), (104465056, false), (104857600, false), (108789760, false), (110755840, false), (111738880, false), (112230400, false), (112721920, false), (114360320, true), (115998720, false), (116817920, false)] 116817920 = true := by decide
private theorem h429_c2 : checkCells p429 116817920 [(117637120, false), (118456320, false), (118865920, false), (119275520, false), (119930880, false), (120586240, false), (121896960, false), (122552320, false), (123207680, true), (123535360, true), (123699200, true), (123863040, true)] 123863040 = true := by decide
private theorem h429_c3 : checkCells p429 123863040 [(124026880, true), (124190720, false), (124354560, false), (124518400, false), (124928000, false), (125337600, false), (126156800, false), (126566400, false), (126976000, false), (127385600, false), (127590400, false), (127692800, false)] 127692800 = true := by decide
private theorem h429_c4 : checkCells p429 127692800 [(127795200, false), (128040960, false), (128286720, false), (128778240, false), (129269760, false), (129515520, false), (129638400, false), (129761280, false), (129859584, false), (129957888, false), (130154496, false), (130351104, false)] 130351104 = true := by decide
private theorem h429_c5 : checkCells p429 130351104 [(130547712, true), (130744320, false), (130940928, false), (131006464, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_429 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((4259840 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((4366336 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((212992 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((96256 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h429_hdr h429_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h429_hdr h429_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h429_hdr h429_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h429_hdr h429_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h429_hdr h429_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h429_hdr h429_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h429_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p434 : LeafParams :=
  ⟨240123904, 4526080, 4552704, 0, 212992, 0, 192512, 351918, 557240, 10618, [(104857600, 112721920, 153038), (112721920, 119275520, 258524), (119275520, 124518400, 367219), (124518400, 127795200, 565433), (127795200, 129761280, 691860), (129761280, 130547712, 997864), (130547712, 130940928, 3231411), (130940928, 131072000, 3231411)]⟩
private theorem h434_hdr : checkLeafHeader p434 = true := by decide
private theorem h434_c0 : checkCells p434 (-131072000) [((-126834560), true), ((-122597120), false), ((-114122240), false), ((-97172480), false), ((-63272960), false), (4526080, false), (4552704, false), (54705152, false), (79781376, false), (92319488, false), (98588544, false), (101723072, false)] 101723072 = true := by decide
private theorem h434_c1 : checkCells p434 101723072 [(103290336, false), (104073968, true), (104465784, false), (104857600, true), (108789760, false), (109772800, false), (110755840, true), (111738880, true), (112230400, true), (112476160, false), (112721920, true), (113541120, false)] 113541120 = true := by decide
private theorem h434_c2 : checkCells p434 113541120 [(114360320, false), (115998720, false), (116817920, false), (117637120, true), (118046720, true), (118456320, true), (118865920, true), (119070720, true), (119275520, true), (119930880, true), (120586240, false), (121896960, true)] 121896960 = true := by decide
private theorem h434_c3 : checkCells p434 121896960 [(122552320, true), (122880000, true), (123207680, true), (123535360, true), (123863040, true), (124190720, true), (124272640, false), (124354560, true), (124518400, true), (124928000, true), (125337600, false), (126156800, false)] 126156800 = true := by decide
private theorem h434_c4 : checkCells p434 126156800 [(126976000, false), (127385600, false), (127590400, false), (127692800, true), (127795200, true), (127918080, true), (128040960, false), (128286720, false), (128778240, true), (129024000, true), (129269760, true), (129515520, true)] 129515520 = true := by decide
private theorem h434_c5 : checkCells p434 129515520 [(129576960, true), (129638400, true), (129761280, true), (129957888, false), (130154496, false), (130351104, false), (130400256, true), (130449408, false), (130547712, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_434 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((4526080 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((4552704 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((212992 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((192512 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h434_hdr h434_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h434_hdr h434_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h434_hdr h434_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h434_hdr h434_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h434_hdr h434_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h434_hdr h434_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h434_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p440 : LeafParams :=
  ⟨240123904, 4632576, 4659200, 0, 212992, 0, 96256, 351449, 558578, 102, [(104857600, 112721920, 153565), (112721920, 119275520, 259618), (119275520, 124518400, 378522), (124518400, 127795200, 551757), (127795200, 129761280, 799438), (129761280, 130547712, 799999), (130547712, 130940928, 3283515), (130940928, 131072000, 12099255)]⟩
private theorem h440_hdr : checkLeafHeader p440 = true := by decide
private theorem h440_c0 : checkCells p440 (-131072000) [((-122590464), true), ((-114108928), false), ((-97145856), false), ((-63219712), false), (4632576, false), (4659200, false), (54758400, false), (79808000, false), (92332800, false), (98595200, false), (101726400, false), (103292000, false)] 103292000 = true := by decide
private theorem h440_c1 : checkCells p440 103292000 [(104857600, false), (108789760, false), (110755840, false), (111738880, false), (112721920, true), (114360320, false), (115998720, false), (117637120, false), (118456320, false), (118865920, false), (119275520, false), (119930880, false)] 119930880 = true := by decide
private theorem h440_c2 : checkCells p440 119930880 [(120586240, false), (121896960, false), (122552320, false), (123207680, false), (123863040, true), (124190720, false), (124354560, false), (124518400, false), (124928000, false), (125337600, false), (126156800, false), (126976000, false)] 126976000 = true := by decide
private theorem h440_c3 : checkCells p440 126976000 [(127385600, false), (127590400, false), (127795200, false), (128286720, true), (128778240, false), (129269760, false), (129515520, false), (129638400, false), (129761280, false), (129957888, true), (130154496, false), (130351104, false)] 130351104 = true := by decide
private theorem h440_c4 : checkCells p440 130351104 [(130547712, false), (130744320, false), (130940928, false), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_440 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((4632576 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((4659200 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((212992 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((96256 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h440_hdr h440_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h440_hdr h440_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h440_hdr h440_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h440_hdr h440_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h440_hdr h440_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h440_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (hc4)))))

private def p478 : LeafParams :=
  ⟨240123904, 4978688, 5005312, 0, 212992, 0, 96256, 390599, 501859, 114, [(91750400, 104857600, 75526), (104857600, 112721920, 207087), (112721920, 119275520, 296241), (119275520, 124518400, 415848), (124518400, 127795200, 593179), (127795200, 129761280, 857250), (129761280, 130547712, 857718), (130547712, 130940928, 3341179), (130940928, 131072000, 13146329)]⟩
private theorem h478_hdr : checkLeafHeader p478 = true := by decide
private theorem h478_c0 : checkCells p478 (-131072000) [((-122568832), false), ((-114065664), false), ((-97059328), false), ((-63046656), false), (4978688, false), (5005312, false), (48377856, false), (70064128, false), (91750400, false), (98304000, false), (101580800, false), (103219200, false)] 103219200 = true := by decide
private theorem h478_c1 : checkCells p478 103219200 [(104857600, false), (108789760, true), (110755840, false), (111738880, false), (112721920, false), (114360320, false), (115998720, false), (117637120, false), (118456320, false), (119275520, false), (119930880, false), (120586240, false)] 120586240 = true := by decide
private theorem h478_c2 : checkCells p478 120586240 [(121896960, false), (122552320, false), (123207680, false), (123863040, false), (124190720, false), (124518400, false), (124928000, false), (125337600, false), (126156800, false), (126976000, false), (127385600, false), (127590400, false)] 127590400 = true := by decide
private theorem h478_c3 : checkCells p478 127590400 [(127795200, false), (128286720, false), (128778240, false), (129269760, false), (129515520, false), (129761280, true), (129957888, false), (130154496, false), (130351104, false), (130547712, false), (130744320, false), (130842624, false)] 130842624 = true := by decide
private theorem h478_c4 : checkCells p478 130842624 [(130940928, false), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_478 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((4978688 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((5005312 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((212992 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((96256 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h478_hdr h478_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h478_hdr h478_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h478_hdr h478_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h478_hdr h478_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h478_hdr h478_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h478_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (hc4)))))

private def p524 : LeafParams :=
  ⟨240123904, 5111808, 5537792, 0, 425984, 385024, 770048, 408996, 472318, 27331, [(91750400, 104857600, 81994), (104857600, 112721920, 283837), (112721920, 119275520, 283837), (119275520, 124518400, 414890), (124518400, 127795200, 598058), (127795200, 129761280, 815470), (129761280, 130547712, 815470), (130547712, 130940928, 815470), (130940928, 131072000, 815470)]⟩
private theorem h524_hdr : checkLeafHeader p524 = true := by decide
private theorem h524_c0 : checkCells p524 (-131072000) [((-122560512), true), ((-114049024), false), ((-97026048), false), ((-62980096), false), (5111808, false), (5537792, false), (48644096, false), (70197248, false), (80973824, false), (91750400, false), (98304000, false), (101580800, true)] 101580800 = true := by decide
private theorem h524_c1 : checkCells p524 101580800 [(103219200, true), (104038400, false), (104857600, true), (108789760, false), (112721920, false), (115998720, true), (117637120, false), (118456320, false), (118865920, true), (119275520, true), (120586240, true), (121896960, false)] 121896960 = true := by decide
private theorem h524_c2 : checkCells p524 121896960 [(123207680, false), (123863040, true), (124190720, true), (124518400, true), (125337600, true), (126156800, false), (126976000, false), (127385600, true), (127590400, true), (127795200, true), (128286720, true), (128778240, false)] 128778240 = true := by decide
private theorem h524_c3 : checkCells p524 128778240 [(129269760, true), (129515520, true), (129761280, true), (129859584, true), (129957888, true), (130056192, true), (130154496, true), (130252800, false), (130351104, false), (130547712, false), (130744320, false), (130940928, false)] 130940928 = true := by decide
private theorem h524_c4 : checkCells p524 130940928 [(131072000, false)] 131072000 = true := by decide
theorem s2_leaf_524 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((5111808 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((5537792 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((425984 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((385024 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((770048 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h524_hdr h524_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h524_hdr h524_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h524_hdr h524_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h524_hdr h524_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h524_hdr h524_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h524_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (hc4)))))

private def p545 : LeafParams :=
  ⟨240123904, 3620864, 3833856, 0, 1703936, 3080192, 4620288, 363035, 525191, 53520, [(104857600, 112721920, 172087), (112721920, 119275520, 281525), (119275520, 124518400, 376133), (124518400, 127795200, 376133), (127795200, 129761280, 376133), (129761280, 130547712, 376133), (130547712, 130940928, 376133), (130940928, 131072000, 376133)]⟩
private theorem h545_hdr : checkLeafHeader p545 = true := by decide
private theorem h545_c0 : checkCells p545 (-131072000) [((-122653696), true), ((-114235392), false), ((-97398784), false), ((-63725568), false), (3620864, false), (3833856, false), (54345728, false), (79601664, false), (92229632, false), (98543616, false), (101700608, true), (103279104, true)] 103279104 = true := by decide
private theorem h545_c1 : checkCells p545 103279104 [(104068352, true), (104857600, true), (106823680, true), (107806720, false), (108789760, true), (110755840, true), (112721920, true), (114360320, true), (115179520, true), (115998720, true), (117637120, true), (119275520, true)] 119275520 = true := by decide
private theorem h545_c2 : checkCells p545 119275520 [(120586240, true), (121896960, true), (123207680, true), (124518400, true), (124928000, true), (125337600, true), (126156800, true), (126566400, true), (126976000, true), (127180800, true), (127385600, true), (127590400, true)] 127590400 = true := by decide
private theorem h545_c3 : checkCells p545 127590400 [(127795200, true), (127918080, true), (128040960, true), (128286720, true), (128532480, true), (128778240, true), (129269760, true), (129761280, false), (130547712, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_545 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3620864 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3833856 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((1703936 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((3080192 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((4620288 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h545_hdr h545_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h545_hdr h545_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h545_hdr h545_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h545_hdr h545_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h545_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (hc3))))

private def p572 : LeafParams :=
  ⟨240123904, 7667712, 8519680, 0, 851968, 0, 1540096, 410016, 472963, 38461, [(91750400, 104857600, 80521), (104857600, 112721920, 195839), (112721920, 119275520, 286441), (119275520, 124518400, 408046), (124518400, 127795200, 544668), (127795200, 129761280, 579858), (129761280, 130547712, 579858), (130547712, 130940928, 579858), (130940928, 131072000, 579858)]⟩
private theorem h572_hdr : checkLeafHeader p572 = true := by decide
private theorem h572_c0 : checkCells p572 (-131072000) [((-122400768), true), ((-113729536), true), ((-96387072), false), ((-61702144), false), ((-27017216), false), (7667712, false), (8519680, false), (50135040, false), (70942720, false), (91750400, false), (98304000, false), (101580800, false)] 101580800 = true := by decide
private theorem h572_c1 : checkCells p572 101580800 [(103219200, false), (104857600, true), (108789760, true), (110755840, true), (111738880, true), (112721920, true), (114360320, true), (115998720, false), (117637120, false), (118456320, true), (119275520, true), (120586240, true)] 120586240 = true := by decide
private theorem h572_c2 : checkCells p572 120586240 [(121896960, false), (123207680, true), (123863040, true), (124518400, true), (125337600, true), (126156800, true), (126976000, true), (127385600, true), (127795200, true), (128040960, true), (128286720, true), (128778240, true)] 128778240 = true := by decide
private theorem h572_c3 : checkCells p572 128778240 [(129024000, true), (129269760, true), (129515520, true), (129761280, true), (129957888, true), (130154496, false), (130547712, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_572 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((7667712 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((8519680 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((851968 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((1540096 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h572_hdr h572_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h572_hdr h572_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h572_hdr h572_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h572_hdr h572_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h572_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (hc3))))

private def p588 : LeafParams :=
  ⟨240123904, 10223616, 13631488, 0, 3407872, 3080192, 6160384, 402037, 472473, 77746, [(91750400, 104857600, 12209), (104857600, 112721920, 181688), (112721920, 119275520, 239135), (119275520, 124518400, 262941), (124518400, 127795200, 262941), (127795200, 129761280, 262941), (129761280, 130547712, 262941), (130547712, 130940928, 262941), (130940928, 131072000, 262941)]⟩
private theorem h588_hdr : checkLeafHeader p588 = true := by decide
private theorem h588_c0 : checkCells p588 (-131072000) [((-113410048), true), ((-95748096), true), ((-60424192), false), ((-25100288), false), (10223616, false), (13631488, false), (52690944, false), (91750400, true), (98304000, false), (104857600, true), (108789760, true), (112721920, true)] 112721920 = true := by decide
private theorem h588_c1 : checkCells p588 112721920 [(115998720, true), (119275520, true), (121896960, true), (124518400, true), (126156800, true), (127795200, true), (129761280, false), (130547712, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_588 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((10223616 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((13631488 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((3407872 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((3080192 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((6160384 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h588_hdr h588_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h588_hdr h588_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h588_hdr hbR (intervalNeg_trans hc0 (hc1))

private def p612 : LeafParams :=
  ⟨240123904, 0, 6815744, 95420416, 109051904, 0, 6160384, 536289, 275972, 0, [(73400320, 91750400, 1493), (91750400, 104857600, 1493), (104857600, 112721920, 1493), (112721920, 119275520, 695229), (119275520, 124518400, 1694769), (124518400, 127795200, 1694769), (127795200, 129761280, 1694769), (129761280, 130547712, 1694769), (130547712, 130940928, 1694769), (130940928, 131072000, 1694769)]⟩
private theorem h612_hdr : checkLeafHeader p612 = true := by decide
private theorem h612_c0 : checkCells p612 (-131072000) [(0, false), (6815744, false), (40108032, false), (73400320, false), (91750400, false), (104857600, false), (112721920, false), (119275520, false), (124518400, false), (127795200, false), (129761280, false), (130547712, false)] 130547712 = true := by decide
private theorem h612_c1 : checkCells p612 130547712 [(130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_612 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((6815744 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((95420416 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((109051904 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((6160384 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h612_hdr h612_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h612_hdr h612_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h612_hdr hbR (intervalNeg_trans hc0 (hc1))

end Erdos1038.Stage2Cert20
