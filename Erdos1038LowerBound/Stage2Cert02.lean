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
# Stage 2 Pure-Kernel Leaf Certificates — Shard 02

Verifies 26 Stage-2 leaves (1399 adaptive `t`-cells) using pure-kernel `by decide`.
-/

@[expose] public section

open scoped Real
open Polynomial Erdos1038.Canonical Erdos1038.CellEval

namespace Erdos1038.Stage2Cert02

private def p57 : LeafParams :=
  ⟨240123904, 1916928, 2129920, 425984, 851968, 385024, 770048, 281045, 646832, 26524, [(112721920, 119275520, 162335), (119275520, 124518400, 287995), (124518400, 127795200, 434415), (127795200, 129761280, 588202), (129761280, 130547712, 627870), (130547712, 130940928, 627870), (130940928, 131072000, 627870)]⟩
private theorem h57_hdr : checkLeafHeader p57 = true := by decide
private theorem h57_c0 : checkCells p57 (-131072000) [((-128994048), true), ((-126916096), false), ((-122760192), false), ((-114448384), false), ((-97824768), false), ((-64577536), false), (1916928, false), (2129920, false), (57425920, false), (85073920, false), (98897920, false), (105809920, false)] 105809920 = true := by decide
private theorem h57_c1 : checkCells p57 105809920 [(109265920, false), (110993920, false), (111857920, false), (112289920, true), (112721920, true), (115998720, false), (117637120, false), (118456320, false), (118865920, true), (119275520, true), (120586240, true), (121896960, false)] 121896960 = true := by decide
private theorem h57_c2 : checkCells p57 121896960 [(123207680, false), (123535360, false), (123699200, false), (123863040, true), (124190720, true), (124518400, true), (125337600, true), (126156800, false), (126976000, false), (127180800, true), (127385600, true), (127590400, true)] 127590400 = true := by decide
private theorem h57_c3 : checkCells p57 127590400 [(127795200, true), (128040960, true), (128286720, false), (128778240, false), (129269760, true), (129515520, true), (129638400, true), (129699840, true), (129730560, true), (129761280, true), (129785856, true), (129810432, true)] 129810432 = true := by decide
private theorem h57_c4 : checkCells p57 129810432 [(129859584, true), (129908736, true), (129957888, true), (130007040, true), (130056192, true), (130105344, true), (130154496, true), (130203648, true), (130252800, true), (130301952, true), (130351104, true), (130400256, true)] 130400256 = true := by decide
private theorem h57_c5 : checkCells p57 130400256 [(130449408, true), (130498560, true), (130547712, true), (130572288, true), (130596864, false), (130646016, false), (130744320, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_57 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((1916928 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((2129920 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((425984 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((851968 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((385024 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((770048 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h57_hdr h57_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h57_hdr h57_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h57_hdr h57_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h57_hdr h57_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h57_hdr h57_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h57_hdr h57_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h57_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p106 : LeafParams :=
  ⟨240123904, 2555904, 2662400, 0, 212992, 192512, 385024, 281152, 650635, 15798, [(112721920, 119275520, 166674), (119275520, 124518400, 301699), (124518400, 127795200, 459761), (127795200, 129761280, 734443), (129761280, 130547712, 950204), (130547712, 130940928, 950204), (130940928, 131072000, 950204)]⟩
private theorem h106_hdr : checkLeafHeader p106 = true := by decide
private theorem h106_c0 : checkCells p106 (-131072000) [((-128984064), true), ((-126896128), false), ((-122720256), false), ((-114368512), false), ((-97665024), false), ((-64258048), false), (2555904, false), (2662400, false), (57692160, false), (85207040, false), (98964480, false), (105843200, false)] 105843200 = true := by decide
private theorem h106_c1 : checkCells p106 105843200 [(109282560, false), (111002240, false), (111862080, false), (112292000, false), (112399480, true), (112506960, true), (112721920, true), (115998720, false), (117637120, true), (118456320, false), (118865920, false), (119070720, true)] 119070720 = true := by decide
private theorem h106_c2 : checkCells p106 119070720 [(119275520, true), (119930880, false), (120586240, false), (121896960, false), (123207680, false), (123863040, false), (124026880, false), (124108800, false), (124190720, true), (124354560, true), (124518400, true), (124928000, false)] 124928000 = true := by decide
private theorem h106_c3 : checkCells p106 124928000 [(125337600, false), (126156800, false), (126976000, false), (127385600, false), (127488000, true), (127590400, true), (127795200, true), (128286720, false), (128778240, false), (129269760, false), (129392640, true), (129515520, true)] 129515520 = true := by decide
private theorem h106_c4 : checkCells p106 129515520 [(129546240, true), (129576960, true), (129592320, true), (129607680, true), (129623040, true), (129638400, true), (129669120, true), (129699840, true), (129730560, true), (129761280, true), (129810432, true), (129859584, false)] 129859584 = true := by decide
private theorem h106_c5 : checkCells p106 129859584 [(129957888, false), (130154496, true), (130252800, true), (130351104, true), (130400256, true), (130449408, true), (130473984, true), (130498560, true), (130523136, true), (130535424, true), (130547712, true), (130553856, true)] 130553856 = true := by decide
private theorem h106_c6 : checkCells p106 130553856 [(130560000, true), (130572288, true), (130584576, true), (130596864, true), (130621440, false), (130646016, false), (130695168, false), (130744320, false), (130842624, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_106 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((2555904 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((2662400 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((212992 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((192512 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((385024 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h106_hdr h106_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h106_hdr h106_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h106_hdr h106_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h106_hdr h106_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h106_hdr h106_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h106_hdr h106_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc6 := checkCells_cons_sound h106_hdr h106_c6 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h106_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (intervalNeg_trans hc5 (hc6)))))))

private def p158 : LeafParams :=
  ⟨240123904, 3128320, 3141632, 0, 106496, 0, 48128, 343522, 567066, 50, [(104857600, 112721920, 155913), (112721920, 119275520, 259461), (119275520, 124518400, 385341), (124518400, 127795200, 566303), (127795200, 129761280, 822852), (129761280, 130547712, 1329451), (130547712, 130940928, 1499799), (130940928, 131072000, 12644925)]⟩
private theorem h158_hdr : checkLeafHeader p158 = true := by decide
private theorem h158_c0 : checkCells p158 (-131072000) [((-126878240), false), ((-122684480), false), ((-114296960), false), ((-97521920), false), ((-63971840), false), (3128320, false), (3141632, false), (53999616, false), (79428608, false), (92143104, false), (98500352, false), (101678976, false)] 101678976 = true := by decide
private theorem h158_c1 : checkCells p158 101678976 [(103268288, false), (104062944, false), (104460272, false), (104857600, false), (108789760, false), (110755840, false), (111738880, false), (112230400, false), (112721920, false), (114360320, false), (115998720, false), (116817920, false)] 116817920 = true := by decide
private theorem h158_c2 : checkCells p158 116817920 [(117637120, false), (118456320, false), (118865920, false), (119275520, false), (119930880, false), (120586240, false), (121896960, false), (122552320, false), (123207680, false), (123535360, false), (123863040, false), (124190720, false)] 124190720 = true := by decide
private theorem h158_c3 : checkCells p158 124190720 [(124518400, false), (124928000, false), (125337600, false), (126156800, false), (126566400, false), (126976000, false), (127385600, false), (127590400, false), (127795200, true), (128040960, false), (128286720, false), (128778240, false)] 128778240 = true := by decide
private theorem h158_c4 : checkCells p158 128778240 [(129024000, false), (129269760, true), (129392640, false), (129515520, true), (129638400, true), (129699840, false), (129761280, false), (129957888, false), (130154496, false), (130351104, false), (130547712, false), (130744320, false)] 130744320 = true := by decide
private theorem h158_c5 : checkCells p158 130744320 [(130842624, false), (130891776, false), (130916352, false), (130940928, false), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_158 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3128320 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3141632 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((106496 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((48128 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h158_hdr h158_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h158_hdr h158_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h158_hdr h158_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h158_hdr h158_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h158_hdr h158_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h158_hdr h158_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h158_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p164 : LeafParams :=
  ⟨240123904, 3168256, 3181568, 0, 106496, 0, 48128, 343699, 566897, 50, [(104857600, 112721920, 155832), (112721920, 119275520, 259312), (119275520, 124518400, 385537), (124518400, 127795200, 566192), (127795200, 129761280, 822807), (129761280, 130547712, 1329420), (130547712, 130940928, 1499768), (130940928, 131072000, 12644617)]⟩
private theorem h164_hdr : checkLeafHeader p164 = true := by decide
private theorem h164_c0 : checkCells p164 (-131072000) [((-126876992), false), ((-122681984), false), ((-114291968), false), ((-97511936), false), ((-63951872), false), (3168256, false), (3181568, false), (54019584, false), (79438592, false), (92148096, false), (98502848, false), (101680224, false)] 101680224 = true := by decide
private theorem h164_c1 : checkCells p164 101680224 [(103268912, false), (104063256, false), (104460428, false), (104857600, false), (108789760, false), (110755840, false), (111738880, false), (112230400, false), (112721920, false), (114360320, false), (115998720, false), (116817920, false)] 116817920 = true := by decide
private theorem h164_c2 : checkCells p164 116817920 [(117637120, false), (118456320, false), (118865920, false), (119275520, false), (119930880, false), (120586240, false), (121896960, false), (122552320, false), (123207680, false), (123863040, true), (124190720, false), (124518400, false)] 124518400 = true := by decide
private theorem h164_c3 : checkCells p164 124518400 [(124928000, false), (125337600, false), (126156800, false), (126566400, false), (126976000, false), (127385600, false), (127590400, false), (127795200, true), (128040960, false), (128286720, false), (128778240, false), (129024000, false)] 129024000 = true := by decide
private theorem h164_c4 : checkCells p164 129024000 [(129269760, true), (129392640, false), (129515520, true), (129638400, true), (129699840, false), (129761280, false), (129957888, false), (130154496, false), (130351104, false), (130547712, false), (130744320, false), (130842624, false)] 130842624 = true := by decide
private theorem h164_c5 : checkCells p164 130842624 [(130891776, false), (130916352, false), (130940928, false), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_164 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3168256 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3181568 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((106496 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((48128 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h164_hdr h164_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h164_hdr h164_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h164_hdr h164_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h164_hdr h164_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h164_hdr h164_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h164_hdr h164_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h164_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p195 : LeafParams :=
  ⟨240123904, 3328000, 3341312, 0, 106496, 0, 48128, 344388, 566249, 50, [(104857600, 112721920, 155465), (112721920, 119275520, 258659), (119275520, 124518400, 386361), (124518400, 127795200, 565692), (127795200, 129761280, 822586), (129761280, 130547712, 1329248), (130547712, 130940928, 1499584), (130940928, 131072000, 12642935)]⟩
private theorem h195_hdr : checkLeafHeader p195 = true := by decide
private theorem h195_c0 : checkCells p195 (-131072000) [((-126872000), false), ((-122672000), false), ((-114272000), false), ((-97472000), false), ((-63872000), false), (3328000, false), (3341312, false), (54099456, false), (79478528, false), (92168064, false), (98512832, false), (101685216, false)] 101685216 = true := by decide
private theorem h195_c1 : checkCells p195 101685216 [(103271408, false), (104857600, true), (108789760, false), (110755840, false), (111738880, false), (112230400, false), (112721920, false), (114360320, false), (115998720, false), (116817920, false), (117637120, false), (118456320, false)] 118456320 = true := by decide
private theorem h195_c2 : checkCells p195 118456320 [(118865920, false), (119275520, false), (119930880, false), (120586240, false), (121896960, false), (122552320, false), (123207680, false), (123863040, false), (124190720, false), (124518400, false), (124928000, false), (125337600, false)] 125337600 = true := by decide
private theorem h195_c3 : checkCells p195 125337600 [(126156800, false), (126566400, false), (126976000, false), (127385600, false), (127590400, false), (127795200, false), (128040960, false), (128286720, false), (128778240, false), (129024000, false), (129269760, false), (129392640, false)] 129392640 = true := by decide
private theorem h195_c4 : checkCells p195 129392640 [(129515520, false), (129638400, false), (129699840, false), (129761280, false), (129957888, false), (130154496, false), (130351104, false), (130547712, false), (130744320, false), (130842624, false), (130891776, false), (130916352, false)] 130916352 = true := by decide
private theorem h195_c5 : checkCells p195 130916352 [(130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_195 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3328000 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3341312 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((106496 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((48128 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h195_hdr h195_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h195_hdr h195_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h195_hdr h195_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h195_hdr h195_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h195_hdr h195_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h195_hdr h195_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h195_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p214 : LeafParams :=
  ⟨240123904, 3194880, 3407872, 0, 106496, 192512, 385024, 345029, 564012, 12732, [(104857600, 112721920, 154649), (112721920, 119275520, 253933), (119275520, 124518400, 380996), (124518400, 127795200, 538488), (127795200, 129761280, 876329), (129761280, 130547712, 1351276), (130547712, 130940928, 1574021), (130940928, 131072000, 1574021)]⟩
private theorem h214_hdr : checkLeafHeader p214 = true := by decide
private theorem h214_c0 : checkCells p214 (-131072000) [((-128974080), true), ((-126876160), false), ((-122680320), false), ((-114288640), false), ((-97505280), false), ((-63938560), false), (3194880, false), (3407872, false), (54132736, false), (79495168, false), (92176384, false), (98516992, false)] 98516992 = true := by decide
private theorem h214_c1 : checkCells p214 98516992 [(101687296, false), (103272448, false), (104065024, false), (104461312, false), (104659456, true), (104857600, false), (108789760, false), (110755840, true), (111738880, true), (112230400, false), (112291840, false), (112353280, true)] 112353280 = true := by decide
private theorem h214_c2 : checkCells p214 112353280 [(112476160, true), (112721920, true), (113541120, true), (114360320, false), (115998720, false), (116817920, false), (117637120, true), (118456320, true), (118865920, false), (118968320, true), (119070720, true), (119275520, true)] 119275520 = true := by decide
private theorem h214_c3 : checkCells p214 119275520 [(119930880, true), (120586240, false), (121896960, false), (123207680, true), (123863040, false), (124026880, false), (124108800, false), (124190720, true), (124354560, true), (124518400, true), (124928000, true), (125337600, false)] 125337600 = true := by decide
private theorem h214_c4 : checkCells p214 125337600 [(126156800, false), (126976000, false), (127385600, false), (127398400, false), (127411200, true), (127436800, true), (127488000, true), (127590400, true), (127795200, true), (128286720, false), (128778240, false), (129269760, false)] 129269760 = true := by decide
private theorem h214_c5 : checkCells p214 129269760 [(129392640, true), (129454080, true), (129515520, true), (129576960, true), (129638400, true), (129761280, true), (129957888, false), (130154496, false), (130351104, true), (130400256, true), (130449408, true), (130473984, true)] 130473984 = true := by decide
private theorem h214_c6 : checkCells p214 130473984 [(130486272, true), (130492416, true), (130498560, true), (130504704, true), (130507776, true), (130510848, true), (130513920, true), (130516992, true), (130523136, true), (130529280, true), (130535424, true), (130541568, true)] 130541568 = true := by decide
private theorem h214_c7 : checkCells p214 130541568 [(130547712, true), (130560000, true), (130572288, true), (130596864, true), (130646016, true), (130695168, true), (130719744, true), (130732032, true), (130744320, true), (130756608, true), (130762752, true), (130768896, true)] 130768896 = true := by decide
private theorem h214_c8 : checkCells p214 130768896 [(130775040, true), (130781184, true), (130787328, true), (130793472, true), (130799616, true), (130805760, true), (130811904, true), (130818048, true), (130824192, true), (130830336, true), (130842624, true), (130854912, true)] 130854912 = true := by decide
private theorem h214_c9 : checkCells p214 130854912 [(130867200, false), (130891776, false), (130940928, false), (131006464, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_214 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3194880 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3407872 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((106496 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((192512 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((385024 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h214_hdr h214_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h214_hdr h214_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h214_hdr h214_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h214_hdr h214_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h214_hdr h214_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h214_hdr h214_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc6 := checkCells_cons_sound h214_hdr h214_c6 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc7 := checkCells_cons_sound h214_hdr h214_c7 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc8 := checkCells_cons_sound h214_hdr h214_c8 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc9 := checkCells_cons_sound h214_hdr h214_c9 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h214_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (intervalNeg_trans hc5 (intervalNeg_trans hc6 (intervalNeg_trans hc7 (intervalNeg_trans hc8 (hc9))))))))))

private def p215 : LeafParams :=
  ⟨240123904, 3194880, 3407872, 106496, 212992, 192512, 385024, 345094, 563638, 14935, [(104857600, 112721920, 153955), (112721920, 119275520, 253151), (119275520, 124518400, 378110), (124518400, 127795200, 536109), (127795200, 129761280, 844364), (129761280, 130547712, 1237004), (130547712, 130940928, 1455564), (130940928, 131072000, 1455564)]⟩
private theorem h215_hdr : checkLeafHeader p215 = true := by decide
private theorem h215_c0 : checkCells p215 (-131072000) [((-126876160), true), ((-122680320), false), ((-114288640), false), ((-97505280), false), ((-63938560), false), (3194880, false), (3407872, false), (54132736, false), (79495168, false), (92176384, false), (98516992, false), (101687296, false)] 101687296 = true := by decide
private theorem h215_c1 : checkCells p215 101687296 [(103272448, false), (104065024, false), (104461312, false), (104857600, true), (108789760, false), (110755840, true), (111738880, false), (112230400, false), (112476160, true), (112721920, true), (113541120, false), (114360320, false)] 114360320 = true := by decide
private theorem h215_c2 : checkCells p215 114360320 [(115998720, false), (117637120, true), (118456320, false), (118865920, false), (119070720, true), (119275520, false), (119930880, false), (120586240, false), (121896960, false), (123207680, false), (123863040, false), (124026880, false)] 124026880 = true := by decide
private theorem h215_c3 : checkCells p215 124026880 [(124190720, true), (124354560, true), (124518400, false), (124928000, false), (125337600, false), (126156800, false), (126976000, false), (127385600, false), (127590400, true), (127795200, false), (128286720, false), (128778240, false)] 128778240 = true := by decide
private theorem h215_c4 : checkCells p215 128778240 [(129269760, false), (129515520, true), (129638400, true), (129761280, true), (129957888, false), (130154496, false), (130252800, false), (130351104, true), (130449408, true), (130473984, true), (130498560, true), (130523136, true)] 130523136 = true := by decide
private theorem h215_c5 : checkCells p215 130523136 [(130547712, true), (130572288, true), (130596864, true), (130646016, true), (130744320, true), (130793472, true), (130842624, true), (130867200, false), (130891776, false), (130916352, false), (130940928, false), (130957312, false)] 130957312 = true := by decide
private theorem h215_c6 : checkCells p215 130957312 [(130973696, false), (131006464, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_215 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3194880 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3407872 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((106496 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((212992 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((192512 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((385024 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h215_hdr h215_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h215_hdr h215_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h215_hdr h215_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h215_hdr h215_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h215_hdr h215_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h215_hdr h215_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc6 := checkCells_cons_sound h215_hdr h215_c6 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h215_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (intervalNeg_trans hc5 (hc6)))))))

private def p242 : LeafParams :=
  ⟨240123904, 2981888, 3194880, 425984, 638976, 0, 192512, 343924, 565129, 0, [(104857600, 112721920, 154330), (112721920, 119275520, 258632), (119275520, 124518400, 366572), (124518400, 127795200, 560466), (127795200, 129761280, 607813), (129761280, 130547712, 838884), (130547712, 130940928, 6482671), (130940928, 131072000, 6482671)]⟩
private theorem h242_hdr : checkLeafHeader p242 = true := by decide
private theorem h242_c0 : checkCells p242 (-131072000) [((-122693632), true), ((-114315264), false), ((-97558528), false), ((-64045056), false), (2981888, false), (3194880, false), (54026240, false), (79441920, false), (92149760, false), (98503680, false), (101680640, false), (103269120, false)] 103269120 = true := by decide
private theorem h242_c1 : checkCells p242 103269120 [(104063360, false), (104460480, false), (104857600, false), (108789760, false), (110755840, false), (111738880, false), (112721920, true), (114360320, false), (115998720, false), (117637120, false), (118456320, false), (118865920, false)] 118865920 = true := by decide
private theorem h242_c2 : checkCells p242 118865920 [(119275520, false), (119930880, false), (120586240, false), (121896960, false), (122552320, false), (123207680, false), (123863040, false), (124190720, false), (124518400, false), (125337600, false), (126156800, false), (126976000, false)] 126976000 = true := by decide
private theorem h242_c3 : checkCells p242 126976000 [(127385600, false), (127590400, false), (127795200, false), (128040960, true), (128286720, false), (128778240, false), (129269760, false), (129761280, false), (130154496, false), (130351104, false), (130449408, false), (130547712, false)] 130547712 = true := by decide
private theorem h242_c4 : checkCells p242 130547712 [(130940928, false), (131006464, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_242 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((2981888 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3194880 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((425984 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((638976 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((192512 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h242_hdr h242_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h242_hdr h242_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h242_hdr h242_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h242_hdr h242_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h242_hdr h242_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h242_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (hc4)))))

private def p255 : LeafParams :=
  ⟨240123904, 3194880, 3407872, 0, 212992, 770048, 1155072, 346800, 559028, 21318, [(104857600, 112721920, 151661), (112721920, 119275520, 249137), (119275520, 124518400, 372126), (124518400, 127795200, 586778), (127795200, 129761280, 869703), (129761280, 130547712, 869703), (130547712, 130940928, 869703), (130940928, 131072000, 869703)]⟩
private theorem h255_hdr : checkLeafHeader p255 = true := by decide
private theorem h255_c0 : checkCells p255 (-131072000) [((-126876160), true), ((-122680320), false), ((-114288640), false), ((-97505280), false), ((-63938560), false), (3194880, false), (3407872, false), (54132736, false), (79495168, false), (92176384, false), (98516992, false), (101687296, false)] 101687296 = true := by decide
private theorem h255_c1 : checkCells p255 101687296 [(103272448, false), (104065024, true), (104857600, true), (108789760, false), (110755840, false), (111738880, true), (112230400, true), (112721920, true), (114360320, true), (115998720, false), (117637120, false), (118046720, false)] 118046720 = true := by decide
private theorem h255_c2 : checkCells p255 118046720 [(118456320, true), (118865920, true), (119275520, false), (120586240, true), (121896960, false), (123207680, false), (123535360, true), (123863040, true), (124518400, true), (125337600, false), (126156800, false), (126566400, false)] 126566400 = true := by decide
private theorem h255_c3 : checkCells p255 126566400 [(126976000, true), (127385600, true), (127590400, true), (127795200, false), (128286720, false), (128778240, false), (129269760, false), (129515520, false), (129638400, false), (129761280, true), (129859584, true), (129957888, true)] 129957888 = true := by decide
private theorem h255_c4 : checkCells p255 129957888 [(130056192, true), (130154496, true), (130203648, true), (130252800, true), (130301952, true), (130351104, true), (130449408, true), (130547712, false), (130646016, false), (130744320, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_255 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3194880 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3407872 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((212992 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((770048 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((1155072 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h255_hdr h255_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h255_hdr h255_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h255_hdr h255_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h255_hdr h255_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h255_hdr h255_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h255_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (hc4)))))

private def p260 : LeafParams :=
  ⟨240123904, 2555904, 2981888, 425984, 851968, 1155072, 1540096, 345452, 557035, 30376, [(104857600, 112721920, 148993), (112721920, 119275520, 244793), (119275520, 124518400, 366471), (124518400, 127795200, 539883), (127795200, 129761280, 712088), (129761280, 130547712, 712088), (130547712, 130940928, 712088), (130940928, 131072000, 712088)]⟩
private theorem h260_hdr : checkLeafHeader p260 = true := by decide
private theorem h260_c0 : checkCells p260 (-131072000) [((-126896128), true), ((-122720256), false), ((-114368512), false), ((-97665024), false), ((-64258048), false), (2555904, false), (2981888, false), (53919744, false), (79388672, false), (92123136, false), (98490368, false), (101673984, false)] 101673984 = true := by decide
private theorem h260_c1 : checkCells p260 101673984 [(103265792, false), (104857600, true), (108789760, false), (110755840, false), (111738880, true), (112721920, true), (114360320, true), (115998720, false), (117637120, false), (118456320, true), (119275520, true), (120586240, false)] 120586240 = true := by decide
private theorem h260_c2 : checkCells p260 120586240 [(121896960, false), (122552320, false), (123207680, true), (123863040, true), (124518400, true), (125337600, false), (126156800, false), (126976000, true), (127385600, true), (127795200, true), (128286720, true), (128778240, false)] 128778240 = true := by decide
private theorem h260_c3 : checkCells p260 128778240 [(129269760, false), (129515520, false), (129761280, true), (129957888, true), (130154496, true), (130351104, true), (130449408, false), (130547712, false), (130646016, false), (130744320, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_260 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((2555904 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((2981888 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((425984 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((851968 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((1155072 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((1540096 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h260_hdr h260_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h260_hdr h260_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h260_hdr h260_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h260_hdr h260_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h260_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (hc3))))

private def p263 : LeafParams :=
  ⟨240123904, 2555904, 2981888, 851968, 1277952, 0, 385024, 342607, 564648, 0, [(104857600, 112721920, 153944), (112721920, 119275520, 243147), (119275520, 124518400, 374118), (124518400, 127795200, 404087), (127795200, 129761280, 404087), (129761280, 130547712, 4022285), (130547712, 130940928, 4022285), (130940928, 131072000, 4022285)]⟩
private theorem h263_hdr : checkLeafHeader p263 = true := by decide
private theorem h263_c0 : checkCells p263 (-131072000) [((-122720256), true), ((-114368512), false), ((-97665024), false), ((-64258048), false), (2555904, false), (2981888, false), (53919744, false), (79388672, false), (92123136, false), (98490368, false), (101673984, false), (103265792, false)] 103265792 = true := by decide
private theorem h263_c1 : checkCells p263 103265792 [(104857600, true), (108789760, false), (110755840, false), (111738880, false), (112721920, true), (114360320, true), (115998720, false), (117637120, false), (118456320, false), (118865920, false), (119275520, false), (120586240, true)] 120586240 = true := by decide
private theorem h263_c2 : checkCells p263 120586240 [(121896960, false), (123207680, false), (123863040, false), (124190720, false), (124518400, true), (124928000, true), (125337600, false), (126156800, true), (126976000, false), (127795200, false), (128778240, false), (129269760, false)] 129269760 = true := by decide
private theorem h263_c3 : checkCells p263 129269760 [(129331200, false), (129392640, false), (129515520, false), (129761280, false), (130547712, false), (130940928, false), (131006464, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_263 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((2555904 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((2981888 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((851968 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((1277952 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((385024 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h263_hdr h263_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h263_hdr h263_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h263_hdr h263_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h263_hdr h263_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h263_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (hc3))))

private def p278 : LeafParams :=
  ⟨240123904, 2129920, 2555904, 425984, 851968, 1540096, 2310144, 290123, 631697, 29287, [(112721920, 119275520, 172092), (119275520, 124518400, 319172), (124518400, 127795200, 489745), (127795200, 129761280, 611074), (129761280, 130547712, 611074), (130547712, 130940928, 611074), (130940928, 131072000, 611074)]⟩
private theorem h278_hdr : checkLeafHeader p278 = true := by decide
private theorem h278_c0 : checkCells p278 (-131072000) [((-126909440), true), ((-122746880), false), ((-114421760), false), ((-97771520), false), ((-64471040), false), (2129920, false), (2555904, false), (57638912, false), (85180416, false), (98951168, false), (105836544, false), (109279232, false)] 109279232 = true := by decide
private theorem h278_c1 : checkCells p278 109279232 [(111000576, true), (112721920, true), (115998720, false), (116817920, false), (117637120, true), (118456320, true), (119275520, false), (121896960, false), (122552320, true), (123207680, true), (123863040, true), (124518400, true)] 124518400 = true := by decide
private theorem h278_c2 : checkCells p278 124518400 [(125337600, false), (126156800, true), (126976000, true), (127385600, true), (127795200, true), (128040960, true), (128286720, false), (128778240, true), (129269760, true), (129515520, true), (129761280, true), (129859584, true)] 129859584 = true := by decide
private theorem h278_c3 : checkCells p278 129859584 [(129957888, true), (130154496, true), (130351104, true), (130547712, true), (130744320, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_278 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((2129920 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((2555904 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((425984 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((851968 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((1540096 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((2310144 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h278_hdr h278_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h278_hdr h278_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h278_hdr h278_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h278_hdr h278_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h278_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (hc3))))

private def p295 : LeafParams :=
  ⟨240123904, 1703936, 2555904, 2555904, 3407872, 0, 770048, 338517, 565267, 0, [(104857600, 112721920, 144738), (112721920, 119275520, 244621), (119275520, 124518400, 276175), (124518400, 127795200, 276175), (127795200, 129761280, 919063), (129761280, 130547712, 4356303), (130547712, 130940928, 4356303), (130940928, 131072000, 4356303)]⟩
private theorem h295_hdr : checkLeafHeader p295 = true := by decide
private theorem h295_c0 : checkCells p295 (-131072000) [((-114475008), true), ((-97878016), false), ((-64684032), false), (1703936, false), (2555904, false), (53706752, false), (79282176, false), (92069888, false), (98463744, false), (101660672, false), (104857600, false), (108789760, false)] 108789760 = true := by decide
private theorem h295_c1 : checkCells p295 108789760 [(112721920, true), (115998720, false), (117637120, false), (119275520, false), (121896960, true), (124518400, false), (126156800, false), (127795200, false), (128778240, false), (128901120, false), (129024000, false), (129269760, false)] 129269760 = true := by decide
private theorem h295_c2 : checkCells p295 129269760 [(129761280, false), (130547712, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_295 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((1703936 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((2555904 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((2555904 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((3407872 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((770048 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h295_hdr h295_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h295_hdr h295_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h295_hdr h295_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h295_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (hc2)))

private def p328 : LeafParams :=
  ⟨240123904, 1703936, 3407872, 3407872, 5111808, 1540096, 3080192, 373587, 499587, 4395, [(91750400, 104857600, 25360), (104857600, 112721920, 35568), (112721920, 119275520, 35568), (119275520, 124518400, 475971), (124518400, 127795200, 1938863), (127795200, 129761280, 1938863), (129761280, 130547712, 1938863), (130547712, 130940928, 1938863), (130940928, 131072000, 1938863)]⟩
private theorem h328_hdr : checkLeafHeader p328 = true := by decide
private theorem h328_c0 : checkCells p328 (-131072000) [((-126922752), true), ((-122773504), true), ((-114475008), false), ((-97878016), false), ((-64684032), false), (1703936, false), (3407872, false), (47579136, false), (69664768, false), (91750400, false), (98304000, false), (101580800, false)] 101580800 = true := by decide
private theorem h328_c1 : checkCells p328 101580800 [(103219200, true), (104038400, true), (104857600, true), (105840640, true), (106823680, true), (108789760, true), (112721920, true), (115998720, false), (119275520, true), (120586240, false), (121241600, false), (121405440, false)] 121405440 = true := by decide
private theorem h328_c2 : checkCells p328 121405440 [(121425920, false), (121446400, true), (121487360, true), (121569280, true), (121896960, true), (124518400, true), (127795200, false), (129761280, false), (130547712, false), (130940928, false), (131006464, false), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_328 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((1703936 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3407872 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((3407872 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((5111808 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((1540096 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((3080192 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h328_hdr h328_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h328_hdr h328_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h328_hdr h328_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h328_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (hc2)))

private def p347 : LeafParams :=
  ⟨240123904, 3487744, 3501056, 0, 106496, 0, 48128, 344857, 565920, 50, [(104857600, 112721920, 154178), (112721920, 119275520, 260379), (119275520, 124518400, 383165), (124518400, 127795200, 549253), (127795200, 129761280, 894614), (129761280, 130547712, 1168518), (130547712, 130940928, 1563412), (130940928, 131072000, 12724166)]⟩
private theorem h347_hdr : checkLeafHeader p347 = true := by decide
private theorem h347_c0 : checkCells p347 (-131072000) [((-126867008), false), ((-122662016), false), ((-114252032), false), ((-97432064), false), ((-63792128), false), (3487744, false), (3501056, false), (54179328, false), (79518464, false), (92188032, false), (98522816, false), (101690208, false)] 101690208 = true := by decide
private theorem h347_c1 : checkCells p347 101690208 [(103273904, false), (104857600, false), (108789760, false), (110755840, false), (111738880, false), (112721920, true), (114360320, false), (115998720, false), (117637120, true), (118456320, false), (118865920, false), (119275520, false)] 119275520 = true := by decide
private theorem h347_c2 : checkCells p347 119275520 [(119930880, false), (120586240, false), (121896960, false), (122552320, false), (123207680, true), (123371520, false), (123535360, true), (123617280, true), (123699200, true), (123740160, true), (123781120, true), (123822080, true)] 123822080 = true := by decide
private theorem h347_c3 : checkCells p347 123822080 [(123863040, true), (123944960, true), (124026880, true), (124190720, true), (124354560, false), (124518400, false), (124928000, false), (125337600, false), (126156800, false), (126566400, false), (126976000, false), (127385600, false)] 127385600 = true := by decide
private theorem h347_c4 : checkCells p347 127385600 [(127590400, false), (127795200, false), (128286720, false), (128778240, false), (129269760, false), (129515520, false), (129638400, false), (129761280, false), (129859584, false), (129957888, false), (130154496, false), (130351104, false)] 130351104 = true := by decide
private theorem h347_c5 : checkCells p347 130351104 [(130449408, false), (130547712, false), (130646016, false), (130744320, false), (130842624, false), (130891776, false), (130916352, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_347 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3487744 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3501056 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((106496 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((48128 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h347_hdr h347_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h347_hdr h347_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h347_hdr h347_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h347_hdr h347_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h347_hdr h347_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h347_hdr h347_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h347_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p349 : LeafParams :=
  ⟨240123904, 3501056, 3514368, 0, 106496, 0, 48128, 344911, 565872, 50, [(104857600, 112721920, 154132), (112721920, 119275520, 260359), (119275520, 124518400, 383152), (124518400, 127795200, 549242), (127795200, 129761280, 894603), (129761280, 130547712, 1168506), (130547712, 130940928, 1563398), (130940928, 131072000, 12724028)]⟩
private theorem h349_hdr : checkLeafHeader p349 = true := by decide
private theorem h349_c0 : checkCells p349 (-131072000) [((-126866592), false), ((-122661184), false), ((-114250368), false), ((-97428736), false), ((-63785472), false), (3501056, false), (3514368, false), (54185984, false), (79521792, false), (92189696, false), (98523648, false), (101690624, false)] 101690624 = true := by decide
private theorem h349_c1 : checkCells p349 101690624 [(103274112, false), (104857600, false), (108789760, false), (110755840, false), (111738880, false), (112721920, true), (114360320, false), (115998720, false), (117637120, true), (118456320, false), (118865920, false), (119275520, false)] 119275520 = true := by decide
private theorem h349_c2 : checkCells p349 119275520 [(119930880, false), (120586240, false), (121896960, false), (122552320, false), (123207680, true), (123371520, false), (123535360, true), (123617280, true), (123699200, true), (123781120, true), (123863040, true), (123944960, true)] 123944960 = true := by decide
private theorem h349_c3 : checkCells p349 123944960 [(124026880, true), (124190720, true), (124354560, false), (124518400, false), (124928000, false), (125337600, false), (126156800, false), (126566400, false), (126976000, false), (127385600, false), (127590400, false), (127795200, false)] 127795200 = true := by decide
private theorem h349_c4 : checkCells p349 127795200 [(128286720, false), (128778240, false), (129269760, false), (129515520, false), (129638400, false), (129761280, false), (129859584, false), (129957888, false), (130154496, false), (130351104, false), (130449408, false), (130547712, false)] 130547712 = true := by decide
private theorem h349_c5 : checkCells p349 130547712 [(130646016, false), (130744320, false), (130842624, false), (130891776, false), (130916352, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_349 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3501056 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3514368 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((106496 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((48128 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h349_hdr h349_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h349_hdr h349_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h349_hdr h349_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h349_hdr h349_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h349_hdr h349_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h349_hdr h349_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h349_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p408 : LeafParams :=
  ⟨240123904, 3833856, 4259840, 425984, 638976, 385024, 770048, 350068, 555698, 25324, [(104857600, 112721920, 150455), (112721920, 119275520, 248635), (119275520, 124518400, 363475), (124518400, 127795200, 527297), (127795200, 129761280, 742352), (129761280, 130547712, 859511), (130547712, 130940928, 859511), (130940928, 131072000, 859511)]⟩
private theorem h408_hdr : checkLeafHeader p408 = true := by decide
private theorem h408_c0 : checkCells p408 (-131072000) [((-126856192), true), ((-122640384), false), ((-114208768), false), ((-97345536), false), ((-63619072), false), (3833856, false), (4259840, false), (54558720, false), (79708160, false), (92282880, false), (98570240, false), (101713920, false)] 101713920 = true := by decide
private theorem h408_c1 : checkCells p408 101713920 [(103285760, false), (104857600, true), (108789760, false), (110755840, false), (111738880, false), (112230400, true), (112721920, true), (114360320, true), (115998720, false), (117637120, false), (118456320, false), (118865920, true)] 118865920 = true := by decide
private theorem h408_c2 : checkCells p408 118865920 [(119275520, true), (120586240, true), (121896960, false), (123207680, false), (123535360, false), (123863040, true), (124190720, true), (124518400, true), (125337600, true), (126156800, false), (126976000, false), (127385600, true)] 127385600 = true := by decide
private theorem h408_c3 : checkCells p408 127385600 [(127795200, true), (128286720, true), (128778240, false), (129269760, true), (129515520, true), (129638400, true), (129699840, true), (129761280, true), (129859584, true), (129957888, true), (130154496, true), (130351104, true)] 130351104 = true := by decide
private theorem h408_c4 : checkCells p408 130351104 [(130449408, true), (130547712, true), (130596864, true), (130646016, true), (130744320, true), (130842624, true), (130940928, false), (131006464, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_408 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3833856 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((4259840 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((425984 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((638976 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((385024 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((770048 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h408_hdr h408_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h408_hdr h408_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h408_hdr h408_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h408_hdr h408_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h408_hdr h408_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h408_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (hc4)))))

private def p436 : LeafParams :=
  ⟨240123904, 4579328, 4605952, 0, 212992, 0, 96256, 351168, 558870, 102, [(104857600, 112721920, 153546), (112721920, 119275520, 259583), (119275520, 124518400, 378473), (124518400, 127795200, 551691), (127795200, 129761280, 799346), (129761280, 130547712, 799906), (130547712, 130940928, 3283109), (130940928, 131072000, 12098142)]⟩
private theorem h436_hdr : checkLeafHeader p436 = true := by decide
private theorem h436_c0 : checkCells p436 (-131072000) [((-122593792), true), ((-114115584), false), ((-97159168), false), ((-63246336), false), (4579328, false), (4605952, false), (54731776, false), (79794688, false), (92326144, false), (98591872, false), (101724736, false), (103291168, false)] 103291168 = true := by decide
private theorem h436_c1 : checkCells p436 103291168 [(104857600, false), (108789760, false), (110755840, false), (111738880, false), (112721920, true), (114360320, false), (115998720, false), (117637120, false), (118456320, false), (118865920, false), (119275520, false), (119930880, false)] 119930880 = true := by decide
private theorem h436_c2 : checkCells p436 119930880 [(120586240, false), (121896960, false), (122552320, false), (123207680, false), (123535360, false), (123863040, false), (124190720, false), (124354560, false), (124518400, false), (124928000, false), (125337600, false), (126156800, false)] 126156800 = true := by decide
private theorem h436_c3 : checkCells p436 126156800 [(126976000, false), (127385600, false), (127590400, false), (127795200, false), (128040960, false), (128286720, false), (128778240, false), (129269760, false), (129515520, false), (129638400, false), (129761280, false), (129957888, true)] 129957888 = true := by decide
private theorem h436_c4 : checkCells p436 129957888 [(130154496, false), (130351104, false), (130547712, false), (130744320, false), (130940928, false), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_436 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((4579328 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((4605952 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((212992 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((96256 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h436_hdr h436_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h436_hdr h436_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h436_hdr h436_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h436_hdr h436_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h436_hdr h436_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h436_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (hc4)))))

private def p466 : LeafParams :=
  ⟨240123904, 4872192, 4898816, 0, 212992, 0, 96256, 354040, 555344, 103, [(104857600, 112721920, 160932), (112721920, 119275520, 259718), (119275520, 124518400, 379787), (124518400, 127795200, 553478), (127795200, 129761280, 801507), (129761280, 130547712, 802074), (130547712, 130940928, 3296537), (130940928, 131072000, 12118268)]⟩
private theorem h466_hdr : checkLeafHeader p466 = true := by decide
private theorem h466_c0 : checkCells p466 (-131072000) [((-122575488), false), ((-114078976), false), ((-97085952), false), ((-63099904), false), (4872192, false), (4898816, false), (54878208, false), (79867904, false), (92362752, false), (98610176, false), (101733888, false), (103295744, false)] 103295744 = true := by decide
private theorem h466_c1 : checkCells p466 103295744 [(104857600, false), (108789760, false), (110755840, false), (111738880, false), (112721920, false), (114360320, false), (115998720, false), (117637120, false), (118456320, false), (119275520, false), (120586240, true), (121896960, false)] 121896960 = true := by decide
private theorem h466_c2 : checkCells p466 121896960 [(122552320, false), (123207680, false), (123863040, false), (124190720, false), (124518400, true), (124928000, false), (125337600, false), (126156800, false), (126976000, false), (127385600, false), (127590400, false), (127795200, false)] 127795200 = true := by decide
private theorem h466_c3 : checkCells p466 127795200 [(128286720, false), (128778240, false), (129269760, false), (129515520, false), (129761280, true), (129957888, false), (130154496, false), (130351104, false), (130547712, false), (130744320, false), (130940928, false), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_466 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((4872192 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((4898816 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((212992 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((96256 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h466_hdr h466_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h466_hdr h466_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h466_hdr h466_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h466_hdr h466_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h466_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (hc3))))

private def p486 : LeafParams :=
  ⟨240123904, 4472832, 4685824, 425984, 851968, 0, 385024, 355917, 549860, 622, [(104857600, 112721920, 168252), (112721920, 119275520, 244596), (119275520, 124518400, 378127), (124518400, 127795200, 411495), (127795200, 129761280, 411495), (129761280, 130547712, 3969085), (130547712, 130940928, 3969085), (130940928, 131072000, 3969085)]⟩
private theorem h486_hdr : checkLeafHeader p486 = true := by decide
private theorem h486_c0 : checkCells p486 (-131072000) [((-126836224), true), ((-122600448), false), ((-114128896), false), ((-97185792), false), ((-63299584), false), (4472832, false), (4685824, false), (54771712, false), (79814656, false), (92336128, false), (98596864, false), (101727232, false)] 101727232 = true := by decide
private theorem h486_c1 : checkCells p486 101727232 [(103292416, false), (104075008, false), (104466304, false), (104857600, true), (108789760, false), (110755840, false), (111738880, false), (112721920, false), (114360320, false), (115998720, false), (117637120, true), (118456320, false)] 118456320 = true := by decide
private theorem h486_c2 : checkCells p486 118456320 [(118865920, false), (119275520, true), (119930880, false), (120586240, false), (121896960, false), (123207680, false), (123863040, false), (124190720, true), (124354560, true), (124518400, true), (124723200, true), (124928000, true)] 124928000 = true := by decide
private theorem h486_c3 : checkCells p486 124928000 [(125337600, true), (126156800, true), (126976000, true), (127795200, false), (128778240, false), (129269760, false), (129331200, false), (129361920, false), (129392640, false), (129515520, false), (129761280, false), (130547712, false)] 130547712 = true := by decide
private theorem h486_c4 : checkCells p486 130547712 [(130940928, false), (131006464, false), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_486 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((4472832 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((4685824 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((425984 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((851968 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((385024 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h486_hdr h486_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h486_hdr h486_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h486_hdr h486_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h486_hdr h486_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h486_hdr h486_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h486_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (hc4)))))

private def p487 : LeafParams :=
  ⟨240123904, 4259840, 4685824, 425984, 851968, 385024, 770048, 353157, 551578, 29684, [(104857600, 112721920, 149555), (112721920, 119275520, 245989), (119275520, 124518400, 359222), (124518400, 127795200, 509330), (127795200, 129761280, 672187), (129761280, 130547712, 712248), (130547712, 130940928, 712248), (130940928, 131072000, 712248)]⟩
private theorem h487_hdr : checkLeafHeader p487 = true := by decide
private theorem h487_c0 : checkCells p487 (-131072000) [((-126842880), true), ((-122613760), false), ((-114155520), false), ((-97239040), false), ((-63406080), false), (4259840, false), (4685824, false), (54771712, false), (79814656, false), (92336128, false), (98596864, false), (101727232, false)] 101727232 = true := by decide
private theorem h487_c1 : checkCells p487 101727232 [(103292416, false), (104075008, false), (104466304, true), (104857600, true), (108789760, true), (110755840, false), (111738880, false), (112230400, true), (112721920, true), (113541120, true), (114360320, false), (115998720, false)] 115998720 = true := by decide
private theorem h487_c2 : checkCells p487 115998720 [(117637120, true), (118456320, false), (118865920, true), (119275520, true), (119930880, true), (120586240, false), (121896960, false), (123207680, false), (123535360, false), (123699200, false), (123863040, true), (124190720, true)] 124190720 = true := by decide
private theorem h487_c3 : checkCells p487 124190720 [(124518400, true), (125337600, true), (126156800, false), (126976000, false), (127180800, true), (127385600, true), (127590400, true), (127795200, true), (128040960, true), (128286720, false), (128778240, false), (129269760, true)] 129269760 = true := by decide
private theorem h487_c4 : checkCells p487 129269760 [(129515520, true), (129638400, true), (129699840, true), (129761280, true), (129785856, true), (129810432, true), (129859584, true), (129957888, true), (130056192, true), (130105344, true), (130154496, true), (130203648, true)] 130203648 = true := by decide
private theorem h487_c5 : checkCells p487 130203648 [(130252800, true), (130301952, true), (130351104, true), (130400256, true), (130449408, true), (130498560, true), (130547712, true), (130596864, true), (130646016, false), (130744320, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_487 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((4259840 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((4685824 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((425984 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((851968 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((385024 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((770048 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h487_hdr h487_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h487_hdr h487_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h487_hdr h487_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h487_hdr h487_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h487_hdr h487_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h487_hdr h487_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h487_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p535 : LeafParams :=
  ⟨240123904, 5111808, 5963776, 851968, 1703936, 0, 770048, 407595, 472259, 1431, [(91750400, 104857600, 74387), (104857600, 112721920, 276407), (112721920, 119275520, 276407), (119275520, 124518400, 317793), (124518400, 127795200, 317793), (127795200, 129761280, 989273), (129761280, 130547712, 4537511), (130547712, 130940928, 4537511), (130940928, 131072000, 4537511)]⟩
private theorem h535_hdr : checkLeafHeader p535 = true := by decide
private theorem h535_c0 : checkCells p535 (-131072000) [((-122560512), true), ((-114049024), true), ((-97026048), false), ((-62980096), false), (5111808, false), (5963776, false), (48857088, false), (70303744, false), (81027072, false), (91750400, false), (98304000, false), (101580800, true)] 101580800 = true := by decide
private theorem h535_c1 : checkCells p535 101580800 [(103219200, true), (104038400, false), (104857600, true), (108789760, false), (112721920, false), (115998720, true), (117637120, false), (118456320, true), (118865920, true), (119275520, true), (119603200, true), (119930880, true)] 119930880 = true := by decide
private theorem h535_c2 : checkCells p535 119930880 [(120586240, true), (121896960, true), (123207680, true), (124518400, true), (126156800, true), (126976000, false), (127795200, false), (128778240, false), (128901120, false), (128962560, false), (129024000, true), (129269760, true)] 129269760 = true := by decide
private theorem h535_c3 : checkCells p535 129269760 [(129761280, false), (130547712, false), (130940928, false), (131006464, false), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_535 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((5111808 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((5963776 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((851968 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((1703936 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((770048 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h535_hdr h535_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h535_hdr h535_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h535_hdr h535_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h535_hdr h535_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h535_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (hc3))))

private def p544 : LeafParams :=
  ⟨240123904, 3407872, 3620864, 0, 1703936, 3850240, 4620288, 362186, 525152, 53734, [(104857600, 112721920, 178069), (112721920, 119275520, 283833), (119275520, 124518400, 378356), (124518400, 127795200, 378356), (127795200, 129761280, 378356), (129761280, 130547712, 378356), (130547712, 130940928, 378356), (130940928, 131072000, 378356)]⟩
private theorem h544_hdr : checkLeafHeader p544 = true := by decide
private theorem h544_c0 : checkCells p544 (-131072000) [((-114262016), true), ((-97452032), false), ((-63832064), false), (3407872, false), (3620864, false), (54239232, false), (79548416, false), (92203008, false), (98530304, false), (101693952, true), (104857600, true), (106823680, false)] 106823680 = true := by decide
private theorem h544_c1 : checkCells p544 106823680 [(108789760, true), (112721920, true), (114360320, false), (115998720, true), (119275520, true), (121896960, true), (124518400, true), (126156800, true), (126976000, false), (127795200, true), (128286720, false), (128778240, false)] 128778240 = true := by decide
private theorem h544_c2 : checkCells p544 128778240 [(129761280, false), (130547712, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_544 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3407872 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3620864 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((1703936 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((3850240 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((4620288 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h544_hdr h544_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h544_hdr h544_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h544_hdr h544_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h544_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (hc2)))

private def p560 : LeafParams :=
  ⟨240123904, 5111808, 6815744, 3407872, 6815744, 3080192, 6160384, 392626, 466163, 92704, [(91750400, 104857600, 39652), (104857600, 112721920, 175542), (112721920, 119275520, 225417), (119275520, 124518400, 252640), (124518400, 127795200, 252640), (127795200, 129761280, 252640), (129761280, 130547712, 252640), (130547712, 130940928, 252640), (130940928, 131072000, 252640)]⟩
private theorem h560_hdr : checkLeafHeader p560 = true := by decide
private theorem h560_c0 : checkCells p560 (-131072000) [((-114049024), true), ((-97026048), false), ((-62980096), false), (5111808, false), (6815744, false), (49283072, false), (70516736, false), (91750400, false), (98304000, false), (101580800, true), (103219200, true), (104857600, true)] 104857600 = true := by decide
private theorem h560_c1 : checkCells p560 104857600 [(105840640, true), (106823680, true), (108789760, true), (112721920, true), (113541120, true), (114360320, true), (115998720, true), (117637120, true), (119275520, true), (120586240, true), (121896960, true), (123207680, true)] 123207680 = true := by decide
private theorem h560_c2 : checkCells p560 123207680 [(124518400, true), (125337600, true), (126156800, true), (126976000, true), (127795200, true), (128286720, true), (128778240, true), (129761280, true), (130547712, true), (130940928, true), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_560 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((5111808 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((6815744 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((3407872 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((6815744 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((3080192 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((6160384 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h560_hdr h560_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h560_hdr h560_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h560_hdr h560_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h560_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (hc2)))

private def p589 : LeafParams :=
  ⟨240123904, 10223616, 13631488, 3407872, 6815744, 0, 3080192, 401669, 475127, 5823, [(104857600, 112721920, 35712), (112721920, 119275520, 35712), (119275520, 124518400, 463004), (124518400, 127795200, 1898667), (127795200, 129761280, 1898667), (129761280, 130547712, 1898667), (130547712, 130940928, 1898667), (130940928, 131072000, 1898667)]⟩
private theorem h589_hdr : checkLeafHeader p589 = true := by decide
private theorem h589_c0 : checkCells p589 (-131072000) [((-95748096), true), ((-60424192), false), ((-25100288), false), (10223616, false), (13631488, false), (59244544, false), (82051072, false), (93454336, false), (104857600, true), (112721920, false), (115998720, false), (119275520, false)] 119275520 = true := by decide
private theorem h589_c1 : checkCells p589 119275520 [(120586240, false), (121241600, false), (121896960, true), (124518400, false), (127795200, false), (129761280, false), (130547712, false), (130940928, false), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_589 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((10223616 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((13631488 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((3407872 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((6815744 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((3080192 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h589_hdr h589_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h589_hdr h589_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h589_hdr hbR (intervalNeg_trans hc0 (hc1))

private def p623 : LeafParams :=
  ⟨240123904, 54525952, 61341696, 40894464, 54525952, 0, 6160384, 682175, 113701, 0, [(73400320, 91750400, 1889), (91750400, 104857600, 1889), (104857600, 112721920, 97859), (112721920, 119275520, 920260), (119275520, 124518400, 1686507), (124518400, 127795200, 1686507), (127795200, 129761280, 1686507), (129761280, 130547712, 1686507), (130547712, 130940928, 1686507), (130940928, 131072000, 1686507)]⟩
private theorem h623_hdr : checkLeafHeader p623 = true := by decide
private theorem h623_c0 : checkCells p623 (-131072000) [((-84672512), false), ((-38273024), false), (54525952, false), (61341696, false), (73400320, false), (91750400, false), (104857600, false), (112721920, true), (119275520, false), (124518400, false), (127795200, false), (129761280, false)] 129761280 = true := by decide
private theorem h623_c1 : checkCells p623 129761280 [(130547712, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_623 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((54525952 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((61341696 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((40894464 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((54525952 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((6160384 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h623_hdr h623_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h623_hdr h623_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h623_hdr hbR (intervalNeg_trans hc0 (hc1))

end Erdos1038.Stage2Cert02
