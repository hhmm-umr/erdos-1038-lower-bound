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
# Stage 2 Pure-Kernel Leaf Certificates — Shard 03

Verifies 26 Stage-2 leaves (1399 adaptive `t`-cells) using pure-kernel `by decide`.
-/

@[expose] public section

open scoped Real
open Polynomial Erdos1038.Canonical Erdos1038.CellEval

namespace Erdos1038.Stage2Cert03

private def p23 : LeafParams :=
  ⟨240123904, 851968, 1064960, 851968, 1703936, 770048, 1540096, 221679, 720309, 33498, [(119275520, 124518400, 189352), (124518400, 127795200, 310781), (127795200, 129761280, 366800), (129761280, 130547712, 366800), (130547712, 130940928, 366800), (130940928, 131072000, 366800)]⟩
private theorem h23_hdr : checkLeafHeader p23 = true := by decide
private theorem h23_c0 : checkCells p23 (-131072000) [((-122826752), true), ((-114581504), false), ((-98091008), false), ((-65110016), false), (851968, false), (1064960, false), (60170240, false), (89722880, false), (104499200, false), (111887360, false), (115581440, false), (117428480, false)] 117428480 = true := by decide
private theorem h23_c1 : checkCells p23 117428480 [(119275520, true), (121896960, false), (123207680, true), (123863040, true), (124518400, true), (125337600, true), (126156800, false), (126976000, true), (127385600, true), (127795200, true), (128040960, true), (128286720, true)] 128286720 = true := by decide
private theorem h23_c2 : checkCells p23 128286720 [(128778240, true), (129269760, true), (129515520, true), (129761280, true), (129957888, true), (130154496, false), (130351104, false), (130547712, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_23 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((851968 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((1064960 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((851968 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((1703936 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((770048 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((1540096 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h23_hdr h23_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h23_hdr h23_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h23_hdr h23_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h23_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (hc2)))

private def p51 : LeafParams :=
  ⟨240123904, 1916928, 2129920, 212992, 425984, 0, 385024, 277916, 653214, 18538, [(112721920, 119275520, 164822), (119275520, 124518400, 297088), (124518400, 127795200, 448721), (127795200, 129761280, 681687), (129761280, 130547712, 876370), (130547712, 130940928, 876370), (130940928, 131072000, 876370)]⟩
private theorem h51_hdr : checkLeafHeader p51 = true := by decide
private theorem h51_c0 : checkCells p51 (-131072000) [((-128994048), true), ((-126916096), false), ((-122760192), false), ((-114448384), false), ((-97824768), false), ((-64577536), false), (1916928, false), (2129920, false), (57425920, false), (85073920, false), (98897920, false), (105809920, false)] 105809920 = true := by decide
private theorem h51_c1 : checkCells p51 105809920 [(109265920, false), (110993920, false), (111857920, false), (112289920, false), (112505920, true), (112721920, true), (115998720, true), (117637120, true), (118456320, true), (118865920, false), (119070720, true), (119275520, true)] 119275520 = true := by decide
private theorem h51_c2 : checkCells p51 119275520 [(119930880, true), (120586240, false), (121896960, false), (123207680, true), (123863040, false), (124026880, false), (124108800, false), (124190720, true), (124354560, true), (124518400, true), (124928000, true), (125337600, false)] 125337600 = true := by decide
private theorem h51_c3 : checkCells p51 125337600 [(126156800, false), (126976000, false), (127385600, false), (127488000, true), (127590400, true), (127795200, true), (128286720, true), (128778240, false), (129269760, false), (129392640, true), (129515520, true), (129576960, true)] 129576960 = true := by decide
private theorem h51_c4 : checkCells p51 129576960 [(129607680, true), (129638400, true), (129699840, true), (129761280, true), (129859584, true), (129957888, false), (130154496, true), (130351104, true), (130449408, true), (130498560, true), (130547712, true), (130572288, true)] 130572288 = true := by decide
private theorem h51_c5 : checkCells p51 130572288 [(130596864, true), (130621440, true), (130646016, true), (130670592, true), (130695168, true), (130719744, true), (130744320, true), (130768896, true), (130793472, true), (130818048, true), (130842624, false), (130891776, false)] 130891776 = true := by decide
private theorem h51_c6 : checkCells p51 130891776 [(130940928, false), (131006464, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_51 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((1916928 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((2129920 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((212992 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((425984 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((385024 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h51_hdr h51_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h51_hdr h51_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h51_hdr h51_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h51_hdr h51_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h51_hdr h51_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h51_hdr h51_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc6 := checkCells_cons_sound h51_hdr h51_c6 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h51_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (intervalNeg_trans hc5 (hc6)))))))

private def p104 : LeafParams :=
  ⟨240123904, 2662400, 2768896, 0, 106496, 0, 192512, 280540, 652558, 11092, [(112721920, 119275520, 166771), (119275520, 124518400, 310651), (124518400, 127795200, 458099), (127795200, 129761280, 750255), (129761280, 130547712, 1153123), (130547712, 130940928, 1355134), (130940928, 131072000, 1355134)]⟩
private theorem h104_hdr : checkLeafHeader p104 = true := by decide
private theorem h104_c0 : checkCells p104 (-131072000) [((-128982400), true), ((-126892800), false), ((-122713600), false), ((-114355200), false), ((-97638400), false), ((-64204800), false), (2662400, false), (2768896, false), (57745408, false), (85233664, false), (98977792, false), (105849856, false)] 105849856 = true := by decide
private theorem h104_c1 : checkCells p104 105849856 [(109285888, false), (111003904, false), (111433408, false), (111648160, true), (111755536, true), (111862912, true), (111970288, true), (112077664, true), (112292416, true), (112507168, false), (112721920, true), (115998720, true)] 115998720 = true := by decide
private theorem h104_c2 : checkCells p104 115998720 [(116817920, false), (117637120, true), (118046720, true), (118456320, true), (118865920, true), (119070720, false), (119275520, true), (119930880, false), (120586240, false), (121896960, false), (122552320, false), (123207680, false)] 123207680 = true := by decide
private theorem h104_c3 : checkCells p104 123207680 [(123863040, true), (124190720, true), (124272640, false), (124313600, false), (124354560, true), (124518400, true), (124928000, true), (125337600, false), (126156800, false), (126566400, false), (126976000, false), (127385600, true)] 127385600 = true := by decide
private theorem h104_c4 : checkCells p104 127385600 [(127590400, false), (127641600, true), (127692800, true), (127795200, false), (128286720, true), (128778240, false), (129269760, false), (129515520, false), (129576960, true), (129638400, true), (129699840, true), (129761280, false)] 129761280 = true := by decide
private theorem h104_c5 : checkCells p104 129761280 [(129957888, true), (130154496, false), (130351104, false), (130449408, true), (130498560, true), (130523136, true), (130547712, true), (130572288, true), (130596864, true), (130646016, true), (130695168, true), (130744320, true)] 130744320 = true := by decide
private theorem h104_c6 : checkCells p104 130744320 [(130768896, true), (130793472, true), (130805760, true), (130818048, true), (130830336, false), (130842624, false), (130867200, false), (130891776, false), (130940928, false), (131006464, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_104 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((2662400 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((2768896 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((106496 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((192512 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h104_hdr h104_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h104_hdr h104_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h104_hdr h104_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h104_hdr h104_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h104_hdr h104_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h104_hdr h104_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc6 := checkCells_cons_sound h104_hdr h104_c6 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h104_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (intervalNeg_trans hc5 (hc6)))))))

private def p166 : LeafParams :=
  ⟨240123904, 3181568, 3194880, 0, 106496, 0, 48128, 343757, 566842, 50, [(104857600, 112721920, 155801), (112721920, 119275520, 259263), (119275520, 124518400, 385596), (124518400, 127795200, 566155), (127795200, 129761280, 822791), (129761280, 130547712, 1329408), (130547712, 130940928, 1499755), (130940928, 131072000, 12644494)]⟩
private theorem h166_hdr : checkLeafHeader p166 = true := by decide
private theorem h166_c0 : checkCells p166 (-131072000) [((-126876576), false), ((-122681152), false), ((-114290304), false), ((-97508608), false), ((-63945216), false), (3181568, false), (3194880, false), (54026240, false), (79441920, false), (92149760, false), (98503680, false), (101680640, false)] 101680640 = true := by decide
private theorem h166_c1 : checkCells p166 101680640 [(103269120, false), (104063360, false), (104460480, false), (104857600, false), (108789760, false), (110755840, false), (111738880, false), (112230400, false), (112721920, false), (114360320, false), (115998720, false), (116817920, false)] 116817920 = true := by decide
private theorem h166_c2 : checkCells p166 116817920 [(117637120, false), (118456320, false), (118865920, false), (119275520, false), (119930880, false), (120586240, false), (121896960, false), (122552320, false), (123207680, false), (123863040, true), (124190720, false), (124518400, false)] 124518400 = true := by decide
private theorem h166_c3 : checkCells p166 124518400 [(124928000, false), (125337600, false), (126156800, false), (126566400, false), (126976000, false), (127385600, false), (127590400, false), (127795200, true), (128040960, false), (128286720, false), (128778240, false), (129024000, false)] 129024000 = true := by decide
private theorem h166_c4 : checkCells p166 129024000 [(129269760, true), (129392640, false), (129515520, true), (129638400, false), (129699840, false), (129761280, false), (129957888, false), (130154496, false), (130351104, false), (130547712, false), (130744320, false), (130842624, false)] 130842624 = true := by decide
private theorem h166_c5 : checkCells p166 130842624 [(130891776, false), (130916352, false), (130940928, false), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_166 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3181568 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3194880 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((106496 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((48128 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h166_hdr h166_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h166_hdr h166_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h166_hdr h166_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h166_hdr h166_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h166_hdr h166_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h166_hdr h166_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h166_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p169 : LeafParams :=
  ⟨240123904, 3088384, 3115008, 106496, 212992, 0, 96256, 342887, 567451, 149, [(104857600, 112721920, 152853), (112721920, 119275520, 258550), (119275520, 124518400, 377104), (124518400, 127795200, 549815), (127795200, 129761280, 796522), (129761280, 130547712, 797081), (130547712, 130940928, 3260002), (130940928, 131072000, 12073808)]⟩
private theorem h169_hdr : checkLeafHeader p169 = true := by decide
private theorem h169_c0 : checkCells p169 (-131072000) [((-126879488), false), ((-122686976), false), ((-114301952), false), ((-97531904), false), ((-63991808), false), (3088384, false), (3115008, false), (53986304, false), (79421952, false), (92139776, false), (98498688, false), (101678144, false)] 101678144 = true := by decide
private theorem h169_c1 : checkCells p169 101678144 [(103267872, false), (104857600, true), (108789760, false), (110755840, false), (111738880, false), (112230400, false), (112721920, false), (114360320, true), (115998720, false), (116817920, false), (117637120, false), (118456320, false)] 118456320 = true := by decide
private theorem h169_c2 : checkCells p169 118456320 [(118865920, false), (119275520, false), (119930880, false), (120586240, false), (121896960, false), (122552320, false), (122880000, false), (123207680, false), (123371520, true), (123535360, true), (123699200, true), (123863040, true)] 123863040 = true := by decide
private theorem h169_c3 : checkCells p169 123863040 [(124026880, true), (124190720, true), (124354560, false), (124518400, false), (124928000, false), (125337600, false), (126156800, false), (126566400, false), (126976000, false), (127385600, false), (127590400, false), (127692800, false)] 127692800 = true := by decide
private theorem h169_c4 : checkCells p169 127692800 [(127795200, false), (128040960, false), (128286720, false), (128778240, false), (129269760, true), (129515520, false), (129638400, false), (129761280, true), (129859584, false), (129957888, false), (130154496, false), (130351104, false)] 130351104 = true := by decide
private theorem h169_c5 : checkCells p169 130351104 [(130547712, true), (130744320, false), (130940928, false), (131006464, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_169 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3088384 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3115008 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((106496 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((212992 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((96256 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h169_hdr h169_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h169_hdr h169_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h169_hdr h169_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h169_hdr h169_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h169_hdr h169_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h169_hdr h169_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h169_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p197 : LeafParams :=
  ⟨240123904, 3341312, 3354624, 0, 106496, 0, 48128, 344444, 566196, 50, [(104857600, 112721920, 155432), (112721920, 119275520, 258597), (119275520, 124518400, 386440), (124518400, 127795200, 565644), (127795200, 129761280, 822564), (129761280, 130547712, 1329230), (130547712, 130940928, 1499564), (130940928, 131072000, 12642762)]⟩
private theorem h197_hdr : checkLeafHeader p197 = true := by decide
private theorem h197_c0 : checkCells p197 (-131072000) [((-126871584), false), ((-122671168), false), ((-114270336), false), ((-97468672), false), ((-63865344), false), (3341312, false), (3354624, false), (54106112, false), (79481856, false), (92169728, false), (98513664, false), (101685632, false)] 101685632 = true := by decide
private theorem h197_c1 : checkCells p197 101685632 [(103271616, false), (104857600, true), (108789760, false), (110755840, false), (111738880, false), (112230400, false), (112721920, false), (114360320, false), (115998720, false), (116817920, false), (117637120, false), (118456320, false)] 118456320 = true := by decide
private theorem h197_c2 : checkCells p197 118456320 [(118865920, false), (119275520, false), (119930880, false), (120586240, false), (121896960, false), (122552320, false), (123207680, false), (123863040, false), (124190720, false), (124518400, false), (124928000, false), (125337600, false)] 125337600 = true := by decide
private theorem h197_c3 : checkCells p197 125337600 [(126156800, false), (126566400, false), (126976000, false), (127385600, false), (127590400, false), (127795200, false), (128040960, false), (128286720, false), (128778240, false), (129024000, false), (129269760, false), (129392640, false)] 129392640 = true := by decide
private theorem h197_c4 : checkCells p197 129392640 [(129515520, false), (129638400, false), (129699840, false), (129761280, false), (129957888, false), (130154496, false), (130351104, false), (130547712, false), (130744320, false), (130842624, false), (130891776, false), (130916352, false)] 130916352 = true := by decide
private theorem h197_c5 : checkCells p197 130916352 [(130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_197 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3341312 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3354624 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((106496 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((48128 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h197_hdr h197_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h197_hdr h197_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h197_hdr h197_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h197_hdr h197_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h197_hdr h197_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h197_hdr h197_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h197_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p207 : LeafParams :=
  ⟨240123904, 3301376, 3407872, 0, 106496, 96256, 192512, 345105, 564655, 12457, [(104857600, 112721920, 155444), (112721920, 119275520, 254758), (119275520, 124518400, 386746), (124518400, 127795200, 538047), (127795200, 129761280, 859308), (129761280, 130547712, 1293302), (130547712, 130940928, 1536971), (130940928, 131072000, 1536971)]⟩
private theorem h207_hdr : checkLeafHeader p207 = true := by decide
private theorem h207_c0 : checkCells p207 (-131072000) [((-126872832), true), ((-122673664), false), ((-114275328), false), ((-97478656), false), ((-63885312), false), (3301376, false), (3407872, false), (54132736, false), (79495168, false), (92176384, false), (98516992, false), (101687296, false)] 101687296 = true := by decide
private theorem h207_c1 : checkCells p207 101687296 [(103272448, false), (104065024, false), (104461312, false), (104857600, true), (108789760, false), (109772800, false), (110755840, false), (111738880, true), (112230400, true), (112476160, false), (112721920, false), (113541120, false)] 113541120 = true := by decide
private theorem h207_c2 : checkCells p207 113541120 [(114360320, false), (115998720, false), (116817920, false), (117637120, true), (118456320, true), (118865920, false), (119070720, false), (119275520, false), (119930880, false), (120586240, false), (121896960, false), (122552320, false)] 122552320 = true := by decide
private theorem h207_c3 : checkCells p207 122552320 [(123207680, false), (123863040, true), (124190720, false), (124354560, true), (124518400, true), (124928000, true), (125337600, false), (126156800, false), (126976000, true), (127385600, false), (127590400, false), (127692800, true)] 127692800 = true := by decide
private theorem h207_c4 : checkCells p207 127692800 [(127795200, false), (128286720, true), (128778240, false), (129269760, false), (129515520, false), (129638400, true), (129761280, true), (129957888, false), (130154496, false), (130351104, false), (130449408, true), (130498560, true)] 130498560 = true := by decide
private theorem h207_c5 : checkCells p207 130498560 [(130523136, true), (130547712, true), (130572288, true), (130596864, false), (130646016, false), (130744320, false), (130793472, false), (130842624, false), (130891776, false), (130940928, false), (131006464, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_207 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3301376 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3407872 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((106496 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((96256 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((192512 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h207_hdr h207_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h207_hdr h207_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h207_hdr h207_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h207_hdr h207_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h207_hdr h207_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h207_hdr h207_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h207_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p281 : LeafParams :=
  ⟨240123904, 1703936, 2129920, 851968, 1703936, 1540096, 2310144, 289169, 630015, 39116, [(112721920, 119275520, 168053), (119275520, 124518400, 295214), (124518400, 127795200, 413330), (127795200, 129761280, 446223), (129761280, 130547712, 446223), (130547712, 130940928, 446223), (130940928, 131072000, 446223)]⟩
private theorem h281_hdr : checkLeafHeader p281 = true := by decide
private theorem h281_c0 : checkCells p281 (-131072000) [((-126922752), true), ((-122773504), false), ((-114475008), false), ((-97878016), false), ((-64684032), false), (1703936, false), (2129920, false), (57425920, false), (85073920, false), (98897920, false), (105809920, false), (109265920, false)] 109265920 = true := by decide
private theorem h281_c1 : checkCells p281 109265920 [(110993920, true), (111857920, true), (112721920, true), (115998720, false), (116817920, false), (117637120, true), (118456320, true), (119275520, true), (121896960, true), (122552320, true), (123207680, true), (123863040, true)] 123863040 = true := by decide
private theorem h281_c2 : checkCells p281 123863040 [(124518400, true), (125337600, true), (126156800, true), (126976000, true), (127385600, true), (127795200, true), (128040960, true), (128286720, true), (128778240, true), (129024000, true), (129269760, true), (129392640, true)] 129392640 = true := by decide
private theorem h281_c3 : checkCells p281 129392640 [(129515520, true), (129638400, true), (129761280, true), (129859584, true), (129957888, true), (130056192, true), (130154496, true), (130351104, true), (130547712, true), (130744320, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_281 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((1703936 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((2129920 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((851968 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((1703936 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((1540096 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((2310144 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h281_hdr h281_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h281_hdr h281_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h281_hdr h281_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h281_hdr h281_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h281_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (hc3))))

private def p288 : LeafParams :=
  ⟨240123904, 2555904, 3407872, 0, 851968, 2310144, 3080192, 352014, 544251, 37479, [(104857600, 112721920, 153654), (112721920, 119275520, 266487), (119275520, 124518400, 408131), (124518400, 127795200, 547736), (127795200, 129761280, 547736), (129761280, 130547712, 547736), (130547712, 130940928, 547736), (130940928, 131072000, 547736)]⟩
private theorem h288_hdr : checkLeafHeader p288 = true := by decide
private theorem h288_c0 : checkCells p288 (-131072000) [((-126896128), true), ((-122720256), false), ((-114368512), false), ((-97665024), false), ((-64258048), false), (2555904, false), (3407872, false), (54132736, false), (79495168, false), (92176384, false), (98516992, false), (101687296, false)] 101687296 = true := by decide
private theorem h288_c1 : checkCells p288 101687296 [(104857600, true), (108789760, true), (109772800, true), (110755840, true), (111738880, true), (112721920, true), (115998720, true), (116817920, true), (117637120, true), (119275520, true), (120586240, false), (121241600, false)] 121241600 = true := by decide
private theorem h288_c2 : checkCells p288 121241600 [(121896960, true), (122552320, true), (123207680, true), (123863040, true), (124518400, true), (125337600, true), (126156800, false), (126976000, false), (127385600, true), (127795200, true), (128040960, true), (128286720, true)] 128286720 = true := by decide
private theorem h288_c3 : checkCells p288 128286720 [(128532480, true), (128778240, true), (129024000, true), (129146880, true), (129269760, true), (129392640, true), (129515520, true), (129638400, true), (129761280, true), (129859584, false), (129957888, false), (130154496, false)] 130154496 = true := by decide
private theorem h288_c4 : checkCells p288 130154496 [(130547712, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_288 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((2555904 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3407872 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((851968 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((2310144 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((3080192 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h288_hdr h288_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h288_hdr h288_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h288_hdr h288_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h288_hdr h288_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h288_hdr h288_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h288_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (hc4)))))

private def p297 : LeafParams :=
  ⟨240123904, 2555904, 3407872, 1703936, 2555904, 0, 770048, 344298, 559429, 0, [(104857600, 112721920, 144918), (112721920, 119275520, 244839), (119275520, 124518400, 276389), (124518400, 127795200, 276389), (127795200, 129761280, 919439), (129761280, 130547712, 4357947), (130547712, 130940928, 4357947), (130940928, 131072000, 4357947)]⟩
private theorem h297_hdr : checkLeafHeader p297 = true := by decide
private theorem h297_c0 : checkCells p297 (-131072000) [((-122720256), true), ((-114368512), false), ((-97665024), false), ((-64258048), false), (2555904, false), (3407872, false), (54132736, false), (79495168, false), (92176384, false), (98516992, false), (101687296, false), (104857600, true)] 104857600 = true := by decide
private theorem h297_c1 : checkCells p297 104857600 [(108789760, false), (110755840, false), (112721920, true), (114360320, false), (115998720, false), (117637120, false), (118456320, false), (119275520, true), (119930880, true), (120586240, false), (121896960, true), (123207680, true)] 123207680 = true := by decide
private theorem h297_c2 : checkCells p297 123207680 [(124518400, false), (126156800, false), (126976000, false), (127795200, false), (128778240, false), (128901120, false), (128962560, false), (129024000, true), (129269760, false), (129761280, false), (130547712, false), (130940928, false)] 130940928 = true := by decide
private theorem h297_c3 : checkCells p297 130940928 [(131072000, true)] 131072000 = true := by decide
theorem s2_leaf_297 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((2555904 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3407872 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((1703936 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((2555904 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((770048 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h297_hdr h297_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h297_hdr h297_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h297_hdr h297_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h297_hdr h297_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h297_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (hc3))))

private def p298 : LeafParams :=
  ⟨240123904, 2555904, 2981888, 1703936, 2555904, 770048, 1540096, 349098, 547599, 2036, [(104857600, 112721920, 138291), (112721920, 119275520, 153617), (119275520, 124518400, 153617), (124518400, 127795200, 534054), (127795200, 129761280, 2631700), (129761280, 130547712, 2631700), (130547712, 130940928, 2631700), (130940928, 131072000, 2631700)]⟩
private theorem h298_hdr : checkLeafHeader p298 = true := by decide
private theorem h298_c0 : checkCells p298 (-131072000) [((-126896128), true), ((-122720256), false), ((-114368512), false), ((-97665024), false), ((-64258048), false), (2555904, false), (2981888, false), (53919744, false), (79388672, false), (92123136, false), (98490368, false), (101673984, false)] 101673984 = true := by decide
private theorem h298_c1 : checkCells p298 101673984 [(103265792, false), (104061696, true), (104857600, true), (108789760, true), (110755840, true), (111738880, true), (112230400, true), (112476160, true), (112721920, true), (113131520, true), (113541120, true), (114360320, true)] 114360320 = true := by decide
private theorem h298_c2 : checkCells p298 114360320 [(115179520, true), (115998720, true), (117637120, true), (119275520, false), (121896960, false), (124518400, true), (126156800, false), (126208000, false), (126233600, false), (126246400, false), (126259200, true), (126361600, true)] 126361600 = true := by decide
private theorem h298_c3 : checkCells p298 126361600 [(126566400, false), (126976000, false), (127795200, false), (129761280, false), (130547712, false), (130940928, false), (131006464, false), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_298 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((2555904 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((2981888 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((1703936 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((2555904 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((770048 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((1540096 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h298_hdr h298_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h298_hdr h298_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h298_hdr h298_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h298_hdr h298_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h298_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (hc3))))

private def p312 : LeafParams :=
  ⟨240123904, 851968, 1703936, 1703936, 3407872, 3080192, 4620288, 292919, 614611, 57046, [(112721920, 119275520, 181626), (119275520, 124518400, 268478), (124518400, 127795200, 312054), (127795200, 129761280, 312054), (129761280, 130547712, 312054), (130547712, 130940928, 312054), (130940928, 131072000, 312054)]⟩
private theorem h312_hdr : checkLeafHeader p312 = true := by decide
private theorem h312_c0 : checkCells p312 (-131072000) [((-122826752), true), ((-114581504), false), ((-98091008), false), ((-65110016), false), (851968, false), (1703936, false), (57212928, false), (84967424, false), (98844672, false), (105783296, false), (109252608, true), (112721920, true)] 112721920 = true := by decide
private theorem h312_c1 : checkCells p312 112721920 [(114360320, false), (115998720, true), (117637120, true), (119275520, true), (119603200, true), (119930880, true), (120586240, true), (121896960, true), (123207680, true), (123863040, true), (124518400, true), (124928000, true)] 124928000 = true := by decide
private theorem h312_c2 : checkCells p312 124928000 [(125337600, true), (126156800, true), (126976000, true), (127385600, true), (127795200, true), (128040960, true), (128286720, true), (128532480, true), (128778240, true), (129024000, true), (129269760, true), (129515520, true)] 129515520 = true := by decide
private theorem h312_c3 : checkCells p312 129515520 [(129761280, true), (129957888, true), (130154496, true), (130547712, true), (130744320, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_312 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((851968 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((1703936 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((1703936 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((3407872 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((3080192 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((4620288 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h312_hdr h312_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h312_hdr h312_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h312_hdr h312_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h312_hdr h312_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h312_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (hc3))))

private def p351 : LeafParams :=
  ⟨240123904, 3407872, 3514368, 0, 106496, 96256, 192512, 345609, 564160, 12458, [(104857600, 112721920, 155280), (112721920, 119275520, 254714), (119275520, 124518400, 386741), (124518400, 127795200, 538066), (127795200, 129761280, 859356), (129761280, 130547712, 1293384), (130547712, 130940928, 1537072), (130940928, 131072000, 1537072)]⟩
private theorem h351_hdr : checkLeafHeader p351 = true := by decide
private theorem h351_c0 : checkCells p351 (-131072000) [((-126869504), true), ((-122667008), false), ((-114262016), false), ((-97452032), false), ((-63832064), false), (3407872, false), (3514368, false), (54185984, false), (79521792, false), (92189696, false), (98523648, false), (101690624, false)] 101690624 = true := by decide
private theorem h351_c1 : checkCells p351 101690624 [(103274112, false), (104065856, false), (104461728, false), (104857600, true), (108789760, false), (110755840, true), (111738880, true), (112230400, false), (112476160, false), (112721920, false), (113541120, false), (114360320, false)] 114360320 = true := by decide
private theorem h351_c2 : checkCells p351 114360320 [(115998720, false), (116817920, false), (117637120, true), (118456320, true), (118865920, false), (119275520, true), (119930880, false), (120586240, false), (121896960, false), (123207680, true), (123863040, true), (124190720, false)] 124190720 = true := by decide
private theorem h351_c3 : checkCells p351 124190720 [(124354560, true), (124518400, true), (124928000, true), (125337600, false), (126156800, false), (126976000, true), (127385600, false), (127590400, false), (127692800, true), (127795200, false), (128286720, true), (128778240, false)] 128778240 = true := by decide
private theorem h351_c4 : checkCells p351 128778240 [(129269760, false), (129515520, false), (129638400, true), (129761280, true), (129957888, false), (130154496, false), (130351104, false), (130449408, true), (130498560, true), (130547712, true), (130572288, false), (130596864, false)] 130596864 = true := by decide
private theorem h351_c5 : checkCells p351 130596864 [(130646016, false), (130744320, false), (130842624, false), (130891776, false), (130940928, false), (131006464, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_351 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3407872 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3514368 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((106496 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((96256 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((192512 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h351_hdr h351_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h351_hdr h351_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h351_hdr h351_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h351_hdr h351_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h351_hdr h351_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h351_hdr h351_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h351_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p359 : LeafParams :=
  ⟨240123904, 3514368, 3620864, 0, 106496, 192512, 385024, 346724, 562244, 12745, [(104857600, 112721920, 154806), (112721920, 119275520, 254184), (119275520, 124518400, 381270), (124518400, 127795200, 539156), (127795200, 129761280, 876801), (129761280, 130547712, 1347656), (130547712, 130940928, 1580165), (130940928, 131072000, 1580165)]⟩
private theorem h359_hdr : checkLeafHeader p359 = true := by decide
private theorem h359_c0 : checkCells p359 (-131072000) [((-126866176), true), ((-122660352), false), ((-114248704), false), ((-97425408), false), ((-63778816), false), (3514368, false), (3620864, false), (54239232, false), (79548416, false), (92203008, false), (98530304, false), (101693952, false)] 101693952 = true := by decide
private theorem h359_c1 : checkCells p359 101693952 [(103275776, false), (104066688, false), (104462144, false), (104857600, true), (108789760, false), (110755840, false), (111738880, false), (112230400, false), (112476160, true), (112721920, true), (113541120, false), (114360320, false)] 114360320 = true := by decide
private theorem h359_c2 : checkCells p359 114360320 [(115998720, false), (117637120, true), (118456320, false), (118865920, false), (119070720, true), (119275520, false), (119930880, false), (120586240, false), (121896960, false), (123207680, false), (123863040, false), (124026880, false)] 124026880 = true := by decide
private theorem h359_c3 : checkCells p359 124026880 [(124190720, true), (124518400, true), (124928000, false), (125337600, false), (126156800, false), (126976000, false), (127385600, false), (127590400, true), (127795200, false), (128286720, false), (128778240, false), (129269760, false)] 129269760 = true := by decide
private theorem h359_c4 : checkCells p359 129269760 [(129515520, true), (129638400, true), (129761280, true), (129957888, false), (130154496, false), (130351104, true), (130449408, true), (130498560, true), (130523136, true), (130547712, true), (130572288, true), (130596864, false)] 130596864 = true := by decide
private theorem h359_c5 : checkCells p359 130596864 [(130646016, false), (130695168, false), (130744320, false), (130793472, false), (130842624, false), (130891776, false), (130940928, false), (131006464, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_359 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3514368 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3620864 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((106496 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((192512 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((385024 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h359_hdr h359_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h359_hdr h359_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h359_hdr h359_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h359_hdr h359_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h359_hdr h359_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h359_hdr h359_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h359_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p368 : LeafParams :=
  ⟨240123904, 3620864, 3727360, 0, 212992, 192512, 385024, 347528, 561048, 17716, [(104857600, 112721920, 153291), (112721920, 119275520, 253226), (119275520, 124518400, 376092), (124518400, 127795200, 539016), (127795200, 129761280, 839830), (129761280, 130547712, 1073253), (130547712, 130940928, 1073253), (130940928, 131072000, 1073253)]⟩
private theorem h368_hdr : checkLeafHeader p368 = true := by decide
private theorem h368_c0 : checkCells p368 (-131072000) [((-128967424), true), ((-126862848), false), ((-122653696), false), ((-114235392), false), ((-97398784), false), ((-63725568), false), (3620864, false), (3727360, false), (54292480, false), (79575040, false), (92216320, false), (98536960, false)] 98536960 = true := by decide
private theorem h368_c1 : checkCells p368 98536960 [(101697280, false), (103277440, false), (104067520, false), (104462560, false), (104660080, true), (104857600, true), (108789760, true), (110755840, true), (111738880, true), (112230400, true), (112291840, false), (112322560, false)] 112322560 = true := by decide
private theorem h368_c2 : checkCells p368 112322560 [(112353280, true), (112476160, true), (112721920, true), (113541120, true), (114360320, false), (115998720, false), (116817920, false), (117637120, true), (118456320, true), (118865920, true), (118917120, true), (118968320, true)] 118968320 = true := by decide
private theorem h368_c3 : checkCells p368 118968320 [(119070720, true), (119275520, true), (119930880, true), (120586240, false), (121896960, false), (123207680, true), (123863040, false), (124026880, false), (124108800, false), (124149760, true), (124190720, true), (124354560, true)] 124354560 = true := by decide
private theorem h368_c4 : checkCells p368 124354560 [(124518400, true), (124928000, true), (125337600, false), (126156800, false), (126976000, false), (127385600, false), (127398400, false), (127411200, true), (127436800, true), (127488000, true), (127590400, true), (127795200, true)] 127795200 = true := by decide
private theorem h368_c5 : checkCells p368 127795200 [(128286720, true), (128778240, false), (129269760, false), (129392640, true), (129515520, true), (129546240, true), (129576960, true), (129592320, true), (129607680, true), (129623040, true), (129638400, true), (129653760, true)] 129653760 = true := by decide
private theorem h368_c6 : checkCells p368 129653760 [(129669120, true), (129699840, true), (129730560, true), (129761280, true), (129810432, true), (129859584, false), (129957888, false), (130154496, true), (130252800, true), (130351104, true), (130400256, true), (130424832, true)] 130424832 = true := by decide
private theorem h368_c7 : checkCells p368 130424832 [(130449408, true), (130461696, true), (130473984, true), (130486272, true), (130498560, true), (130510848, true), (130516992, true), (130523136, true), (130529280, true), (130535424, true), (130541568, true), (130547712, true)] 130547712 = true := by decide
private theorem h368_c8 : checkCells p368 130547712 [(130550784, true), (130553856, true), (130560000, true), (130566144, true), (130572288, true), (130584576, true), (130596864, true), (130609152, true), (130621440, true), (130633728, true), (130646016, false), (130695168, false)] 130695168 = true := by decide
private theorem h368_c9 : checkCells p368 130695168 [(130744320, false), (130842624, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_368 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3620864 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3727360 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((212992 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((192512 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((385024 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h368_hdr h368_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h368_hdr h368_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h368_hdr h368_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h368_hdr h368_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h368_hdr h368_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h368_hdr h368_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc6 := checkCells_cons_sound h368_hdr h368_c6 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc7 := checkCells_cons_sound h368_hdr h368_c7 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc8 := checkCells_cons_sound h368_hdr h368_c8 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc9 := checkCells_cons_sound h368_hdr h368_c9 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h368_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (intervalNeg_trans hc5 (intervalNeg_trans hc6 (intervalNeg_trans hc7 (intervalNeg_trans hc8 (hc9))))))))))

private def p384 : LeafParams :=
  ⟨240123904, 3407872, 3620864, 425984, 638976, 385024, 770048, 347693, 558159, 25303, [(104857600, 112721920, 150276), (112721920, 119275520, 248367), (119275520, 124518400, 363125), (124518400, 127795200, 526830), (127795200, 129761280, 741726), (129761280, 130547712, 858804), (130547712, 130940928, 858804), (130940928, 131072000, 858804)]⟩
private theorem h384_hdr : checkLeafHeader p384 = true := by decide
private theorem h384_c0 : checkCells p384 (-131072000) [((-126869504), true), ((-122667008), false), ((-114262016), false), ((-97452032), false), ((-63832064), false), (3407872, false), (3620864, false), (54239232, false), (79548416, false), (92203008, false), (98530304, false), (101693952, false)] 101693952 = true := by decide
private theorem h384_c1 : checkCells p384 101693952 [(103275776, false), (104857600, true), (108789760, false), (110755840, false), (111738880, false), (112230400, true), (112721920, true), (114360320, true), (115998720, false), (117637120, false), (118456320, false), (118865920, true)] 118865920 = true := by decide
private theorem h384_c2 : checkCells p384 118865920 [(119275520, true), (119930880, false), (120586240, false), (121896960, false), (123207680, false), (123535360, false), (123863040, true), (124190720, true), (124518400, true), (125337600, true), (126156800, false), (126976000, false)] 126976000 = true := by decide
private theorem h384_c3 : checkCells p384 126976000 [(127385600, true), (127590400, true), (127795200, true), (128286720, true), (128778240, false), (129269760, true), (129515520, true), (129638400, true), (129699840, true), (129761280, true), (129810432, true), (129859584, true)] 129859584 = true := by decide
private theorem h384_c4 : checkCells p384 129859584 [(129957888, true), (130154496, true), (130351104, true), (130449408, true), (130547712, true), (130596864, true), (130646016, true), (130744320, true), (130842624, true), (130940928, false), (131006464, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_384 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3407872 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3620864 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((425984 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((638976 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((385024 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((770048 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h384_hdr h384_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h384_hdr h384_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h384_hdr h384_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h384_hdr h384_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h384_hdr h384_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h384_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (hc4)))))

private def p395 : LeafParams :=
  ⟨240123904, 4153344, 4259840, 0, 212992, 96256, 192512, 349748, 559488, 10611, [(104857600, 112721920, 152827), (112721920, 119275520, 258251), (119275520, 124518400, 366906), (124518400, 127795200, 564993), (127795200, 129761280, 691351), (129761280, 130547712, 997150), (130547712, 130940928, 3229082), (130940928, 131072000, 3229082)]⟩
private theorem h395_hdr : checkLeafHeader p395 = true := by decide
private theorem h395_c0 : checkCells p395 (-131072000) [((-126846208), true), ((-122620416), false), ((-114168832), false), ((-97265664), false), ((-63459328), false), (4153344, false), (4259840, false), (54558720, false), (79708160, false), (92282880, false), (98570240, false), (101713920, false)] 101713920 = true := by decide
private theorem h395_c1 : checkCells p395 101713920 [(103285760, false), (104071680, false), (104464640, false), (104857600, true), (108789760, false), (109772800, false), (110755840, false), (111738880, true), (112230400, true), (112476160, false), (112721920, false), (113541120, false)] 113541120 = true := by decide
private theorem h395_c2 : checkCells p395 113541120 [(114360320, false), (115998720, false), (116817920, false), (117637120, true), (118456320, true), (118865920, true), (119070720, false), (119275520, true), (119930880, true), (120586240, false), (121896960, false), (122552320, true)] 122552320 = true := by decide
private theorem h395_c3 : checkCells p395 122552320 [(122880000, true), (123207680, true), (123535360, true), (123863040, true), (124190720, true), (124272640, false), (124354560, true), (124518400, true), (124928000, false), (125337600, false), (126156800, false), (126976000, false)] 126976000 = true := by decide
private theorem h395_c4 : checkCells p395 126976000 [(127385600, false), (127590400, false), (127692800, true), (127795200, true), (127918080, true), (128040960, false), (128286720, false), (128778240, true), (129024000, true), (129269760, true), (129515520, true), (129576960, true)] 129576960 = true := by decide
private theorem h395_c5 : checkCells p395 129576960 [(129638400, false), (129761280, false), (129957888, false), (130154496, false), (130351104, false), (130400256, true), (130449408, false), (130547712, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_395 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((4153344 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((4259840 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((212992 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((96256 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((192512 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h395_hdr h395_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h395_hdr h395_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h395_hdr h395_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h395_hdr h395_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h395_hdr h395_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h395_hdr h395_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h395_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p415 : LeafParams :=
  ⟨240123904, 3407872, 3833856, 425984, 851968, 1155072, 1540096, 350009, 552281, 30430, [(104857600, 112721920, 149398), (112721920, 119275520, 245374), (119275520, 124518400, 367241), (124518400, 127795200, 540922), (127795200, 129761280, 713394), (129761280, 130547712, 713394), (130547712, 130940928, 713394), (130940928, 131072000, 713394)]⟩
private theorem h415_hdr : checkLeafHeader p415 = true := by decide
private theorem h415_c0 : checkCells p415 (-131072000) [((-122667008), true), ((-114262016), false), ((-97452032), false), ((-63832064), false), (3407872, false), (3833856, false), (54345728, false), (79601664, false), (92229632, false), (98543616, false), (101700608, false), (104857600, true)] 104857600 = true := by decide
private theorem h415_c1 : checkCells p415 104857600 [(108789760, false), (110755840, false), (112721920, true), (114360320, false), (115998720, false), (117637120, false), (118456320, true), (119275520, false), (120586240, false), (121896960, false), (123207680, true), (123863040, true)] 123863040 = true := by decide
private theorem h415_c2 : checkCells p415 123863040 [(124518400, false), (126156800, true), (126976000, true), (127385600, true), (127795200, true), (128286720, true), (128778240, false), (129269760, false), (129761280, true), (129957888, false), (130154496, false), (130351104, false)] 130351104 = true := by decide
private theorem h415_c3 : checkCells p415 130351104 [(130547712, false), (130744320, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_415 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3407872 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3833856 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((425984 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((851968 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((1155072 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((1540096 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h415_hdr h415_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h415_hdr h415_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h415_hdr h415_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h415_hdr h415_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h415_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (hc3))))

private def p425 : LeafParams :=
  ⟨240123904, 3407872, 3833856, 851968, 1277952, 770048, 1540096, 351245, 549579, 36272, [(104857600, 112721920, 147675), (112721920, 119275520, 243067), (119275520, 124518400, 358437), (124518400, 127795200, 499183), (127795200, 129761280, 602900), (129761280, 130547712, 602900), (130547712, 130940928, 602900), (130940928, 131072000, 602900)]⟩
private theorem h425_hdr : checkLeafHeader p425 = true := by decide
private theorem h425_c0 : checkCells p425 (-131072000) [((-126869504), true), ((-122667008), false), ((-114262016), false), ((-97452032), false), ((-63832064), false), (3407872, false), (3833856, false), (54345728, false), (79601664, false), (92229632, false), (98543616, false), (101700608, false)] 101700608 = true := by decide
private theorem h425_c1 : checkCells p425 101700608 [(103279104, false), (104068352, true), (104857600, true), (108789760, true), (110755840, false), (111738880, true), (112721920, true), (114360320, true), (115998720, false), (117637120, false), (118456320, true), (119275520, true)] 119275520 = true := by decide
private theorem h425_c2 : checkCells p425 119275520 [(120586240, true), (121896960, false), (122552320, false), (123207680, true), (123863040, true), (124518400, true), (125337600, true), (126156800, false), (126566400, true), (126976000, true), (127385600, true), (127590400, true)] 127590400 = true := by decide
private theorem h425_c3 : checkCells p425 127590400 [(127795200, true), (128040960, true), (128286720, true), (128778240, true), (129269760, true), (129515520, true), (129638400, true), (129761280, true), (129810432, true), (129859584, true), (129957888, true), (130056192, true)] 130056192 = true := by decide
private theorem h425_c4 : checkCells p425 130056192 [(130154496, true), (130252800, true), (130351104, true), (130449408, true), (130547712, true), (130646016, true), (130744320, true), (130940928, true), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_425 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3407872 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3833856 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((851968 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((1277952 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((770048 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((1540096 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h425_hdr h425_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h425_hdr h425_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h425_hdr h425_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h425_hdr h425_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h425_hdr h425_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h425_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (hc4)))))

private def p437 : LeafParams :=
  ⟨240123904, 4579328, 4605952, 0, 212992, 96256, 192512, 352031, 557091, 10622, [(104857600, 112721920, 153151), (112721920, 119275520, 258642), (119275520, 124518400, 367363), (124518400, 127795200, 565632), (127795200, 129761280, 692105), (129761280, 130547712, 998201), (130547712, 130940928, 3232340), (130940928, 131072000, 3232340)]⟩
private theorem h437_hdr : checkLeafHeader p437 = true := by decide
private theorem h437_c0 : checkCells p437 (-131072000) [((-126832896), false), ((-122593792), false), ((-114115584), false), ((-97159168), false), ((-63246336), false), (4579328, false), (4605952, false), (54731776, false), (79794688, false), (92326144, false), (98591872, false), (101724736, false)] 101724736 = true := by decide
private theorem h437_c1 : checkCells p437 101724736 [(103291168, false), (104074384, false), (104857600, true), (108789760, false), (110755840, false), (111738880, false), (112230400, false), (112721920, false), (114360320, true), (115998720, false), (117637120, true), (118456320, false)] 118456320 = true := by decide
private theorem h437_c2 : checkCells p437 118456320 [(118865920, false), (119275520, true), (119930880, false), (120586240, false), (121896960, false), (122552320, false), (123207680, true), (123863040, true), (124190720, false), (124354560, true), (124518400, false), (125337600, true)] 125337600 = true := by decide
private theorem h437_c3 : checkCells p437 125337600 [(126156800, false), (126976000, false), (127385600, false), (127590400, false), (127795200, true), (128040960, true), (128286720, false), (128778240, true), (129269760, true), (129515520, false), (129638400, true), (129761280, false)] 129761280 = true := by decide
private theorem h437_c4 : checkCells p437 129761280 [(130154496, false), (130351104, false), (130449408, false), (130547712, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_437 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((4579328 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((4605952 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((212992 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((96256 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((192512 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h437_hdr h437_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h437_hdr h437_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h437_hdr h437_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h437_hdr h437_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h437_hdr h437_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h437_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (hc4)))))

private def p471 : LeafParams :=
  ⟨240123904, 4898816, 4925440, 0, 212992, 0, 96256, 354584, 554612, 103, [(104857600, 112721920, 163276), (112721920, 119275520, 259655), (119275520, 124518400, 380109), (124518400, 127795200, 553934), (127795200, 129761280, 802027), (129761280, 130547712, 802597), (130547712, 130940928, 3300545), (130940928, 131072000, 12121882)]⟩
private theorem h471_hdr : checkLeafHeader p471 = true := by decide
private theorem h471_c0 : checkCells p471 (-131072000) [((-122573824), false), ((-114075648), false), ((-97079296), false), ((-63086592), false), (4898816, false), (4925440, false), (54891520, false), (79874560, false), (92366080, false), (98611840, false), (101734720, false), (103296160, false)] 103296160 = true := by decide
private theorem h471_c1 : checkCells p471 103296160 [(104857600, false), (108789760, false), (110755840, false), (111738880, false), (112721920, false), (114360320, false), (115998720, false), (117637120, false), (118456320, false), (119275520, false), (120586240, true), (121896960, false)] 121896960 = true := by decide
private theorem h471_c2 : checkCells p471 121896960 [(122552320, false), (123207680, false), (123863040, false), (124190720, false), (124518400, false), (124928000, false), (125337600, false), (126156800, false), (126976000, false), (127385600, false), (127590400, false), (127795200, false)] 127795200 = true := by decide
private theorem h471_c3 : checkCells p471 127795200 [(128286720, false), (128778240, false), (129269760, false), (129515520, false), (129761280, true), (129957888, false), (130154496, false), (130351104, false), (130547712, false), (130744320, false), (130940928, false), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_471 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((4898816 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((4925440 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((212992 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((96256 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h471_hdr h471_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h471_hdr h471_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h471_hdr h471_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h471_hdr h471_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h471_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (hc3))))

private def p506 : LeafParams :=
  ⟨240123904, 3407872, 4259840, 851968, 1703936, 2310144, 3080192, 378504, 504345, 45469, [(91750400, 104857600, 47557), (104857600, 112721920, 178453), (112721920, 119275520, 277396), (119275520, 124518400, 401800), (124518400, 127795200, 525534), (127795200, 129761280, 525534), (129761280, 130547712, 525534), (130547712, 130940928, 525534), (130940928, 131072000, 525534)]⟩
private theorem h506_hdr : checkLeafHeader p506 = true := by decide
private theorem h506_c0 : checkCells p506 (-131072000) [((-122667008), true), ((-114262016), false), ((-97452032), false), ((-63832064), false), (3407872, false), (4259840, false), (48005120, false), (69877760, false), (91750400, false), (98304000, false), (101580800, false), (104857600, true)] 104857600 = true := by decide
private theorem h506_c1 : checkCells p506 104857600 [(108789760, false), (110755840, true), (112721920, true), (115998720, false), (117637120, true), (119275520, false), (120586240, false), (121896960, true), (123207680, false), (124518400, true), (126156800, true), (126976000, false)] 126976000 = true := by decide
private theorem h506_c2 : checkCells p506 126976000 [(127795200, true), (128778240, true), (129761280, true), (130154496, false), (130547712, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_506 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3407872 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((4259840 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((851968 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((1703936 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((2310144 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((3080192 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h506_hdr h506_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h506_hdr h506_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h506_hdr h506_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h506_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (hc2)))

private def p558 : LeafParams :=
  ⟨240123904, 3407872, 5111808, 3407872, 5111808, 3080192, 6160384, 365957, 507990, 76660, [(104857600, 112721920, 174044), (112721920, 119275520, 245929), (119275520, 124518400, 296150), (124518400, 127795200, 296150), (127795200, 129761280, 296150), (129761280, 130547712, 296150), (130547712, 130940928, 296150), (130940928, 131072000, 296150)]⟩
private theorem h558_hdr : checkLeafHeader p558 = true := by decide
private theorem h558_c0 : checkCells p558 (-131072000) [((-114262016), true), ((-97452032), false), ((-63832064), false), (3407872, false), (5111808, false), (54984704, false), (79921152, false), (92389376, false), (98623488, false), (104857600, true), (105840640, false), (106823680, true)] 106823680 = true := by decide
private theorem h558_c1 : checkCells p558 106823680 [(108789760, true), (112721920, true), (114360320, true), (115998720, true), (119275520, true), (121896960, true), (124518400, true), (126156800, true), (127795200, true), (128778240, true), (129761280, true), (130547712, true)] 130547712 = true := by decide
private theorem h558_c2 : checkCells p558 130547712 [(130940928, true), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_558 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3407872 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((5111808 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((3407872 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((5111808 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((3080192 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((6160384 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h558_hdr h558_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h558_hdr h558_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h558_hdr h558_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h558_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (hc2)))

private def p568 : LeafParams :=
  ⟨240123904, 3407872, 6815744, 10223616, 13631488, 0, 6160384, 394328, 442402, 0, [(112721920, 119275520, 475553), (119275520, 124518400, 1549911), (124518400, 127795200, 1549911), (127795200, 129761280, 1549911), (129761280, 130547712, 1549911), (130547712, 130940928, 1549911), (130940928, 131072000, 1549911)]⟩
private theorem h568_hdr : checkLeafHeader p568 = true := by decide
private theorem h568_c0 : checkCells p568 (-131072000) [((-114262016), true), ((-97452032), true), ((-63832064), false), (3407872, false), (6815744, false), (59768832, false), (86245376, false), (112721920, true), (112926720, false), (113131520, true), (113541120, true), (114360320, false)] 114360320 = true := by decide
private theorem h568_c1 : checkCells p568 114360320 [(115998720, false), (119275520, false), (124518400, false), (127795200, false), (129761280, false), (130547712, false), (130940928, false), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_568 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3407872 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((6815744 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((10223616 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((13631488 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((6160384 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h568_hdr h568_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h568_hdr h568_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h568_hdr hbR (intervalNeg_trans hc0 (hc1))

private def p601 : LeafParams :=
  ⟨240123904, 13631488, 20447232, 6815744, 13631488, 0, 6160384, 397271, 459484, 11916, [(112721920, 119275520, 301753), (119275520, 124518400, 1291566), (124518400, 127795200, 1291566), (127795200, 129761280, 1291566), (129761280, 130547712, 1291566), (130547712, 130940928, 1291566), (130940928, 131072000, 1291566)]⟩
private theorem h601_hdr : checkLeafHeader p601 = true := by decide
private theorem h601_c0 : checkCells p601 (-131072000) [((-94896128), true), ((-58720256), true), ((-22544384), false), (13631488, false), (20447232, false), (66584576, false), (89653248, false), (112721920, false), (115998720, true), (119275520, false), (124518400, false), (127795200, false)] 127795200 = true := by decide
private theorem h601_c1 : checkCells p601 127795200 [(129761280, false), (130547712, false), (130940928, true), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_601 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((13631488 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((20447232 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((6815744 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((13631488 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((6160384 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h601_hdr h601_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h601_hdr h601_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h601_hdr hbR (intervalNeg_trans hc0 (hc1))

private def p602 : LeafParams :=
  ⟨240123904, 20447232, 27262976, 0, 6815744, 0, 6160384, 415871, 462785, 106502, [(104857600, 112721920, 8588), (112721920, 119275520, 102331), (119275520, 124518400, 102331), (124518400, 127795200, 102331), (127795200, 129761280, 102331), (129761280, 130547712, 102331), (130547712, 130940928, 102331), (130940928, 131072000, 102331)]⟩
private theorem h602_hdr : checkLeafHeader p602 = true := by decide
private theorem h602_c0 : checkCells p602 (-131072000) [((-126337024), true), ((-121602048), true), ((-119234560), true), ((-118050816), true), ((-116867072), true), ((-116275200), true), ((-115683328), true), ((-115091456), true), ((-114499584), true), ((-113907712), true), ((-113315840), true), ((-112132096), true)] (-112132096) = true := by decide
private theorem h602_c1 : checkCells p602 (-112132096) [((-93192192), true), ((-74252288), true), ((-55312384), false), ((-17432576), false), (20447232, false), (27262976, false), (66060288, false), (85458944, false), (104857600, true), (108789760, true), (112721920, true), (114360320, true)] 114360320 = true := by decide
private theorem h602_c2 : checkCells p602 114360320 [(115998720, true), (117637120, true), (118456320, true), (118865920, true), (119275520, true), (119603200, true), (119930880, true), (120258560, true), (120586240, true), (120913920, true), (121241600, true), (121569280, true)] 121569280 = true := by decide
private theorem h602_c3 : checkCells p602 121569280 [(121896960, true), (122224640, true), (122552320, true), (123207680, true), (123863040, true), (124518400, true), (125337600, true), (126156800, true), (126976000, true), (127795200, true), (128778240, false), (129761280, false)] 129761280 = true := by decide
private theorem h602_c4 : checkCells p602 129761280 [(130547712, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_602 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((20447232 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((27262976 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((6815744 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((6160384 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h602_hdr h602_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h602_hdr h602_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h602_hdr h602_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h602_hdr h602_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h602_hdr h602_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h602_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (hc4)))))

end Erdos1038.Stage2Cert03
