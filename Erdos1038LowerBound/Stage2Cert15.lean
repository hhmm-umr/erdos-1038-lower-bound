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
# Stage 2 Pure-Kernel Leaf Certificates — Shard 15

Verifies 27 Stage-2 leaves (1401 adaptive `t`-cells) using pure-kernel `by decide`.
-/

@[expose] public section

open scoped Real
open Polynomial Erdos1038.Canonical Erdos1038.CellEval

namespace Erdos1038.Stage2Cert15

private def p26 : LeafParams :=
  ⟨240123904, 1277952, 1703936, 1277952, 1703936, 770048, 1540096, 283096, 638772, 37347, [(112721920, 119275520, 161030), (119275520, 124518400, 281259), (124518400, 127795200, 397659), (127795200, 129761280, 461686), (129761280, 130547712, 461686), (130547712, 130940928, 461686), (130940928, 131072000, 461686)]⟩
private theorem h26_hdr : checkLeafHeader p26 = true := by decide
private theorem h26_c0 : checkCells p26 (-131072000) [((-126936064), true), ((-122800128), false), ((-114528256), false), ((-97984512), false), ((-64897024), false), (1277952, false), (1703936, false), (57212928, false), (84967424, false), (98844672, false), (105783296, false), (109252608, false)] 109252608 = true := by decide
private theorem h26_c1 : checkCells p26 109252608 [(110987264, false), (112721920, true), (115998720, false), (117637120, false), (118456320, true), (119275520, true), (120586240, false), (121896960, false), (123207680, true), (123863040, true), (124518400, true), (125337600, true)] 125337600 = true := by decide
private theorem h26_c2 : checkCells p26 125337600 [(126156800, false), (126976000, true), (127385600, true), (127590400, true), (127795200, true), (128040960, true), (128286720, true), (128778240, true), (129269760, true), (129515520, true), (129761280, true), (129957888, true)] 129957888 = true := by decide
private theorem h26_c3 : checkCells p26 129957888 [(130154496, true), (130351104, true), (130547712, true), (130744320, true), (130940928, false), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_26 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((1277952 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((1703936 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((1277952 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((1703936 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((770048 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((1540096 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h26_hdr h26_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h26_hdr h26_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h26_hdr h26_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h26_hdr h26_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h26_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (hc3))))

private def p34 : LeafParams :=
  ⟨240123904, 851968, 1703936, 851968, 1703936, 2310144, 3080192, 287595, 628805, 39738, [(112721920, 119275520, 179993), (119275520, 124518400, 317313), (124518400, 127795200, 443381), (127795200, 129761280, 443381), (129761280, 130547712, 443381), (130547712, 130940928, 443381), (130940928, 131072000, 443381)]⟩
private theorem h34_hdr : checkLeafHeader p34 = true := by decide
private theorem h34_c0 : checkCells p34 (-131072000) [((-122826752), true), ((-114581504), false), ((-98091008), false), ((-65110016), false), (851968, false), (1703936, false), (57212928, false), (84967424, false), (98844672, false), (105783296, false), (109252608, false), (112721920, true)] 112721920 = true := by decide
private theorem h34_c1 : checkCells p34 112721920 [(115998720, false), (117637120, true), (119275520, true), (120586240, false), (121896960, true), (123207680, true), (124518400, true), (126156800, true), (126976000, false), (127795200, true), (128286720, false), (128778240, false)] 128778240 = true := by decide
private theorem h34_c2 : checkCells p34 128778240 [(129269760, true), (129761280, true), (129957888, true), (130154496, false), (130547712, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_34 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((851968 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((1703936 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((851968 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((1703936 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((2310144 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((3080192 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h34_hdr h34_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h34_hdr h34_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h34_hdr h34_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h34_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (hc2)))

private def p67 : LeafParams :=
  ⟨240123904, 2342912, 2555904, 212992, 425984, 0, 192512, 279784, 652452, 243, [(112721920, 119275520, 171847), (119275520, 124518400, 293369), (124518400, 127795200, 479970), (127795200, 129761280, 528857), (129761280, 130547712, 747894), (130547712, 130940928, 5693559), (130940928, 131072000, 5693559)]⟩
private theorem h67_hdr : checkLeafHeader p67 = true := by decide
private theorem h67_c0 : checkCells p67 (-131072000) [((-126902784), true), ((-122733568), false), ((-114395136), false), ((-97718272), false), ((-64364544), false), (2342912, false), (2555904, false), (57638912, false), (85180416, false), (98951168, false), (105836544, false), (109279232, false)] 109279232 = true := by decide
private theorem h67_c1 : checkCells p67 109279232 [(111000576, false), (111861248, false), (112291584, false), (112506752, false), (112721920, false), (115998720, false), (117637120, true), (118456320, true), (118865920, false), (119070720, false), (119275520, false), (119930880, false)] 119930880 = true := by decide
private theorem h67_c2 : checkCells p67 119930880 [(120586240, false), (121896960, false), (122552320, false), (123207680, true), (123863040, true), (124190720, false), (124354560, true), (124518400, false), (125337600, true), (126156800, false), (126976000, false), (127385600, false)] 127385600 = true := by decide
private theorem h67_c3 : checkCells p67 127385600 [(127590400, false), (127692800, false), (127795200, true), (127918080, true), (128040960, false), (128286720, false), (128778240, true), (129269760, true), (129761280, true), (130154496, false), (130351104, false), (130400256, true)] 130400256 = true := by decide
private theorem h67_c4 : checkCells p67 130400256 [(130449408, false), (130547712, false), (130940928, false), (131006464, false), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_67 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((2342912 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((2555904 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((212992 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((425984 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((192512 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h67_hdr h67_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h67_hdr h67_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h67_hdr h67_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h67_hdr h67_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h67_hdr h67_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h67_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (hc4)))))

private def p89 : LeafParams :=
  ⟨240123904, 2129920, 2555904, 425984, 851968, 1155072, 1540096, 285708, 639332, 27339, [(112721920, 119275520, 164722), (119275520, 124518400, 298028), (124518400, 127795200, 467244), (127795200, 129761280, 631287), (129761280, 130547712, 631287), (130547712, 130940928, 631287), (130940928, 131072000, 631287)]⟩
private theorem h89_hdr : checkLeafHeader p89 = true := by decide
private theorem h89_c0 : checkCells p89 (-131072000) [((-126909440), true), ((-122746880), false), ((-114421760), false), ((-97771520), false), ((-64471040), false), (2129920, false), (2555904, false), (57638912, false), (85180416, false), (98951168, false), (105836544, false), (109279232, false)] 109279232 = true := by decide
private theorem h89_c1 : checkCells p89 109279232 [(111000576, false), (112721920, true), (115998720, false), (117637120, false), (118456320, true), (119275520, true), (121896960, true), (122552320, false), (123207680, true), (123863040, true), (124518400, true), (126156800, true)] 126156800 = true := by decide
private theorem h89_c2 : checkCells p89 126156800 [(126976000, true), (127385600, true), (127795200, true), (128286720, true), (128778240, false), (129269760, false), (129515520, false), (129761280, true), (129957888, true), (130154496, true), (130351104, true), (130449408, false)] 130449408 = true := by decide
private theorem h89_c3 : checkCells p89 130449408 [(130547712, false), (130646016, false), (130744320, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_89 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((2129920 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((2555904 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((425984 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((851968 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((1155072 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((1540096 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h89_hdr h89_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h89_hdr h89_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h89_hdr h89_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h89_hdr h89_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h89_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (hc3))))

private def p108 : LeafParams :=
  ⟨240123904, 2662400, 2768896, 106496, 212992, 192512, 385024, 281421, 650528, 13320, [(112721920, 119275520, 166427), (119275520, 124518400, 303562), (124518400, 127795200, 456917), (127795200, 129761280, 739928), (129761280, 130547712, 1095321), (130547712, 130940928, 1293255), (130940928, 131072000, 1293255)]⟩
private theorem h108_hdr : checkLeafHeader p108 = true := by decide
private theorem h108_c0 : checkCells p108 (-131072000) [((-126892800), true), ((-122713600), false), ((-114355200), false), ((-97638400), false), ((-64204800), false), (2662400, false), (2768896, false), (57745408, false), (85233664, false), (98977792, false), (105849856, false), (109285888, false)] 109285888 = true := by decide
private theorem h108_c1 : checkCells p108 109285888 [(111003904, false), (112721920, true), (115998720, false), (117637120, false), (118456320, false), (118865920, false), (119275520, true), (120586240, true), (121896960, false), (123207680, false), (123863040, false), (124190720, true)] 124190720 = true := by decide
private theorem h108_c2 : checkCells p108 124190720 [(124518400, true), (125337600, true), (126156800, false), (126976000, false), (127385600, false), (127590400, true), (127795200, false), (128286720, false), (128778240, false), (129269760, false), (129515520, true), (129638400, false)] 129638400 = true := by decide
private theorem h108_c3 : checkCells p108 129638400 [(129761280, false), (129957888, false), (130154496, false), (130351104, true), (130449408, true), (130498560, true), (130547712, true), (130596864, true), (130646016, false), (130744320, false), (130842624, false), (130891776, false)] 130891776 = true := by decide
private theorem h108_c4 : checkCells p108 130891776 [(130940928, false), (130973696, false), (131006464, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_108 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((2662400 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((2768896 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((106496 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((212992 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((192512 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((385024 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h108_hdr h108_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h108_hdr h108_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h108_hdr h108_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h108_hdr h108_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h108_hdr h108_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h108_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (hc4)))))

private def p122 : LeafParams :=
  ⟨240123904, 2768896, 2875392, 212992, 425984, 0, 192512, 282480, 649698, 245, [(112721920, 119275520, 172023), (119275520, 124518400, 293647), (124518400, 127795200, 480388), (127795200, 129761280, 529323), (129761280, 130547712, 748563), (130547712, 130940928, 5697240), (130940928, 131072000, 5697240)]⟩
private theorem h122_hdr : checkLeafHeader p122 = true := by decide
private theorem h122_c0 : checkCells p122 (-131072000) [((-126889472), true), ((-122706944), false), ((-114341888), false), ((-97611776), false), ((-64151552), false), (2768896, false), (2875392, false), (57798656, false), (85260288, false), (98991104, false), (105856512, false), (109289216, false)] 109289216 = true := by decide
private theorem h122_c1 : checkCells p122 109289216 [(111005568, false), (111434656, false), (111863744, false), (112292832, false), (112507376, false), (112721920, false), (115998720, false), (116817920, false), (117637120, false), (118456320, true), (118865920, true), (119070720, false)] 119070720 = true := by decide
private theorem h122_c2 : checkCells p122 119070720 [(119275520, true), (119930880, false), (120586240, false), (121896960, false), (122552320, false), (122880000, false), (123207680, true), (123535360, true), (123863040, true), (124190720, true), (124272640, false), (124354560, true)] 124354560 = true := by decide
private theorem h122_c3 : checkCells p122 124354560 [(124518400, false), (124928000, false), (125337600, false), (126156800, false), (126976000, false), (127385600, false), (127590400, false), (127692800, true), (127795200, true), (127856640, true), (127918080, false), (128040960, false)] 128040960 = true := by decide
private theorem h122_c4 : checkCells p122 128040960 [(128286720, true), (128532480, true), (128778240, true), (129269760, true), (129515520, false), (129761280, false), (130154496, false), (130351104, false), (130375680, true), (130400256, false), (130449408, false), (130547712, false)] 130547712 = true := by decide
private theorem h122_c5 : checkCells p122 130547712 [(130940928, false), (131006464, false), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_122 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((2768896 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((2875392 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((212992 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((425984 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((192512 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h122_hdr h122_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h122_hdr h122_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h122_hdr h122_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h122_hdr h122_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h122_hdr h122_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h122_hdr h122_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h122_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p163 : LeafParams :=
  ⟨240123904, 3154944, 3168256, 0, 106496, 48128, 96256, 343917, 566240, 12314, [(104857600, 112721920, 155487), (112721920, 119275520, 256298), (119275520, 124518400, 386281), (124518400, 127795200, 544344), (127795200, 129761280, 842739), (129761280, 130547712, 1274208), (130547712, 130940928, 1509539), (130940928, 131072000, 1509539)]⟩
private theorem h163_hdr : checkLeafHeader p163 = true := by decide
private theorem h163_c0 : checkCells p163 (-131072000) [((-126877408), false), ((-122682816), false), ((-114293632), false), ((-97515264), false), ((-63958528), false), (3154944, false), (3168256, false), (54012928, false), (79435264, false), (92146432, false), (98502016, false), (101679808, false)] 101679808 = true := by decide
private theorem h163_c1 : checkCells p163 101679808 [(103268704, false), (104063152, false), (104460376, false), (104857600, false), (108789760, false), (110755840, true), (111738880, true), (112230400, false), (112721920, true), (113541120, false), (114360320, false), (115998720, false)] 115998720 = true := by decide
private theorem h163_c2 : checkCells p163 115998720 [(116817920, false), (117637120, false), (118456320, true), (118865920, false), (119275520, false), (119930880, false), (120586240, false), (121896960, false), (122552320, false), (123207680, false), (123535360, false), (123863040, false)] 123863040 = true := by decide
private theorem h163_c3 : checkCells p163 123863040 [(124190720, false), (124354560, false), (124518400, false), (124928000, false), (125337600, false), (126156800, false), (126566400, false), (126976000, false), (127385600, true), (127590400, false), (127692800, false), (127795200, false)] 127795200 = true := by decide
private theorem h163_c4 : checkCells p163 127795200 [(128040960, false), (128286720, false), (128778240, false), (129269760, false), (129515520, false), (129638400, false), (129699840, false), (129761280, false), (129957888, false), (130154496, false), (130351104, false), (130449408, false)] 130449408 = true := by decide
private theorem h163_c5 : checkCells p163 130449408 [(130498560, false), (130547712, true), (130596864, true), (130646016, false), (130744320, false), (130842624, false), (130940928, false), (131006464, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_163 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3154944 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3168256 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((106496 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((48128 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((96256 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h163_hdr h163_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h163_hdr h163_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h163_hdr h163_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h163_hdr h163_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h163_hdr h163_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h163_hdr h163_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h163_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p183 : LeafParams :=
  ⟨240123904, 3248128, 3261440, 0, 106496, 48128, 96256, 344312, 565873, 12314, [(104857600, 112721920, 155230), (112721920, 119275520, 256075), (119275520, 124518400, 386427), (124518400, 127795200, 544191), (127795200, 129761280, 842657), (129761280, 130547712, 1274120), (130547712, 130940928, 1509448), (130940928, 131072000, 1509448)]⟩
private theorem h183_hdr : checkLeafHeader p183 = true := by decide
private theorem h183_c0 : checkCells p183 (-131072000) [((-126874496), false), ((-122676992), false), ((-114281984), false), ((-97491968), false), ((-63911936), false), (3248128, false), (3261440, false), (54059520, false), (79458560, false), (92158080, false), (98507840, false), (101682720, false)] 101682720 = true := by decide
private theorem h183_c1 : checkCells p183 101682720 [(103270160, false), (104063880, false), (104460740, false), (104857600, false), (108789760, false), (110755840, true), (111738880, true), (112230400, false), (112721920, false), (113541120, false), (114360320, false), (115998720, false)] 115998720 = true := by decide
private theorem h183_c2 : checkCells p183 115998720 [(116817920, false), (117637120, false), (118456320, true), (118865920, false), (119275520, false), (119930880, false), (120586240, false), (121896960, false), (122552320, false), (123207680, false), (123863040, true), (124190720, false)] 124190720 = true := by decide
private theorem h183_c3 : checkCells p183 124190720 [(124354560, false), (124518400, false), (124928000, false), (125337600, false), (126156800, false), (126566400, false), (126976000, false), (127385600, true), (127590400, false), (127692800, false), (127795200, false), (128286720, true)] 128286720 = true := by decide
private theorem h183_c4 : checkCells p183 128286720 [(128778240, false), (129269760, false), (129515520, false), (129638400, false), (129699840, false), (129761280, false), (129957888, false), (130154496, false), (130351104, false), (130449408, false), (130498560, false), (130547712, true)] 130547712 = true := by decide
private theorem h183_c5 : checkCells p183 130547712 [(130596864, false), (130646016, false), (130744320, false), (130842624, false), (130940928, false), (131006464, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_183 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3248128 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3261440 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((106496 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((48128 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((96256 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h183_hdr h183_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h183_hdr h183_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h183_hdr h183_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h183_hdr h183_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h183_hdr h183_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h183_hdr h183_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h183_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p208 : LeafParams :=
  ⟨240123904, 3194880, 3221504, 106496, 212992, 0, 192512, 344665, 564823, 14628, [(104857600, 112721920, 154434), (112721920, 119275520, 253626), (119275520, 124518400, 382896), (124518400, 127795200, 532783), (127795200, 129761280, 832827), (129761280, 130547712, 1188429), (130547712, 130940928, 1419572), (130940928, 131072000, 1419572)]⟩
private theorem h208_hdr : checkLeafHeader p208 = true := by decide
private theorem h208_c0 : checkCells p208 (-131072000) [((-128974080), false), ((-126876160), false), ((-122680320), false), ((-114288640), false), ((-97505280), false), ((-63938560), false), (3194880, false), (3221504, false), (54039552, false), (79448576, false), (92153088, false), (98505344, false)] 98505344 = true := by decide
private theorem h208_c1 : checkCells p208 98505344 [(101681472, false), (102475504, false), (103269536, false), (103666552, true), (104063568, true), (104262076, true), (104460584, false), (104659092, false), (104857600, false), (108789760, false), (109772800, false), (110755840, true)] 110755840 = true := by decide
private theorem h208_c2 : checkCells p208 110755840 [(111247360, true), (111738880, true), (112230400, true), (112476160, true), (112721920, true), (113541120, true), (114360320, false), (115998720, false), (116817920, false), (117637120, true), (118046720, true), (118456320, true)] 118456320 = true := by decide
private theorem h208_c3 : checkCells p208 118456320 [(118865920, true), (119070720, false), (119275520, true), (119930880, true), (120586240, false), (121896960, false), (122552320, false), (123207680, true), (123863040, true), (124190720, true), (124272640, false), (124354560, true)] 124354560 = true := by decide
private theorem h208_c4 : checkCells p208 124354560 [(124518400, true), (124723200, false), (124928000, false), (125337600, false), (126156800, false), (126566400, false), (126976000, false), (127385600, true), (127590400, false), (127692800, true), (127795200, false), (128040960, false)] 128040960 = true := by decide
private theorem h208_c5 : checkCells p208 128040960 [(128286720, false), (128778240, false), (129269760, false), (129515520, false), (129638400, true), (129699840, true), (129761280, true), (129957888, true), (130154496, false), (130351104, false), (130400256, true), (130449408, true)] 130449408 = true := by decide
private theorem h208_c6 : checkCells p208 130449408 [(130461696, true), (130473984, true), (130486272, true), (130492416, true), (130498560, true), (130510848, true), (130523136, true), (130535424, true), (130547712, true), (130560000, true), (130572288, true), (130596864, true)] 130596864 = true := by decide
private theorem h208_c7 : checkCells p208 130596864 [(130646016, true), (130695168, true), (130744320, true), (130793472, true), (130818048, true), (130842624, true), (130867200, true), (130891776, true), (130916352, false), (130940928, false), (130957312, false), (130973696, false)] 130973696 = true := by decide
private theorem h208_c8 : checkCells p208 130973696 [(131006464, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_208 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3194880 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3221504 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((106496 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((212992 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((192512 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h208_hdr h208_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h208_hdr h208_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h208_hdr h208_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h208_hdr h208_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h208_hdr h208_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h208_hdr h208_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc6 := checkCells_cons_sound h208_hdr h208_c6 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc7 := checkCells_cons_sound h208_hdr h208_c7 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc8 := checkCells_cons_sound h208_hdr h208_c8 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h208_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (intervalNeg_trans hc5 (intervalNeg_trans hc6 (intervalNeg_trans hc7 (hc8)))))))))

private def p212 : LeafParams :=
  ⟨240123904, 3301376, 3354624, 106496, 212992, 0, 192512, 345219, 564267, 14630, [(104857600, 112721920, 154354), (112721920, 119275520, 253623), (119275520, 124518400, 382926), (124518400, 127795200, 532837), (127795200, 129761280, 832917), (129761280, 130547712, 1188561), (130547712, 130940928, 1419729), (130940928, 131072000, 1419729)]⟩
private theorem h212_hdr : checkLeafHeader p212 = true := by decide
private theorem h212_c0 : checkCells p212 (-131072000) [((-126872832), true), ((-122673664), false), ((-114275328), false), ((-97478656), false), ((-63885312), false), (3301376, false), (3354624, false), (54106112, false), (79481856, false), (92169728, false), (98513664, false), (101685632, false)] 101685632 = true := by decide
private theorem h212_c1 : checkCells p212 101685632 [(103271616, true), (103668112, true), (104064608, true), (104461104, true), (104659352, false), (104857600, false), (108789760, false), (109772800, false), (110755840, true), (111247360, true), (111738880, true), (112230400, true)] 112230400 = true := by decide
private theorem h212_c2 : checkCells p212 112230400 [(112476160, true), (112721920, true), (113541120, true), (114360320, false), (115998720, false), (116817920, false), (117637120, true), (118046720, true), (118456320, true), (118865920, true), (119070720, false), (119275520, true)] 119275520 = true := by decide
private theorem h212_c3 : checkCells p212 119275520 [(119930880, true), (120586240, false), (121896960, false), (122552320, false), (123207680, true), (123863040, true), (124190720, true), (124272640, false), (124354560, true), (124518400, true), (124928000, true), (125337600, false)] 125337600 = true := by decide
private theorem h212_c4 : checkCells p212 125337600 [(126156800, false), (126566400, false), (126976000, false), (127385600, true), (127590400, false), (127692800, true), (127795200, false), (128040960, false), (128286720, false), (128778240, false), (129269760, false), (129515520, false)] 129515520 = true := by decide
private theorem h212_c5 : checkCells p212 129515520 [(129638400, true), (129699840, true), (129761280, true), (129957888, true), (130154496, false), (130351104, false), (130400256, true), (130449408, true), (130473984, true), (130486272, true), (130498560, true), (130510848, true)] 130510848 = true := by decide
private theorem h212_c6 : checkCells p212 130510848 [(130523136, true), (130535424, true), (130547712, true), (130572288, true), (130596864, true), (130646016, true), (130695168, true), (130744320, true), (130793472, true), (130842624, true), (130867200, true), (130891776, true)] 130891776 = true := by decide
private theorem h212_c7 : checkCells p212 130891776 [(130916352, false), (130940928, false), (130957312, false), (130973696, false), (131006464, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_212 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3301376 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3354624 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((106496 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((212992 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((192512 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h212_hdr h212_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h212_hdr h212_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h212_hdr h212_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h212_hdr h212_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h212_hdr h212_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h212_hdr h212_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc6 := checkCells_cons_sound h212_hdr h212_c6 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc7 := checkCells_cons_sound h212_hdr h212_c7 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h212_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (intervalNeg_trans hc5 (intervalNeg_trans hc6 (hc7))))))))

private def p222 : LeafParams :=
  ⟨240123904, 2981888, 3088384, 0, 212992, 385024, 481280, 343803, 564602, 17795, [(104857600, 112721920, 152232), (112721920, 119275520, 253237), (119275520, 124518400, 373196), (124518400, 127795200, 542161), (127795200, 129761280, 848665), (129761280, 130547712, 1079174), (130547712, 130940928, 1079174), (130940928, 131072000, 1079174)]⟩
private theorem h222_hdr : checkLeafHeader p222 = true := by decide
private theorem h222_c0 : checkCells p222 (-131072000) [((-126882816), true), ((-122693632), false), ((-114315264), false), ((-97558528), false), ((-64045056), false), (2981888, false), (3088384, false), (53972992, false), (79415296, false), (92136448, false), (98497024, false), (101677312, false)] 101677312 = true := by decide
private theorem h222_c1 : checkCells p222 101677312 [(103267456, false), (104062528, false), (104261296, false), (104460064, true), (104857600, true), (108789760, false), (110755840, false), (111738880, false), (112230400, false), (112721920, true), (113541120, false), (114360320, false)] 114360320 = true := by decide
private theorem h222_c2 : checkCells p222 114360320 [(115998720, false), (117637120, true), (118456320, false), (118661120, false), (118865920, true), (119275520, true), (119930880, false), (120586240, false), (121896960, false), (123207680, false), (123863040, false), (124026880, false)] 124026880 = true := by decide
private theorem h222_c3 : checkCells p222 124026880 [(124190720, true), (124518400, true), (124928000, false), (125337600, false), (126156800, false), (126976000, false), (127180800, false), (127385600, true), (127590400, true), (127795200, false), (128286720, false), (128778240, false)] 128778240 = true := by decide
private theorem h222_c4 : checkCells p222 128778240 [(129269760, false), (129515520, true), (129638400, true), (129699840, true), (129761280, true), (129859584, true), (129957888, false), (130154496, false), (130351104, true), (130449408, false), (130498560, false), (130547712, true)] 130547712 = true := by decide
private theorem h222_c5 : checkCells p222 130547712 [(130572288, false), (130596864, false), (130646016, false), (130744320, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_222 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((2981888 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3088384 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((212992 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((385024 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((481280 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h222_hdr h222_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h222_hdr h222_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h222_hdr h222_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h222_hdr h222_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h222_hdr h222_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h222_hdr h222_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h222_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p309 : LeafParams :=
  ⟨240123904, 851968, 1703936, 851968, 1703936, 3080192, 4620288, 289654, 623128, 44146, [(112721920, 119275520, 208383), (119275520, 124518400, 323745), (124518400, 127795200, 394056), (127795200, 129761280, 394056), (129761280, 130547712, 394056), (130547712, 130940928, 394056), (130940928, 131072000, 394056)]⟩
private theorem h309_hdr : checkLeafHeader p309 = true := by decide
private theorem h309_c0 : checkCells p309 (-131072000) [((-122826752), true), ((-114581504), false), ((-98091008), false), ((-65110016), false), (851968, false), (1703936, false), (57212928, false), (84967424, false), (98844672, false), (105783296, false), (109252608, true), (112721920, true)] 112721920 = true := by decide
private theorem h309_c1 : checkCells p309 112721920 [(114360320, false), (115998720, true), (119275520, true), (119603200, false), (119930880, true), (120586240, true), (121896960, true), (123207680, true), (124518400, true), (125337600, true), (126156800, true), (126976000, true)] 126976000 = true := by decide
private theorem h309_c2 : checkCells p309 126976000 [(127795200, true), (128286720, true), (128778240, true), (129269760, true), (129761280, true), (130154496, false), (130547712, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_309 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((851968 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((1703936 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((851968 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((1703936 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((3080192 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((4620288 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h309_hdr h309_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h309_hdr h309_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h309_hdr h309_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h309_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (hc2)))

private def p314 : LeafParams :=
  ⟨240123904, 1703936, 2555904, 0, 851968, 3080192, 4620288, 328869, 571830, 41760, [(104857600, 112721920, 101162), (112721920, 119275520, 267363), (119275520, 124518400, 383275), (124518400, 127795200, 455462), (127795200, 129761280, 455462), (129761280, 130547712, 455462), (130547712, 130940928, 455462), (130940928, 131072000, 455462)]⟩
private theorem h314_hdr : checkLeafHeader p314 = true := by decide
private theorem h314_c0 : checkCells p314 (-131072000) [((-126922752), true), ((-122773504), false), ((-114475008), false), ((-97878016), false), ((-64684032), false), (1703936, false), (2555904, false), (53706752, false), (79282176, false), (92069888, false), (104857600, false), (106823680, false)] 106823680 = true := by decide
private theorem h314_c1 : checkCells p314 106823680 [(107806720, false), (108789760, true), (109772800, true), (110755840, true), (111738880, true), (112721920, true), (114360320, false), (114565120, false), (114769920, true), (115179520, true), (115998720, true), (117637120, true)] 117637120 = true := by decide
private theorem h314_c2 : checkCells p314 117637120 [(119275520, true), (119603200, false), (119767040, false), (119930880, true), (120586240, true), (121896960, true), (122552320, true), (123207680, true), (123863040, true), (124190720, true), (124354560, true), (124518400, true)] 124518400 = true := by decide
private theorem h314_c3 : checkCells p314 124518400 [(124723200, true), (124928000, true), (125337600, true), (126156800, true), (126566400, true), (126976000, true), (127180800, true), (127385600, true), (127590400, true), (127692800, true), (127795200, true), (127856640, true)] 127856640 = true := by decide
private theorem h314_c4 : checkCells p314 127856640 [(127918080, true), (128040960, true), (128286720, true), (128532480, true), (128778240, true), (129269760, true), (129761280, false), (130547712, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_314 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((1703936 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((2555904 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((851968 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((3080192 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((4620288 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h314_hdr h314_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h314_hdr h314_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h314_hdr h314_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h314_hdr h314_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h314_hdr h314_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h314_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (hc4)))))

private def p348 : LeafParams :=
  ⟨240123904, 3487744, 3501056, 0, 106496, 48128, 96256, 346168, 563777, 12340, [(104857600, 112721920, 156123), (112721920, 119275520, 260539), (119275520, 124518400, 379756), (124518400, 127795200, 554738), (127795200, 129761280, 816291), (129761280, 130547712, 1360254), (130547712, 130940928, 1463822), (130940928, 131072000, 1463822)]⟩
private theorem h348_hdr : checkLeafHeader p348 = true := by decide
private theorem h348_c0 : checkCells p348 (-131072000) [((-126867008), false), ((-122662016), false), ((-114252032), false), ((-97432064), false), ((-63792128), false), (3487744, false), (3501056, false), (54179328, false), (79518464, false), (92188032, false), (98522816, false), (101690208, false)] 101690208 = true := by decide
private theorem h348_c1 : checkCells p348 101690208 [(103273904, true), (103669828, false), (104065752, false), (104461676, true), (104857600, true), (108789760, false), (110755840, false), (111738880, false), (112230400, false), (112721920, false), (114360320, true), (115998720, false)] 115998720 = true := by decide
private theorem h348_c2 : checkCells p348 115998720 [(116817920, false), (117637120, false), (118456320, true), (118865920, false), (119275520, false), (119930880, false), (120586240, false), (121896960, false), (122552320, false), (122880000, false), (123207680, true), (123371520, true)] 123371520 = true := by decide
private theorem h348_c3 : checkCells p348 123371520 [(123535360, true), (123699200, true), (123781120, true), (123863040, true), (124026880, true), (124190720, true), (124354560, false), (124518400, true), (124928000, false), (125337600, false), (126156800, false), (126566400, false)] 126566400 = true := by decide
private theorem h348_c4 : checkCells p348 126566400 [(126976000, false), (127385600, false), (127590400, false), (127692800, false), (127795200, false), (128040960, false), (128286720, false), (128778240, false), (129269760, false), (129515520, false), (129638400, false), (129761280, true)] 129761280 = true := by decide
private theorem h348_c5 : checkCells p348 129761280 [(129957888, false), (130154496, false), (130351104, false), (130449408, false), (130547712, false), (130646016, false), (130744320, false), (130842624, false), (130940928, false), (131006464, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_348 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3487744 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3501056 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((106496 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((48128 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((96256 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h348_hdr h348_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h348_hdr h348_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h348_hdr h348_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h348_hdr h348_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h348_hdr h348_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h348_hdr h348_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h348_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p358 : LeafParams :=
  ⟨240123904, 3407872, 3514368, 106496, 212992, 192512, 385024, 346207, 562476, 14943, [(104857600, 112721920, 154068), (112721920, 119275520, 253310), (119275520, 124518400, 378324), (124518400, 127795200, 536393), (127795200, 129761280, 844790), (129761280, 130547712, 1237614), (130547712, 130940928, 1456277), (130940928, 131072000, 1456277)]⟩
private theorem h358_hdr : checkLeafHeader p358 = true := by decide
private theorem h358_c0 : checkCells p358 (-131072000) [((-126869504), true), ((-122667008), false), ((-114262016), false), ((-97452032), false), ((-63832064), false), (3407872, false), (3514368, false), (54185984, false), (79521792, false), (92189696, false), (98523648, false), (101690624, false)] 101690624 = true := by decide
private theorem h358_c1 : checkCells p358 101690624 [(103274112, false), (104065856, false), (104461728, false), (104857600, true), (108789760, false), (110755840, false), (111738880, false), (112230400, false), (112721920, true), (113541120, false), (114360320, false), (115998720, false)] 115998720 = true := by decide
private theorem h358_c2 : checkCells p358 115998720 [(117637120, true), (118456320, false), (118865920, false), (119275520, true), (119930880, false), (120586240, false), (121896960, false), (123207680, false), (123863040, false), (124190720, true), (124518400, true), (124928000, false)] 124928000 = true := by decide
private theorem h358_c3 : checkCells p358 124928000 [(125337600, false), (126156800, false), (126976000, false), (127385600, false), (127590400, true), (127795200, false), (128286720, false), (128778240, false), (129269760, false), (129515520, true), (129638400, true), (129761280, false)] 129761280 = true := by decide
private theorem h358_c4 : checkCells p358 129761280 [(129957888, false), (130154496, false), (130351104, true), (130449408, true), (130498560, true), (130547712, true), (130596864, true), (130646016, false), (130744320, false), (130842624, true), (130891776, false), (130940928, false)] 130940928 = true := by decide
private theorem h358_c5 : checkCells p358 130940928 [(130973696, false), (131006464, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_358 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3407872 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3514368 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((106496 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((212992 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((192512 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((385024 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h358_hdr h358_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h358_hdr h358_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h358_hdr h358_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h358_hdr h358_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h358_hdr h358_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h358_hdr h358_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h358_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p376 : LeafParams :=
  ⟨240123904, 3620864, 3833856, 0, 212992, 577536, 770048, 347904, 559334, 18165, [(104857600, 112721920, 152034), (112721920, 119275520, 252875), (119275520, 124518400, 369475), (124518400, 127795200, 556678), (127795200, 129761280, 864517), (129761280, 130547712, 1116764), (130547712, 130940928, 1116764), (130940928, 131072000, 1116764)]⟩
private theorem h376_hdr : checkLeafHeader p376 = true := by decide
private theorem h376_c0 : checkCells p376 (-131072000) [((-126862848), true), ((-122653696), false), ((-114235392), false), ((-97398784), false), ((-63725568), false), (3620864, false), (3833856, false), (54345728, false), (79601664, false), (92229632, false), (98543616, false), (101700608, false)] 101700608 = true := by decide
private theorem h376_c1 : checkCells p376 101700608 [(103279104, false), (104857600, true), (108789760, false), (110755840, false), (111738880, false), (112230400, true), (112721920, false), (114360320, true), (115998720, false), (117637120, false), (118456320, false), (118865920, true)] 118865920 = true := by decide
private theorem h376_c2 : checkCells p376 118865920 [(119275520, false), (120586240, true), (121896960, false), (123207680, false), (123535360, false), (123863040, true), (124190720, false), (124518400, false), (125337600, false), (126156800, false), (126976000, false), (127385600, true)] 127385600 = true := by decide
private theorem h376_c3 : checkCells p376 127385600 [(127795200, true), (128286720, false), (128778240, false), (129024000, false), (129269760, true), (129392640, true), (129515520, true), (129576960, true), (129607680, true), (129638400, true), (129699840, true), (129761280, true)] 129761280 = true := by decide
private theorem h376_c4 : checkCells p376 129761280 [(129859584, true), (129957888, false), (130154496, false), (130351104, true), (130449408, false), (130547712, true), (130596864, false), (130646016, false), (130744320, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_376 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3620864 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3833856 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((212992 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((577536 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((770048 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h376_hdr h376_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h376_hdr h376_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h376_hdr h376_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h376_hdr h376_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h376_hdr h376_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h376_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (hc4)))))

private def p396 : LeafParams :=
  ⟨240123904, 4046848, 4259840, 0, 212992, 192512, 385024, 349886, 558599, 17730, [(104857600, 112721920, 153513), (112721920, 119275520, 253492), (119275520, 124518400, 376504), (124518400, 127795200, 539198), (127795200, 129761280, 841627), (129761280, 130547712, 1073525), (130547712, 130940928, 1073525), (130940928, 131072000, 1073525)]⟩
private theorem h396_hdr : checkLeafHeader p396 = true := by decide
private theorem h396_c0 : checkCells p396 (-131072000) [((-128960768), true), ((-126849536), false), ((-122627072), false), ((-114182144), false), ((-97292288), false), ((-63512576), false), (4046848, false), (4259840, false), (54558720, false), (79708160, false), (92282880, false), (98570240, false)] 98570240 = true := by decide
private theorem h396_c1 : checkCells p396 98570240 [(101713920, false), (103285760, false), (104071680, false), (104464640, false), (104857600, true), (108789760, false), (110755840, true), (111738880, true), (112230400, true), (112476160, true), (112721920, true), (113541120, true)] 113541120 = true := by decide
private theorem h396_c2 : checkCells p396 113541120 [(114360320, false), (115998720, false), (116817920, false), (117637120, true), (118456320, true), (118865920, false), (119070720, true), (119275520, true), (119930880, true), (120586240, false), (121896960, false), (123207680, true)] 123207680 = true := by decide
private theorem h396_c3 : checkCells p396 123207680 [(123863040, false), (124026880, false), (124190720, true), (124354560, true), (124518400, true), (124928000, true), (125337600, false), (126156800, false), (126976000, false), (127385600, false), (127488000, true), (127590400, true)] 127590400 = true := by decide
private theorem h396_c4 : checkCells p396 127590400 [(127795200, true), (128286720, false), (128778240, false), (129269760, false), (129515520, true), (129638400, true), (129699840, true), (129761280, true), (129859584, true), (129957888, false), (130154496, true), (130351104, true)] 130351104 = true := by decide
private theorem h396_c5 : checkCells p396 130351104 [(130400256, true), (130449408, true), (130498560, true), (130523136, true), (130547712, true), (130560000, true), (130572288, true), (130596864, true), (130621440, false), (130646016, false), (130744320, false), (130842624, false)] 130842624 = true := by decide
private theorem h396_c6 : checkCells p396 130842624 [(130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_396 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((4046848 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((4259840 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((212992 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((192512 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((385024 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h396_hdr h396_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h396_hdr h396_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h396_hdr h396_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h396_hdr h396_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h396_hdr h396_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h396_hdr h396_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc6 := checkCells_cons_sound h396_hdr h396_c6 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h396_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (intervalNeg_trans hc5 (hc6)))))))

private def p423 : LeafParams :=
  ⟨240123904, 3833856, 4259840, 851968, 1277952, 385024, 770048, 351205, 552342, 1023, [(104857600, 112721920, 145474), (112721920, 119275520, 246418), (119275520, 124518400, 279970), (124518400, 127795200, 279970), (127795200, 129761280, 916559), (129761280, 130547712, 4243450), (130547712, 130940928, 4243450), (130940928, 131072000, 4243450)]⟩
private theorem h423_hdr : checkLeafHeader p423 = true := by decide
private theorem h423_c0 : checkCells p423 (-131072000) [((-126856192), true), ((-122640384), false), ((-114208768), false), ((-97345536), false), ((-63619072), false), (3833856, false), (4259840, false), (54558720, false), (79708160, false), (92282880, false), (98570240, false), (101713920, false)] 101713920 = true := by decide
private theorem h423_c1 : checkCells p423 101713920 [(103285760, false), (104857600, true), (108789760, false), (110755840, false), (111738880, false), (112721920, true), (114360320, false), (115998720, false), (117637120, false), (118456320, false), (118865920, true), (119275520, true)] 119275520 = true := by decide
private theorem h423_c2 : checkCells p423 119275520 [(119603200, true), (119930880, false), (120586240, true), (121896960, true), (123207680, true), (124518400, true), (126156800, true), (126976000, false), (127795200, false), (128778240, false), (128901120, false), (128962560, false)] 128962560 = true := by decide
private theorem h423_c3 : checkCells p423 128962560 [(128977920, false), (128993280, true), (129024000, true), (129269760, false), (129761280, false), (130547712, false), (130940928, false), (131006464, false), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_423 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3833856 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((4259840 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((851968 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((1277952 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((385024 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((770048 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h423_hdr h423_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h423_hdr h423_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h423_hdr h423_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h423_hdr h423_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h423_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (hc3))))

private def p433 : LeafParams :=
  ⟨240123904, 4472832, 4526080, 0, 212992, 0, 192512, 351762, 557363, 10621, [(104857600, 112721920, 153319), (112721920, 119275520, 258650), (119275520, 124518400, 367313), (124518400, 127795200, 565507), (127795200, 129761280, 691981), (129761280, 130547712, 997980), (130547712, 130940928, 3231049), (130940928, 131072000, 3231049)]⟩
private theorem h433_hdr : checkLeafHeader p433 = true := by decide
private theorem h433_c0 : checkCells p433 (-131072000) [((-126836224), true), ((-122600448), false), ((-114128896), false), ((-97185792), false), ((-63299584), false), (4472832, false), (4526080, false), (54691840, false), (79774720, false), (92316160, false), (98586880, false), (101722240, false)] 101722240 = true := by decide
private theorem h433_c1 : checkCells p433 101722240 [(103289920, true), (103681840, true), (104073760, true), (104465680, true), (104661640, false), (104857600, false), (108789760, false), (109772800, false), (110755840, true), (111738880, true), (112230400, true), (112476160, false)] 112476160 = true := by decide
private theorem h433_c2 : checkCells p433 112476160 [(112721920, true), (113541120, false), (114360320, false), (115998720, false), (116817920, false), (117637120, true), (118046720, true), (118456320, true), (118865920, true), (119070720, true), (119275520, true), (119603200, true)] 119603200 = true := by decide
private theorem h433_c3 : checkCells p433 119603200 [(119930880, false), (120586240, false), (121896960, true), (122552320, true), (122880000, true), (123207680, true), (123371520, true), (123535360, true), (123699200, true), (123863040, true), (124190720, true), (124272640, false)] 124272640 = true := by decide
private theorem h433_c4 : checkCells p433 124272640 [(124354560, true), (124518400, true), (124928000, true), (125337600, false), (126156800, false), (126976000, false), (127385600, false), (127590400, false), (127692800, true), (127795200, true), (127918080, true), (128040960, false)] 128040960 = true := by decide
private theorem h433_c5 : checkCells p433 128040960 [(128286720, false), (128532480, true), (128778240, true), (129024000, true), (129269760, true), (129515520, true), (129546240, false), (129576960, true), (129638400, true), (129761280, true), (129957888, false), (130154496, false)] 130154496 = true := by decide
private theorem h433_c6 : checkCells p433 130154496 [(130351104, false), (130400256, true), (130449408, false), (130547712, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_433 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((4472832 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((4526080 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((212992 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((192512 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h433_hdr h433_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h433_hdr h433_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h433_hdr h433_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h433_hdr h433_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h433_hdr h433_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h433_hdr h433_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc6 := checkCells_cons_sound h433_hdr h433_c6 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h433_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (intervalNeg_trans hc5 (hc6)))))))

private def p458 : LeafParams :=
  ⟨240123904, 4765696, 4792320, 0, 212992, 0, 96256, 352226, 557744, 102, [(104857600, 112721920, 153811), (112721920, 119275520, 259817), (119275520, 124518400, 378740), (124518400, 127795200, 552023), (127795200, 129761280, 799816), (129761280, 130547712, 800377), (130547712, 130940928, 3284442), (130940928, 131072000, 12105055)]⟩
private theorem h458_hdr : checkLeafHeader p458 = true := by decide
private theorem h458_c0 : checkCells p458 (-131072000) [((-122582144), false), ((-114092288), false), ((-97112576), false), ((-63153152), false), (4765696, false), (4792320, false), (54824960, false), (79841280, false), (92349440, false), (98603520, false), (101730560, false), (103294080, false)] 103294080 = true := by decide
private theorem h458_c1 : checkCells p458 103294080 [(104857600, false), (108789760, false), (110755840, false), (111738880, false), (112721920, false), (114360320, false), (115998720, false), (117637120, false), (118456320, false), (119275520, true), (119930880, false), (120586240, false)] 120586240 = true := by decide
private theorem h458_c2 : checkCells p458 120586240 [(121896960, false), (122552320, false), (123207680, false), (123863040, true), (124190720, false), (124518400, true), (124928000, false), (125337600, false), (126156800, false), (126976000, false), (127385600, false), (127590400, false)] 127590400 = true := by decide
private theorem h458_c3 : checkCells p458 127590400 [(127795200, false), (128286720, true), (128778240, false), (129269760, false), (129515520, false), (129638400, false), (129761280, false), (129957888, true), (130154496, false), (130351104, false), (130547712, false), (130744320, false)] 130744320 = true := by decide
private theorem h458_c4 : checkCells p458 130744320 [(130940928, false), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_458 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((4765696 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((4792320 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((212992 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((96256 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h458_hdr h458_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h458_hdr h458_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h458_hdr h458_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h458_hdr h458_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h458_hdr h458_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h458_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (hc4)))))

private def p465 : LeafParams :=
  ⟨240123904, 4845568, 4872192, 0, 212992, 96256, 192512, 357205, 550148, 10654, [(104857600, 112721920, 175296), (112721920, 119275520, 257865), (119275520, 124518400, 370249), (124518400, 127795200, 569977), (127795200, 129761280, 696198), (129761280, 130547712, 1004443), (130547712, 130940928, 3263322), (130940928, 131072000, 3263322)]⟩
private theorem h465_hdr : checkLeafHeader p465 = true := by decide
private theorem h465_c0 : checkCells p465 (-131072000) [((-122577152), false), ((-114082304), false), ((-97092608), false), ((-63113216), false), (4845568, false), (4872192, false), (54864896, false), (79861248, false), (92359424, false), (98608512, false), (101733056, false), (103295328, false)] 103295328 = true := by decide
private theorem h465_c1 : checkCells p465 103295328 [(104076464, false), (104857600, false), (108789760, false), (110755840, false), (112721920, false), (114360320, false), (115998720, false), (117637120, true), (118456320, false), (118865920, false), (119275520, true), (119930880, false)] 119930880 = true := by decide
private theorem h465_c2 : checkCells p465 119930880 [(120586240, false), (121896960, false), (122552320, false), (123207680, false), (123863040, false), (124190720, false), (124518400, true), (125337600, true), (126156800, false), (126976000, false), (127385600, false), (127590400, false)] 127590400 = true := by decide
private theorem h465_c3 : checkCells p465 127590400 [(127795200, false), (128040960, false), (128286720, false), (128778240, false), (129269760, false), (129515520, false), (129761280, true), (130154496, false), (130351104, false), (130449408, false), (130547712, false), (130940928, false)] 130940928 = true := by decide
private theorem h465_c4 : checkCells p465 130940928 [(131072000, false)] 131072000 = true := by decide
theorem s2_leaf_465 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((4845568 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((4872192 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((212992 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((96256 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((192512 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h465_hdr h465_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h465_hdr h465_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h465_hdr h465_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h465_hdr h465_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h465_hdr h465_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h465_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (hc4)))))

private def p473 : LeafParams :=
  ⟨240123904, 4925440, 4952064, 0, 212992, 0, 96256, 355159, 553834, 103, [(104857600, 112721920, 165811), (112721920, 119275520, 259580), (119275520, 124518400, 380453), (124518400, 127795200, 554421), (127795200, 129761280, 802583), (129761280, 130547712, 803155), (130547712, 130940928, 3304884), (130940928, 131072000, 12125628)]⟩
private theorem h473_hdr : checkLeafHeader p473 = true := by decide
private theorem h473_c0 : checkCells p473 (-131072000) [((-122572160), false), ((-114072320), false), ((-97072640), false), ((-63073280), false), (4925440, false), (4952064, false), (54904832, false), (79881216, false), (92369408, false), (98613504, false), (101735552, false), (103296576, false)] 103296576 = true := by decide
private theorem h473_c1 : checkCells p473 103296576 [(104857600, false), (108789760, false), (110755840, false), (112721920, false), (114360320, false), (115998720, false), (117637120, false), (118456320, false), (119275520, false), (120586240, true), (121896960, false), (122552320, false)] 122552320 = true := by decide
private theorem h473_c2 : checkCells p473 122552320 [(123207680, false), (123863040, false), (124190720, false), (124518400, false), (124928000, false), (125337600, false), (126156800, false), (126976000, false), (127385600, false), (127590400, false), (127795200, false), (128286720, false)] 128286720 = true := by decide
private theorem h473_c3 : checkCells p473 128286720 [(128778240, false), (129269760, false), (129515520, false), (129761280, true), (129957888, false), (130154496, false), (130351104, false), (130547712, false), (130744320, false), (130940928, false), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_473 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((4925440 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((4952064 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((212992 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((96256 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h473_hdr h473_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h473_hdr h473_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h473_hdr h473_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h473_hdr h473_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h473_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (hc3))))

private def p584 : LeafParams :=
  ⟨240123904, 6815744, 10223616, 3407872, 6815744, 0, 3080192, 403075, 466956, 5787, [(91750400, 104857600, 21584), (104857600, 112721920, 62452), (112721920, 119275520, 62452), (119275520, 124518400, 464902), (124518400, 127795200, 1931157), (127795200, 129761280, 1931157), (129761280, 130547712, 1931157), (130547712, 130940928, 1931157), (130940928, 131072000, 1931157)]⟩
private theorem h584_hdr : checkLeafHeader p584 = true := by decide
private theorem h584_c0 : checkCells p584 (-131072000) [((-113836032), true), ((-96600064), true), ((-62128128), false), ((-27656192), false), (6815744, false), (10223616, false), (50987008, false), (71368704, false), (91750400, false), (98304000, false), (101580800, false), (104857600, true)] 104857600 = true := by decide
private theorem h584_c1 : checkCells p584 104857600 [(108789760, true), (112721920, false), (115998720, false), (119275520, false), (120586240, false), (121241600, false), (121405440, false), (121569280, true), (121896960, true), (124518400, true), (127795200, false), (129761280, false)] 129761280 = true := by decide
private theorem h584_c2 : checkCells p584 129761280 [(130547712, false), (130940928, false), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_584 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((6815744 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((10223616 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((3407872 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((6815744 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((3080192 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h584_hdr h584_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h584_hdr h584_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h584_hdr h584_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h584_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (hc2)))

private def p586 : LeafParams :=
  ⟨240123904, 10223616, 13631488, 0, 1703936, 0, 3080192, 410619, 472228, 54243, [(91750400, 104857600, 37761), (104857600, 112721920, 180128), (112721920, 119275520, 275980), (119275520, 124518400, 364665), (124518400, 127795200, 398819), (127795200, 129761280, 398819), (129761280, 130547712, 398819), (130547712, 130940928, 398819), (130940928, 131072000, 398819)]⟩
private theorem h586_hdr : checkLeafHeader p586 = true := by decide
private theorem h586_c0 : checkCells p586 (-131072000) [((-113410048), true), ((-95748096), true), ((-60424192), false), ((-25100288), false), (10223616, false), (13631488, false), (52690944, false), (72220672, false), (91750400, false), (98304000, false), (101580800, false), (104857600, true)] 104857600 = true := by decide
private theorem h586_c1 : checkCells p586 104857600 [(108789760, true), (110755840, true), (112721920, true), (115998720, true), (117637120, true), (119275520, true), (120586240, true), (121896960, true), (123207680, true), (123863040, true), (124518400, true), (124928000, true)] 124928000 = true := by decide
private theorem h586_c2 : checkCells p586 124928000 [(125337600, true), (126156800, true), (126976000, true), (127385600, true), (127795200, true), (128040960, true), (128286720, true), (128778240, true), (129269760, true), (129761280, true), (130547712, false), (130940928, false)] 130940928 = true := by decide
private theorem h586_c3 : checkCells p586 130940928 [(131072000, false)] 131072000 = true := by decide
theorem s2_leaf_586 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((10223616 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((13631488 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((1703936 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((3080192 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h586_hdr h586_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h586_hdr h586_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h586_hdr h586_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h586_hdr h586_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h586_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (hc3))))

private def p590 : LeafParams :=
  ⟨240123904, 10223616, 13631488, 3407872, 6815744, 3080192, 6160384, 397945, 467592, 91849, [(104857600, 112721920, 161728), (112721920, 119275520, 215798), (119275520, 124518400, 245788), (124518400, 127795200, 245788), (127795200, 129761280, 245788), (129761280, 130547712, 245788), (130547712, 130940928, 245788), (130940928, 131072000, 245788)]⟩
private theorem h590_hdr : checkLeafHeader p590 = true := by decide
private theorem h590_c0 : checkCells p590 (-131072000) [((-95748096), true), ((-60424192), false), ((-25100288), false), (10223616, false), (13631488, false), (59244544, false), (82051072, false), (93454336, false), (104857600, true), (112721920, true), (119275520, true), (124518400, true)] 124518400 = true := by decide
private theorem h590_c1 : checkCells p590 124518400 [(127795200, true), (129761280, false), (130547712, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_590 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((10223616 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((13631488 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((3407872 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((6815744 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((3080192 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((6160384 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h590_hdr h590_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h590_hdr h590_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h590_hdr hbR (intervalNeg_trans hc0 (hc1))

private def p597 : LeafParams :=
  ⟨240123904, 13631488, 17039360, 0, 3407872, 3080192, 6160384, 407572, 470317, 77423, [(104857600, 112721920, 162313), (112721920, 119275520, 233652), (119275520, 124518400, 258511), (124518400, 127795200, 258511), (127795200, 129761280, 258511), (129761280, 130547712, 258511), (130547712, 130940928, 258511), (130940928, 131072000, 258511)]⟩
private theorem h597_hdr : checkLeafHeader p597 = true := by decide
private theorem h597_c0 : checkCells p597 (-131072000) [((-94896128), true), ((-58720256), false), ((-22544384), false), (13631488, false), (17039360, false), (60948480, false), (82903040, false), (93880320, false), (104857600, true), (112721920, true), (119275520, true), (124518400, true)] 124518400 = true := by decide
private theorem h597_c1 : checkCells p597 124518400 [(127795200, true), (129761280, false), (130547712, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_597 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((13631488 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((17039360 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((3407872 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((3080192 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((6160384 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h597_hdr h597_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h597_hdr h597_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h597_hdr hbR (intervalNeg_trans hc0 (hc1))

private def p626 : LeafParams :=
  ⟨240123904, 68157440, 74973184, 34078720, 40894464, 0, 6160384, 452261, 482296, 65442, []⟩
private theorem h626_hdr : checkLeafHeader p626 = true := by decide
private theorem h626_c0 : checkCells p626 (-131072000) [(68157440, false), (74973184, false), (103022592, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_626 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((68157440 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((74973184 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((34078720 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((40894464 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((6160384 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h626_hdr h626_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h626_hdr hbR (hc0)

end Erdos1038.Stage2Cert15
