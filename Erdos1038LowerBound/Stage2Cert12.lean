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
# Stage 2 Pure-Kernel Leaf Certificates — Shard 12

Verifies 27 Stage-2 leaves (1401 adaptive `t`-cells) using pure-kernel `by decide`.
-/

@[expose] public section

open scoped Real
open Polynomial Erdos1038.Canonical Erdos1038.CellEval

namespace Erdos1038.Stage2Cert12

private def p6 : LeafParams :=
  ⟨240123904, 851968, 1277952, 0, 425984, 0, 770048, 212105, 737658, 19495, [(119275520, 124518400, 196125), (124518400, 127795200, 366338), (127795200, 129761280, 549541), (129761280, 130547712, 549541), (130547712, 130940928, 549541), (130940928, 131072000, 549541)]⟩
private theorem h6_hdr : checkLeafHeader p6 = true := by decide
private theorem h6_c0 : checkCells p6 (-131072000) [((-129010688), true), ((-126949376), false), ((-122826752), false), ((-114581504), false), ((-98091008), false), ((-65110016), false), (851968, false), (1277952, false), (60276736, false), (89776128, false), (104525824, false), (111900672, false)] 111900672 = true := by decide
private theorem h6_c1 : checkCells p6 111900672 [(115588096, false), (117431808, false), (118353664, false), (118814592, true), (119275520, true), (121896960, false), (123207680, false), (123535360, false), (123699200, false), (123863040, true), (124190720, true), (124518400, true)] 124518400 = true := by decide
private theorem h6_c2 : checkCells p6 124518400 [(125337600, true), (126156800, false), (126976000, false), (127180800, true), (127385600, true), (127590400, true), (127795200, true), (128286720, true), (128778240, false), (129269760, true), (129515520, true), (129638400, true)] 129638400 = true := by decide
private theorem h6_c3 : checkCells p6 129638400 [(129761280, true), (129810432, true), (129859584, true), (129908736, true), (129957888, true), (130007040, true), (130056192, true), (130080768, true), (130105344, true), (130129920, true), (130154496, true), (130179072, true)] 130179072 = true := by decide
private theorem h6_c4 : checkCells p6 130179072 [(130203648, true), (130252800, true), (130301952, true), (130351104, true), (130400256, true), (130449408, false), (130547712, false), (130744320, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_6 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((851968 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((1277952 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((425984 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((770048 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h6_hdr h6_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h6_hdr h6_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h6_hdr h6_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h6_hdr h6_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h6_hdr h6_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h6_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (hc4)))))

private def p42 : LeafParams :=
  ⟨240123904, 0, 851968, 1703936, 2555904, 1540096, 3080192, 223404, 712155, 41467, [(119275520, 124518400, 198744), (124518400, 127795200, 300509), (127795200, 129761280, 300509), (129761280, 130547712, 300509), (130547712, 130940928, 300509), (130940928, 131072000, 300509)]⟩
private theorem h42_hdr : checkLeafHeader p42 = true := by decide
private theorem h42_c0 : checkCells p42 (-131072000) [((-122880000), true), ((-114688000), false), ((-98304000), false), ((-65536000), false), (0, false), (851968, false), (60063744, false), (89669632, false), (104472576, false), (111874048, false), (115574784, false), (117425152, true)] 117425152 = true := by decide
private theorem h42_c1 : checkCells p42 117425152 [(119275520, true), (120586240, false), (121896960, true), (123207680, true), (123863040, true), (124518400, true), (125337600, true), (126156800, false), (126976000, true), (127795200, true), (128286720, true), (128778240, true)] 128778240 = true := by decide
private theorem h42_c2 : checkCells p42 128778240 [(129269760, true), (129515520, true), (129761280, true), (129957888, true), (130154496, true), (130547712, true), (130744320, true), (130940928, true), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_42 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((851968 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((1703936 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((2555904 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((1540096 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((3080192 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h42_hdr h42_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h42_hdr h42_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h42_hdr h42_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h42_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (hc2)))

private def p46 : LeafParams :=
  ⟨240123904, 851968, 1703936, 2555904, 3407872, 1540096, 3080192, 290330, 620709, 54442, [(112721920, 119275520, 162542), (119275520, 124518400, 260804), (124518400, 127795200, 319192), (127795200, 129761280, 319192), (129761280, 130547712, 319192), (130547712, 130940928, 319192), (130940928, 131072000, 319192)]⟩
private theorem h46_hdr : checkLeafHeader p46 = true := by decide
private theorem h46_c0 : checkCells p46 (-131072000) [((-129010688), true), ((-126949376), false), ((-122826752), false), ((-114581504), false), ((-98091008), false), ((-65110016), false), (851968, false), (1703936, false), (57212928, false), (84967424, false), (98844672, false), (105783296, false)] 105783296 = true := by decide
private theorem h46_c1 : checkCells p46 105783296 [(109252608, false), (110119936, true), (110987264, true), (111854592, true), (112721920, true), (115998720, true), (116817920, true), (117227520, true), (117637120, true), (118456320, true), (119275520, true), (120586240, true)] 120586240 = true := by decide
private theorem h46_c2 : checkCells p46 120586240 [(121241600, false), (121896960, true), (122552320, true), (122880000, true), (123207680, true), (123371520, true), (123535360, true), (123617280, true), (123699200, true), (123781120, true), (123863040, true), (124026880, true)] 124026880 = true := by decide
private theorem h46_c3 : checkCells p46 124026880 [(124190720, true), (124354560, true), (124518400, true), (124723200, true), (124928000, true), (125337600, true), (126156800, true), (126976000, true), (127385600, true), (127590400, true), (127692800, true), (127795200, true)] 127795200 = true := by decide
private theorem h46_c4 : checkCells p46 127795200 [(127856640, true), (127918080, true), (128040960, true), (128163840, true), (128286720, true), (128409600, true), (128532480, true), (128655360, true), (128778240, true), (128901120, true), (129024000, true), (129146880, true)] 129146880 = true := by decide
private theorem h46_c5 : checkCells p46 129146880 [(129269760, true), (129392640, true), (129515520, true), (129638400, true), (129761280, true), (129859584, true), (129957888, true), (130154496, true), (130351104, true), (130547712, true), (130744320, true), (130940928, true)] 130940928 = true := by decide
private theorem h46_c6 : checkCells p46 130940928 [(131072000, true)] 131072000 = true := by decide
theorem s2_leaf_46 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((851968 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((1703936 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((2555904 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((3407872 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((1540096 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((3080192 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h46_hdr h46_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h46_hdr h46_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h46_hdr h46_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h46_hdr h46_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h46_hdr h46_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h46_hdr h46_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc6 := checkCells_cons_sound h46_hdr h46_c6 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h46_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (intervalNeg_trans hc5 (hc6)))))))

private def p58 : LeafParams :=
  ⟨240123904, 2129920, 2236416, 0, 212992, 0, 192512, 278301, 654059, 9247, [(112721920, 119275520, 171469), (119275520, 124518400, 293527), (124518400, 127795200, 483410), (127795200, 129761280, 598984), (129761280, 130547712, 878489), (130547712, 130940928, 2934411), (130940928, 131072000, 2934411)]⟩
private theorem h58_hdr : checkLeafHeader p58 = true := by decide
private theorem h58_c0 : checkCells p58 (-131072000) [((-126909440), true), ((-122746880), false), ((-114421760), false), ((-97771520), false), ((-64471040), false), (2129920, false), (2236416, false), (57479168, false), (85100544, false), (98911232, false), (105816576, false), (109269248, false)] 109269248 = true := by decide
private theorem h58_c1 : checkCells p58 109269248 [(110995584, false), (111858752, true), (112290336, true), (112506128, false), (112721920, true), (115998720, false), (116817920, false), (117637120, true), (118456320, true), (118865920, true), (119070720, false), (119275520, true)] 119275520 = true := by decide
private theorem h58_c2 : checkCells p58 119275520 [(119930880, true), (120586240, false), (121896960, false), (122552320, false), (123207680, true), (123535360, true), (123863040, true), (124190720, true), (124272640, false), (124354560, true), (124518400, true), (124928000, false)] 124928000 = true := by decide
private theorem h58_c3 : checkCells p58 124928000 [(125337600, false), (126156800, false), (126976000, false), (127385600, false), (127590400, false), (127692800, true), (127795200, true), (127918080, true), (128040960, false), (128286720, false), (128778240, true), (129024000, true)] 129024000 = true := by decide
private theorem h58_c4 : checkCells p58 129024000 [(129269760, true), (129515520, true), (129576960, true), (129638400, true), (129761280, false), (130154496, true), (130351104, false), (130400256, true), (130449408, false), (130547712, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_58 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((2129920 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((2236416 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((212992 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((192512 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h58_hdr h58_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h58_hdr h58_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h58_hdr h58_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h58_hdr h58_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h58_hdr h58_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h58_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (hc4)))))

private def p139 : LeafParams :=
  ⟨240123904, 3021824, 3035136, 0, 106496, 0, 48128, 343048, 567517, 50, [(104857600, 112721920, 156130), (112721920, 119275520, 259848), (119275520, 124518400, 384835), (124518400, 127795200, 566593), (127795200, 129761280, 822970), (129761280, 130547712, 1329531), (130547712, 130940928, 1499882), (130940928, 131072000, 12645730)]⟩
private theorem h139_hdr : checkLeafHeader p139 = true := by decide
private theorem h139_c0 : checkCells p139 (-131072000) [((-126881568), false), ((-122691136), false), ((-114310272), false), ((-97548544), false), ((-64025088), false), (3021824, false), (3035136, false), (53946368, false), (79401984, false), (92129792, false), (98493696, false), (101675648, false)] 101675648 = true := by decide
private theorem h139_c1 : checkCells p139 101675648 [(103266624, false), (103664368, false), (104062112, false), (104459856, false), (104857600, false), (108789760, false), (110755840, false), (111738880, false), (112230400, false), (112721920, false), (114360320, false), (115998720, false)] 115998720 = true := by decide
private theorem h139_c2 : checkCells p139 115998720 [(116817920, false), (117637120, false), (118456320, false), (118865920, false), (119275520, false), (119930880, false), (120586240, false), (121896960, false), (122552320, false), (123207680, false), (123535360, false), (123863040, false)] 123863040 = true := by decide
private theorem h139_c3 : checkCells p139 123863040 [(124190720, false), (124518400, true), (124928000, false), (125337600, false), (126156800, false), (126566400, false), (126976000, false), (127385600, true), (127590400, false), (127692800, false), (127795200, false), (128040960, false)] 128040960 = true := by decide
private theorem h139_c4 : checkCells p139 128040960 [(128286720, false), (128778240, false), (129024000, false), (129269760, true), (129392640, true), (129515520, true), (129638400, true), (129699840, false), (129761280, false), (129957888, false), (130154496, false), (130351104, false)] 130351104 = true := by decide
private theorem h139_c5 : checkCells p139 130351104 [(130547712, false), (130744320, false), (130842624, false), (130891776, false), (130916352, true), (130940928, false), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_139 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3021824 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3035136 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((106496 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((48128 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h139_hdr h139_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h139_hdr h139_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h139_hdr h139_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h139_hdr h139_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h139_hdr h139_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h139_hdr h139_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h139_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p142 : LeafParams :=
  ⟨240123904, 3035136, 3048448, 0, 106496, 48128, 96256, 343402, 566722, 12315, [(104857600, 112721920, 155800), (112721920, 119275520, 256597), (119275520, 124518400, 386047), (124518400, 127795200, 544552), (127795200, 129761280, 842841), (129761280, 130547712, 1274313), (130547712, 130940928, 1509647), (130940928, 131072000, 1509647)]⟩
private theorem h142_hdr : checkLeafHeader p142 = true := by decide
private theorem h142_c0 : checkCells p142 (-131072000) [((-126881152), false), ((-122690304), false), ((-114308608), false), ((-97545216), false), ((-64018432), false), (3035136, false), (3048448, false), (53953024, false), (79405312, false), (92131456, false), (98494528, false), (101676064, false)] 101676064 = true := by decide
private theorem h142_c1 : checkCells p142 101676064 [(103266832, false), (103664524, false), (104062216, false), (104459908, false), (104857600, false), (108789760, false), (110755840, true), (111738880, true), (112230400, false), (112721920, true), (113541120, false), (114360320, false)] 114360320 = true := by decide
private theorem h142_c2 : checkCells p142 114360320 [(115998720, false), (116817920, false), (117637120, false), (118456320, true), (118865920, false), (119275520, true), (119930880, false), (120586240, false), (121896960, false), (122552320, false), (123207680, false), (123535360, false)] 123535360 = true := by decide
private theorem h142_c3 : checkCells p142 123535360 [(123863040, false), (124190720, true), (124354560, false), (124518400, false), (124928000, false), (125337600, false), (126156800, false), (126566400, false), (126976000, false), (127385600, true), (127590400, false), (127692800, false)] 127692800 = true := by decide
private theorem h142_c4 : checkCells p142 127692800 [(127795200, false), (128040960, false), (128286720, false), (128778240, false), (129269760, false), (129515520, false), (129638400, false), (129699840, false), (129761280, false), (129957888, false), (130154496, false), (130351104, false)] 130351104 = true := by decide
private theorem h142_c5 : checkCells p142 130351104 [(130449408, false), (130498560, false), (130547712, true), (130572288, false), (130596864, false), (130646016, false), (130744320, false), (130842624, false), (130940928, false), (131006464, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_142 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3035136 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3048448 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((106496 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((48128 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((96256 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h142_hdr h142_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h142_hdr h142_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h142_hdr h142_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h142_hdr h142_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h142_hdr h142_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h142_hdr h142_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h142_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p157 : LeafParams :=
  ⟨240123904, 3115008, 3128320, 0, 106496, 48128, 96256, 343750, 566395, 12315, [(104857600, 112721920, 155601), (112721920, 119275520, 256402), (119275520, 124518400, 386209), (124518400, 127795200, 544418), (127795200, 129761280, 842779), (129761280, 130547712, 1274251), (130547712, 130940928, 1509585), (130940928, 131072000, 1509585)]⟩
private theorem h157_hdr : checkLeafHeader p157 = true := by decide
private theorem h157_c0 : checkCells p157 (-131072000) [((-126878656), false), ((-122685312), false), ((-114298624), false), ((-97525248), false), ((-63978496), false), (3115008, false), (3128320, false), (53992960, false), (79425280, false), (92141440, false), (98499520, false), (101678560, false)] 101678560 = true := by decide
private theorem h157_c1 : checkCells p157 101678560 [(103268080, false), (104062840, true), (104460220, false), (104857600, false), (108789760, false), (110755840, true), (111738880, true), (112230400, false), (112721920, true), (113541120, false), (114360320, false), (115998720, false)] 115998720 = true := by decide
private theorem h157_c2 : checkCells p157 115998720 [(116817920, false), (117637120, false), (118456320, true), (118865920, false), (119275520, false), (119930880, false), (120586240, false), (121896960, false), (122552320, false), (123207680, false), (123535360, false), (123863040, false)] 123863040 = true := by decide
private theorem h157_c3 : checkCells p157 123863040 [(124190720, false), (124354560, false), (124518400, false), (124928000, false), (125337600, false), (126156800, false), (126566400, false), (126976000, false), (127385600, true), (127590400, false), (127692800, false), (127795200, false)] 127795200 = true := by decide
private theorem h157_c4 : checkCells p157 127795200 [(128040960, false), (128286720, false), (128778240, false), (129269760, false), (129515520, false), (129638400, false), (129699840, false), (129761280, false), (129957888, false), (130154496, false), (130351104, false), (130449408, false)] 130449408 = true := by decide
private theorem h157_c5 : checkCells p157 130449408 [(130498560, false), (130547712, true), (130596864, true), (130646016, false), (130744320, false), (130842624, false), (130940928, false), (131006464, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_157 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3115008 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3128320 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((106496 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((48128 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((96256 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h157_hdr h157_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h157_hdr h157_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h157_hdr h157_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h157_hdr h157_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h157_hdr h157_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h157_hdr h157_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h157_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p194 : LeafParams :=
  ⟨240123904, 3314688, 3328000, 0, 106496, 48128, 96256, 344587, 565619, 12313, [(104857600, 112721920, 155031), (112721920, 119275520, 255919), (119275520, 124518400, 386503), (124518400, 127795200, 544085), (127795200, 129761280, 842593), (129761280, 130547712, 1274049), (130547712, 130940928, 1509372), (130940928, 131072000, 1509372)]⟩
private theorem h194_hdr : checkLeafHeader p194 = true := by decide
private theorem h194_c0 : checkCells p194 (-131072000) [((-126872416), false), ((-122672832), false), ((-114273664), false), ((-97475328), false), ((-63878656), false), (3314688, false), (3328000, false), (54092800, false), (79475200, false), (92166400, false), (98512000, false), (101684800, false)] 101684800 = true := by decide
private theorem h194_c1 : checkCells p194 101684800 [(103271200, false), (104064400, false), (104461000, false), (104857600, false), (108789760, false), (110755840, true), (111738880, false), (112230400, false), (112721920, false), (113541120, false), (114360320, false), (115998720, false)] 115998720 = true := by decide
private theorem h194_c2 : checkCells p194 115998720 [(116817920, false), (117637120, false), (118456320, true), (118865920, false), (119275520, false), (119930880, false), (120586240, false), (121896960, false), (122552320, false), (123207680, false), (123863040, true), (124190720, false)] 124190720 = true := by decide
private theorem h194_c3 : checkCells p194 124190720 [(124354560, false), (124518400, false), (124928000, false), (125337600, false), (126156800, false), (126566400, false), (126976000, false), (127385600, false), (127590400, false), (127692800, false), (127795200, false), (128286720, true)] 128286720 = true := by decide
private theorem h194_c4 : checkCells p194 128286720 [(128778240, false), (129269760, false), (129515520, false), (129638400, false), (129761280, true), (129957888, false), (130154496, false), (130351104, false), (130449408, false), (130498560, false), (130547712, true), (130596864, false)] 130596864 = true := by decide
private theorem h194_c5 : checkCells p194 130596864 [(130646016, false), (130744320, false), (130842624, false), (130940928, false), (131006464, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_194 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3314688 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3328000 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((106496 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((48128 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((96256 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h194_hdr h194_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h194_hdr h194_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h194_hdr h194_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h194_hdr h194_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h194_hdr h194_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h194_hdr h194_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h194_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p228 : LeafParams :=
  ⟨240123904, 3194880, 3407872, 0, 212992, 577536, 770048, 345594, 561731, 18128, [(104857600, 112721920, 151793), (112721920, 119275520, 252660), (119275520, 124518400, 368225), (124518400, 127795200, 555573), (127795200, 129761280, 875098), (129761280, 130547712, 1106119), (130547712, 130940928, 1106119), (130940928, 131072000, 1106119)]⟩
private theorem h228_hdr : checkLeafHeader p228 = true := by decide
private theorem h228_c0 : checkCells p228 (-131072000) [((-126876160), true), ((-122680320), false), ((-114288640), false), ((-97505280), false), ((-63938560), false), (3194880, false), (3407872, false), (54132736, false), (79495168, false), (92176384, false), (98516992, false), (101687296, false)] 101687296 = true := by decide
private theorem h228_c1 : checkCells p228 101687296 [(103272448, false), (104065024, false), (104857600, true), (108789760, false), (110755840, false), (111738880, false), (112230400, true), (112721920, true), (114360320, true), (115998720, false), (117637120, false), (118456320, false)] 118456320 = true := by decide
private theorem h228_c2 : checkCells p228 118456320 [(118865920, true), (119275520, true), (119930880, false), (120586240, false), (121896960, false), (123207680, false), (123535360, false), (123863040, true), (124190720, true), (124518400, false), (125337600, false), (126156800, false)] 126156800 = true := by decide
private theorem h228_c3 : checkCells p228 126156800 [(126976000, false), (127180800, true), (127385600, true), (127795200, true), (128286720, false), (128778240, false), (129269760, true), (129515520, true), (129638400, true), (129699840, true), (129761280, true), (129859584, true)] 129859584 = true := by decide
private theorem h228_c4 : checkCells p228 129859584 [(129957888, false), (130154496, false), (130351104, true), (130449408, true), (130498560, false), (130547712, true), (130572288, false), (130596864, false), (130646016, false), (130744320, false), (130842624, false), (130940928, false)] 130940928 = true := by decide
private theorem h228_c5 : checkCells p228 130940928 [(131072000, false)] 131072000 = true := by decide
theorem s2_leaf_228 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3194880 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3407872 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((212992 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((577536 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((770048 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h228_hdr h228_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h228_hdr h228_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h228_hdr h228_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h228_hdr h228_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h228_hdr h228_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h228_hdr h228_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h228_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p265 : LeafParams :=
  ⟨240123904, 2555904, 2981888, 1064960, 1277952, 385024, 770048, 344106, 559671, 1099, [(104857600, 112721920, 144894), (112721920, 119275520, 245503), (119275520, 124518400, 278870), (124518400, 127795200, 278870), (127795200, 129761280, 912748), (129761280, 130547712, 4233745), (130547712, 130940928, 4233745), (130940928, 131072000, 4233745)]⟩
private theorem h265_hdr : checkLeafHeader p265 = true := by decide
private theorem h265_c0 : checkCells p265 (-131072000) [((-126896128), true), ((-122720256), false), ((-114368512), false), ((-97665024), false), ((-64258048), false), (2555904, false), (2981888, false), (53919744, false), (79388672, false), (92123136, false), (98490368, false), (101673984, false)] 101673984 = true := by decide
private theorem h265_c1 : checkCells p265 101673984 [(103265792, false), (104857600, true), (108789760, false), (110755840, false), (111738880, false), (112721920, true), (114360320, false), (115998720, false), (117637120, false), (118456320, false), (118865920, true), (119275520, true)] 119275520 = true := by decide
private theorem h265_c2 : checkCells p265 119275520 [(119603200, true), (119930880, false), (120586240, false), (121896960, true), (123207680, true), (124518400, true), (126156800, true), (126976000, false), (127795200, false), (128778240, false), (128901120, false), (128962560, false)] 128962560 = true := by decide
private theorem h265_c3 : checkCells p265 128962560 [(128977920, false), (128993280, true), (129024000, false), (129269760, false), (129761280, false), (130547712, false), (130940928, false), (131006464, false), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_265 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((2555904 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((2981888 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((1064960 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((1277952 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((385024 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((770048 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h265_hdr h265_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h265_hdr h265_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h265_hdr h265_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h265_hdr h265_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h265_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (hc3))))

private def p311 : LeafParams :=
  ⟨240123904, 0, 851968, 1703936, 3407872, 3080192, 4620288, 259681, 658340, 53734, [(112721920, 119275520, 95723), (119275520, 124518400, 235753), (124518400, 127795200, 280567), (127795200, 129761280, 280567), (129761280, 130547712, 280567), (130547712, 130940928, 280567), (130940928, 131072000, 280567)]⟩
private theorem h311_hdr : checkLeafHeader p311 = true := by decide
private theorem h311_c0 : checkCells p311 (-131072000) [((-122880000), true), ((-114688000), false), ((-98304000), false), ((-65536000), false), (0, false), (851968, false), (56786944, false), (84754432, false), (98738176, false), (112721920, false), (115998720, true), (117637120, true)] 117637120 = true := by decide
private theorem h311_c1 : checkCells p311 117637120 [(119275520, true), (119603200, false), (119930880, true), (120586240, true), (121896960, true), (123207680, true), (124518400, true), (125337600, true), (126156800, true), (126976000, true), (127795200, true), (128040960, true)] 128040960 = true := by decide
private theorem h311_c2 : checkCells p311 128040960 [(128286720, true), (128778240, true), (129269760, true), (129761280, true), (130154496, true), (130547712, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_311 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((851968 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((1703936 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((3407872 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((3080192 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((4620288 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h311_hdr h311_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h311_hdr h311_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h311_hdr h311_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h311_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (hc2)))

private def p316 : LeafParams :=
  ⟨240123904, 2555904, 3407872, 0, 851968, 3080192, 4620288, 357947, 532205, 41523, [(104857600, 112721920, 174612), (112721920, 119275520, 298731), (119275520, 124518400, 428050), (124518400, 127795200, 515805), (127795200, 129761280, 515805), (129761280, 130547712, 515805), (130547712, 130940928, 515805), (130940928, 131072000, 515805)]⟩
private theorem h316_hdr : checkLeafHeader p316 = true := by decide
private theorem h316_c0 : checkCells p316 (-131072000) [((-122720256), true), ((-114368512), false), ((-97665024), false), ((-64258048), false), (2555904, false), (3407872, false), (54132736, false), (79495168, false), (92176384, false), (98516992, false), (101687296, true), (103272448, true)] 103272448 = true := by decide
private theorem h316_c1 : checkCells p316 103272448 [(104857600, true), (106823680, false), (107806720, false), (108789760, true), (110755840, true), (112721920, true), (114360320, false), (115179520, true), (115998720, true), (117637120, true), (119275520, true), (119603200, false)] 119603200 = true := by decide
private theorem h316_c2 : checkCells p316 119603200 [(119930880, true), (120586240, true), (121896960, true), (123207680, true), (123863040, true), (124518400, true), (125337600, true), (126156800, true), (126976000, true), (127385600, true), (127795200, true), (128040960, true)] 128040960 = true := by decide
private theorem h316_c3 : checkCells p316 128040960 [(128286720, true), (128532480, true), (128778240, true), (129024000, true), (129269760, true), (129515520, true), (129761280, false), (130154496, false), (130547712, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_316 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((2555904 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3407872 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((851968 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((3080192 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((4620288 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h316_hdr h316_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h316_hdr h316_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h316_hdr h316_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h316_hdr h316_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h316_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (hc3))))

private def p331 : LeafParams :=
  ⟨240123904, 0, 1703936, 3407872, 5111808, 4620288, 6160384, 346544, 528089, 76298, [(104857600, 112721920, 172656), (112721920, 119275520, 244296), (119275520, 124518400, 294392), (124518400, 127795200, 294392), (127795200, 129761280, 294392), (129761280, 130547712, 294392), (130547712, 130940928, 294392), (130940928, 131072000, 294392)]⟩
private theorem h331_hdr : checkLeafHeader p331 = true := by decide
private theorem h331_c0 : checkCells p331 (-131072000) [((-114688000), true), ((-98304000), false), ((-65536000), false), (0, false), (1703936, false), (53280768, false), (79069184, false), (91963392, false), (98410496, false), (104857600, true), (105840640, false), (106823680, true)] 106823680 = true := by decide
private theorem h331_c1 : checkCells p331 106823680 [(108789760, false), (112721920, false), (115998720, true), (119275520, true), (121896960, true), (124518400, true), (126156800, true), (127795200, true), (128778240, true), (129761280, false), (130547712, false), (130940928, false)] 130940928 = true := by decide
private theorem h331_c2 : checkCells p331 130940928 [(131072000, false)] 131072000 = true := by decide
theorem s2_leaf_331 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((1703936 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((3407872 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((5111808 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((4620288 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((6160384 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h331_hdr h331_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h331_hdr h331_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h331_hdr h331_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h331_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (hc2)))

private def p352 : LeafParams :=
  ⟨240123904, 3407872, 3514368, 106496, 212992, 0, 192512, 345526, 564060, 14624, [(104857600, 112721920, 153594), (112721920, 119275520, 253244), (119275520, 124518400, 382629), (124518400, 127795200, 532544), (127795200, 129761280, 832552), (129761280, 130547712, 1188088), (130547712, 130940928, 1419183), (130940928, 131072000, 1419183)]⟩
private theorem h352_hdr : checkLeafHeader p352 = true := by decide
private theorem h352_c0 : checkCells p352 (-131072000) [((-128970752), true), ((-126869504), false), ((-122667008), false), ((-114262016), false), ((-97452032), false), ((-63832064), false), (3407872, false), (3514368, false), (54185984, false), (79521792, false), (92189696, false), (98523648, false)] 98523648 = true := by decide
private theorem h352_c1 : checkCells p352 98523648 [(101690624, false), (103274112, false), (104065856, true), (104461728, false), (104857600, true), (108789760, false), (109772800, false), (110755840, true), (111247360, true), (111738880, true), (112230400, true), (112476160, true)] 112476160 = true := by decide
private theorem h352_c2 : checkCells p352 112476160 [(112721920, true), (113541120, true), (114360320, false), (115998720, false), (116817920, false), (117637120, true), (118046720, true), (118456320, true), (118865920, true), (119070720, false), (119275520, true), (119930880, true)] 119930880 = true := by decide
private theorem h352_c3 : checkCells p352 119930880 [(120586240, false), (121896960, false), (122552320, false), (123207680, true), (123863040, true), (124190720, true), (124272640, false), (124354560, true), (124518400, true), (124723200, false), (124928000, false), (125337600, false)] 125337600 = true := by decide
private theorem h352_c4 : checkCells p352 125337600 [(126156800, false), (126566400, false), (126976000, false), (127385600, true), (127590400, false), (127692800, true), (127795200, false), (128040960, false), (128286720, false), (128778240, false), (129269760, false), (129515520, false)] 129515520 = true := by decide
private theorem h352_c5 : checkCells p352 129515520 [(129576960, true), (129638400, true), (129699840, true), (129761280, true), (129957888, true), (130154496, false), (130351104, false), (130400256, true), (130449408, true), (130461696, true), (130467840, true), (130473984, true)] 130473984 = true := by decide
private theorem h352_c6 : checkCells p352 130473984 [(130480128, true), (130483200, true), (130486272, true), (130489344, true), (130492416, true), (130498560, true), (130504704, true), (130510848, true), (130523136, true), (130535424, true), (130547712, true), (130560000, true)] 130560000 = true := by decide
private theorem h352_c7 : checkCells p352 130560000 [(130572288, true), (130596864, true), (130646016, true), (130695168, true), (130744320, true), (130793472, true), (130818048, true), (130842624, true), (130867200, true), (130891776, true), (130916352, true), (130940928, true)] 130940928 = true := by decide
private theorem h352_c8 : checkCells p352 130940928 [(130957312, false), (130973696, false), (131006464, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_352 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3407872 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3514368 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((106496 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((212992 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((192512 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h352_hdr h352_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h352_hdr h352_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h352_hdr h352_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h352_hdr h352_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h352_hdr h352_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h352_hdr h352_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc6 := checkCells_cons_sound h352_hdr h352_c6 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc7 := checkCells_cons_sound h352_hdr h352_c7 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc8 := checkCells_cons_sound h352_hdr h352_c8 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h352_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (intervalNeg_trans hc5 (intervalNeg_trans hc6 (intervalNeg_trans hc7 (hc8)))))))))

private def p374 : LeafParams :=
  ⟨240123904, 3407872, 3620864, 212992, 425984, 385024, 770048, 347350, 559300, 21249, [(104857600, 112721920, 151008), (112721920, 119275520, 250793), (119275520, 124518400, 365687), (124518400, 127795200, 539873), (127795200, 129761280, 813412), (129761280, 130547712, 1017539), (130547712, 130940928, 1017539), (130940928, 131072000, 1017539)]⟩
private theorem h374_hdr : checkLeafHeader p374 = true := by decide
private theorem h374_c0 : checkCells p374 (-131072000) [((-128970752), true), ((-126869504), false), ((-122667008), false), ((-114262016), false), ((-97452032), false), ((-63832064), false), (3407872, false), (3620864, false), (54239232, false), (79548416, false), (92203008, false), (98530304, false)] 98530304 = true := by decide
private theorem h374_c1 : checkCells p374 98530304 [(101693952, false), (103275776, false), (104066688, false), (104462144, true), (104857600, true), (108789760, false), (110755840, false), (111738880, false), (111861760, false), (111984640, true), (112230400, true), (112721920, true)] 112721920 = true := by decide
private theorem h374_c2 : checkCells p374 112721920 [(113541120, true), (114360320, false), (115998720, false), (117637120, false), (118456320, false), (118661120, true), (118865920, true), (119275520, true), (119930880, true), (120586240, false), (121896960, false), (123207680, false)] 123207680 = true := by decide
private theorem h374_c3 : checkCells p374 123207680 [(123535360, false), (123699200, false), (123863040, true), (124190720, true), (124518400, true), (125337600, true), (126156800, false), (126976000, false), (127180800, true), (127385600, true), (127590400, true), (127795200, false)] 127795200 = true := by decide
private theorem h374_c4 : checkCells p374 127795200 [(128286720, false), (128778240, false), (129024000, true), (129269760, true), (129392640, true), (129515520, true), (129546240, true), (129576960, true), (129607680, true), (129638400, true), (129669120, true), (129699840, true)] 129699840 = true := by decide
private theorem h374_c5 : checkCells p374 129699840 [(129761280, true), (129810432, true), (129859584, true), (129957888, true), (130154496, true), (130351104, true), (130449408, true), (130498560, true), (130523136, true), (130547712, true), (130560000, true), (130572288, true)] 130572288 = true := by decide
private theorem h374_c6 : checkCells p374 130572288 [(130596864, true), (130621440, true), (130646016, true), (130670592, true), (130695168, true), (130719744, true), (130744320, true), (130768896, true), (130793472, true), (130818048, true), (130842624, true), (130867200, true)] 130867200 = true := by decide
private theorem h374_c7 : checkCells p374 130867200 [(130891776, false), (130940928, false), (131006464, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_374 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3407872 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3620864 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((212992 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((425984 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((385024 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((770048 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h374_hdr h374_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h374_hdr h374_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h374_hdr h374_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h374_hdr h374_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h374_hdr h374_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h374_hdr h374_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc6 := checkCells_cons_sound h374_hdr h374_c6 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc7 := checkCells_cons_sound h374_hdr h374_c7 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h374_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (intervalNeg_trans hc5 (intervalNeg_trans hc6 (hc7))))))))

private def p382 : LeafParams :=
  ⟨240123904, 3620864, 3833856, 425984, 638976, 192512, 385024, 348470, 558597, 506, [(104857600, 112721920, 154453), (112721920, 119275520, 243946), (119275520, 124518400, 375432), (124518400, 127795200, 408197), (127795200, 129761280, 408197), (129761280, 130547712, 3961775), (130547712, 130940928, 3961775), (130940928, 131072000, 3961775)]⟩
private theorem h382_hdr : checkLeafHeader p382 = true := by decide
private theorem h382_c0 : checkCells p382 (-131072000) [((-126862848), true), ((-122653696), false), ((-114235392), false), ((-97398784), false), ((-63725568), false), (3620864, false), (3833856, false), (54345728, false), (79601664, false), (92229632, false), (98543616, false), (101700608, false)] 101700608 = true := by decide
private theorem h382_c1 : checkCells p382 101700608 [(103279104, false), (104068352, false), (104857600, true), (108789760, false), (110755840, false), (111738880, false), (112230400, false), (112721920, false), (113541120, false), (114360320, false), (115998720, false), (117637120, false)] 117637120 = true := by decide
private theorem h382_c2 : checkCells p382 117637120 [(118456320, false), (118865920, false), (119275520, false), (120586240, true), (121896960, false), (123207680, false), (123863040, false), (124190720, false), (124518400, true), (124723200, false), (124928000, false), (125337600, false)] 125337600 = true := by decide
private theorem h382_c3 : checkCells p382 125337600 [(126156800, true), (126976000, false), (127795200, false), (128778240, false), (129269760, false), (129331200, false), (129392640, true), (129515520, false), (129761280, false), (130547712, false), (130940928, false), (131006464, false)] 131006464 = true := by decide
private theorem h382_c4 : checkCells p382 131006464 [(131072000, false)] 131072000 = true := by decide
theorem s2_leaf_382 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3620864 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3833856 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((425984 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((638976 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((192512 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((385024 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h382_hdr h382_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h382_hdr h382_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h382_hdr h382_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h382_hdr h382_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h382_hdr h382_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h382_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (hc4)))))

private def p390 : LeafParams :=
  ⟨240123904, 3833856, 4046848, 106496, 212992, 0, 192512, 348419, 560881, 14650, [(104857600, 112721920, 155135), (112721920, 119275520, 254261), (119275520, 124518400, 383645), (124518400, 127795200, 533705), (127795200, 129761280, 834156), (129761280, 130547712, 1190264), (130547712, 130940928, 1421737), (130940928, 131072000, 1421737)]⟩
private theorem h390_hdr : checkLeafHeader p390 = true := by decide
private theorem h390_c0 : checkCells p390 (-131072000) [((-126856192), true), ((-122640384), false), ((-114208768), false), ((-97345536), false), ((-63619072), false), (3833856, false), (4046848, false), (54452224, false), (79654912, false), (92256256, false), (98556928, false), (101707264, false)] 101707264 = true := by decide
private theorem h390_c1 : checkCells p390 101707264 [(102494848, false), (103282432, false), (103676224, true), (104070016, true), (104463808, true), (104660704, false), (104857600, false), (108789760, false), (109772800, false), (110755840, true), (111247360, true), (111738880, true)] 111738880 = true := by decide
private theorem h390_c2 : checkCells p390 111738880 [(112230400, true), (112476160, false), (112721920, true), (113541120, true), (114360320, false), (115998720, false), (116817920, false), (117637120, true), (118456320, true), (118865920, true), (119070720, false), (119275520, false)] 119275520 = true := by decide
private theorem h390_c3 : checkCells p390 119275520 [(119930880, false), (120586240, false), (121896960, false), (122552320, false), (123207680, false), (123863040, true), (124190720, true), (124272640, false), (124354560, true), (124518400, true), (124928000, true), (125337600, false)] 125337600 = true := by decide
private theorem h390_c4 : checkCells p390 125337600 [(126156800, false), (126976000, true), (127385600, false), (127590400, false), (127692800, true), (127795200, false), (128286720, true), (128778240, false), (129269760, false), (129515520, false), (129638400, true), (129761280, true)] 129761280 = true := by decide
private theorem h390_c5 : checkCells p390 129761280 [(129957888, true), (130154496, false), (130351104, false), (130449408, true), (130498560, true), (130523136, true), (130547712, true), (130572288, true), (130596864, false), (130646016, false), (130744320, true), (130793472, true)] 130793472 = true := by decide
private theorem h390_c6 : checkCells p390 130793472 [(130842624, true), (130891776, true), (130916352, false), (130940928, false), (130973696, false), (131006464, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_390 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3833856 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((4046848 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((106496 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((212992 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((192512 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h390_hdr h390_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h390_hdr h390_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h390_hdr h390_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h390_hdr h390_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h390_hdr h390_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h390_hdr h390_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc6 := checkCells_cons_sound h390_hdr h390_c6 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h390_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (intervalNeg_trans hc5 (hc6)))))))

private def p422 : LeafParams :=
  ⟨240123904, 3833856, 4259840, 851968, 1277952, 0, 385024, 352939, 552535, 0, [(104857600, 112721920, 172396), (112721920, 119275520, 244174), (119275520, 124518400, 377888), (124518400, 127795200, 408008), (127795200, 129761280, 408008), (129761280, 130547712, 4053758), (130547712, 130940928, 4053758), (130940928, 131072000, 4053758)]⟩
private theorem h422_hdr : checkLeafHeader p422 = true := by decide
private theorem h422_c0 : checkCells p422 (-131072000) [((-122640384), true), ((-114208768), false), ((-97345536), false), ((-63619072), false), (3833856, false), (4259840, false), (54558720, false), (79708160, false), (92282880, false), (98570240, false), (101713920, false), (104857600, true)] 104857600 = true := by decide
private theorem h422_c1 : checkCells p422 104857600 [(108789760, false), (110755840, false), (112721920, false), (114360320, false), (115998720, false), (117637120, false), (118456320, false), (119275520, true), (120586240, false), (121896960, false), (123207680, false), (123863040, false)] 123863040 = true := by decide
private theorem h422_c2 : checkCells p422 123863040 [(124518400, true), (124928000, false), (125337600, false), (126156800, false), (126976000, false), (127795200, false), (128778240, false), (129269760, false), (129331200, false), (129392640, false), (129515520, false), (129761280, false)] 129761280 = true := by decide
private theorem h422_c3 : checkCells p422 129761280 [(130547712, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_422 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3833856 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((4259840 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((851968 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((1277952 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((385024 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h422_hdr h422_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h422_hdr h422_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h422_hdr h422_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h422_hdr h422_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h422_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (hc3))))

private def p439 : LeafParams :=
  ⟨240123904, 4605952, 4632576, 0, 212992, 96256, 192512, 352160, 556960, 10622, [(104857600, 112721920, 153132), (112721920, 119275520, 258645), (119275520, 124518400, 367372), (124518400, 127795200, 565652), (127795200, 129761280, 692125), (129761280, 130547712, 998235), (130547712, 130940928, 3232532), (130940928, 131072000, 3232532)]⟩
private theorem h439_hdr : checkLeafHeader p439 = true := by decide
private theorem h439_c0 : checkCells p439 (-131072000) [((-126832064), false), ((-122592128), false), ((-114112256), false), ((-97152512), false), ((-63233024), false), (4605952, false), (4632576, false), (54745088, false), (79801344, false), (92329472, false), (98593536, false), (101725568, false)] 101725568 = true := by decide
private theorem h439_c1 : checkCells p439 101725568 [(103291584, false), (104074592, false), (104857600, true), (108789760, false), (110755840, false), (111738880, false), (112230400, false), (112721920, false), (114360320, true), (115998720, false), (117637120, true), (118456320, false)] 118456320 = true := by decide
private theorem h439_c2 : checkCells p439 118456320 [(118865920, false), (119275520, true), (119930880, false), (120586240, false), (121896960, false), (122552320, false), (123207680, true), (123863040, true), (124190720, false), (124354560, true), (124518400, false), (125337600, true)] 125337600 = true := by decide
private theorem h439_c3 : checkCells p439 125337600 [(126156800, false), (126976000, false), (127385600, false), (127590400, false), (127795200, true), (128040960, true), (128286720, false), (128778240, true), (129269760, true), (129515520, false), (129638400, true), (129761280, false)] 129761280 = true := by decide
private theorem h439_c4 : checkCells p439 129761280 [(130154496, false), (130351104, false), (130449408, false), (130547712, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_439 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((4605952 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((4632576 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((212992 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((96256 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((192512 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h439_hdr h439_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h439_hdr h439_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h439_hdr h439_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h439_hdr h439_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h439_hdr h439_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h439_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (hc4)))))

private def p443 : LeafParams :=
  ⟨240123904, 4659200, 4685824, 0, 212992, 96256, 192512, 357275, 549665, 10665, [(104857600, 112721920, 180438), (112721920, 119275520, 257904), (119275520, 124518400, 370952), (124518400, 127795200, 570886), (127795200, 129761280, 697140), (129761280, 130547712, 1005739), (130547712, 130940928, 3268019), (130940928, 131072000, 3268019)]⟩
private theorem h443_hdr : checkLeafHeader p443 = true := by decide
private theorem h443_c0 : checkCells p443 (-131072000) [((-122588800), true), ((-114105600), false), ((-97139200), false), ((-63206400), false), (4659200, false), (4685824, false), (54771712, false), (79814656, false), (92336128, false), (98596864, false), (101727232, false), (103292416, false)] 103292416 = true := by decide
private theorem h443_c1 : checkCells p443 103292416 [(104075008, false), (104857600, true), (108789760, false), (110755840, false), (112721920, false), (114360320, false), (115998720, false), (117637120, true), (118456320, false), (118865920, false), (119275520, true), (119930880, false)] 119930880 = true := by decide
private theorem h443_c2 : checkCells p443 119930880 [(120586240, false), (121896960, false), (122552320, false), (123207680, true), (123863040, true), (124190720, false), (124518400, true), (125337600, true), (126156800, false), (126976000, false), (127385600, false), (127590400, false)] 127590400 = true := by decide
private theorem h443_c3 : checkCells p443 127590400 [(127795200, true), (128040960, true), (128286720, false), (128778240, true), (129269760, true), (129515520, false), (129638400, false), (129761280, false), (130154496, false), (130351104, false), (130449408, false), (130547712, false)] 130547712 = true := by decide
private theorem h443_c4 : checkCells p443 130547712 [(130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_443 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((4659200 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((4685824 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((212992 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((96256 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((192512 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h443_hdr h443_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h443_hdr h443_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h443_hdr h443_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h443_hdr h443_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h443_hdr h443_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h443_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (hc4)))))

private def p453 : LeafParams :=
  ⟨240123904, 4685824, 4712448, 0, 212992, 96256, 192512, 353883, 554634, 10634, [(104857600, 112721920, 160601), (112721920, 119275520, 258447), (119275520, 124518400, 368380), (124518400, 127795200, 567142), (127795200, 129761280, 693552), (129761280, 130547712, 1000383), (130547712, 130940928, 3242775), (130940928, 131072000, 3242775)]⟩
private theorem h453_hdr : checkLeafHeader p453 = true := by decide
private theorem h453_c0 : checkCells p453 (-131072000) [((-122587136), true), ((-114102272), false), ((-97132544), false), ((-63193088), false), (4685824, false), (4712448, false), (54785024, false), (79821312, false), (92339456, false), (98598528, false), (101728064, false), (103292832, false)] 103292832 = true := by decide
private theorem h453_c1 : checkCells p453 103292832 [(104075216, false), (104857600, true), (108789760, false), (110755840, false), (111738880, false), (112721920, false), (114360320, false), (115998720, false), (117637120, true), (118456320, false), (118865920, false), (119275520, true)] 119275520 = true := by decide
private theorem h453_c2 : checkCells p453 119275520 [(119930880, false), (120586240, false), (121896960, false), (122552320, false), (123207680, true), (123863040, true), (124190720, false), (124518400, true), (125337600, true), (126156800, false), (126976000, false), (127385600, false)] 127385600 = true := by decide
private theorem h453_c3 : checkCells p453 127385600 [(127590400, false), (127795200, true), (128040960, true), (128286720, false), (128778240, false), (129269760, true), (129515520, false), (129638400, false), (129761280, false), (130154496, false), (130351104, false), (130449408, false)] 130449408 = true := by decide
private theorem h453_c4 : checkCells p453 130449408 [(130547712, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_453 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((4685824 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((4712448 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((212992 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((96256 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((192512 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h453_hdr h453_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h453_hdr h453_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h453_hdr h453_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h453_hdr h453_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h453_hdr h453_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h453_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (hc4)))))

private def p469 : LeafParams :=
  ⟨240123904, 4685824, 4792320, 212992, 425984, 0, 385024, 356844, 549472, 20946, [(104857600, 112721920, 168667), (112721920, 119275520, 251918), (119275520, 124518400, 374203), (124518400, 127795200, 531590), (127795200, 129761280, 785342), (129761280, 130547712, 998390), (130547712, 130940928, 998390), (130940928, 131072000, 998390)]⟩
private theorem h469_hdr : checkLeafHeader p469 = true := by decide
private theorem h469_c0 : checkCells p469 (-131072000) [((-126829568), true), ((-122587136), false), ((-114102272), false), ((-97132544), false), ((-63193088), false), (4685824, false), (4792320, false), (54824960, false), (79841280, false), (92349440, false), (98603520, false), (101730560, false)] 101730560 = true := by decide
private theorem h469_c1 : checkCells p469 101730560 [(103294080, true), (104075840, false), (104466720, false), (104857600, true), (108789760, false), (110755840, false), (111738880, false), (112721920, false), (114360320, true), (115998720, false), (117637120, true), (118456320, true)] 118456320 = true := by decide
private theorem h469_c2 : checkCells p469 118456320 [(118865920, false), (119275520, true), (119930880, true), (120586240, false), (121896960, false), (123207680, true), (123863040, false), (124026880, false), (124190720, true), (124518400, true), (124928000, true), (125337600, false)] 125337600 = true := by decide
private theorem h469_c3 : checkCells p469 125337600 [(126156800, false), (126976000, false), (127385600, false), (127590400, true), (127795200, true), (128286720, true), (128778240, false), (129269760, false), (129515520, true), (129638400, true), (129699840, true), (129761280, true)] 129761280 = true := by decide
private theorem h469_c4 : checkCells p469 129761280 [(129859584, true), (129957888, false), (130154496, true), (130351104, true), (130449408, true), (130547712, true), (130596864, true), (130646016, true), (130695168, true), (130744320, true), (130793472, true), (130842624, false)] 130842624 = true := by decide
private theorem h469_c5 : checkCells p469 130842624 [(130891776, false), (130940928, false), (131006464, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_469 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((4685824 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((4792320 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((212992 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((425984 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((385024 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h469_hdr h469_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h469_hdr h469_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h469_hdr h469_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h469_hdr h469_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h469_hdr h469_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h469_hdr h469_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h469_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p533 : LeafParams :=
  ⟨240123904, 5963776, 6815744, 425984, 851968, 0, 770048, 408246, 474027, 31888, [(91750400, 104857600, 70161), (104857600, 112721920, 274782), (112721920, 119275520, 274782), (119275520, 124518400, 400573), (124518400, 127795200, 557765), (127795200, 129761280, 728818), (129761280, 130547712, 769826), (130547712, 130940928, 769826), (130940928, 131072000, 769826)]⟩
private theorem h533_hdr : checkLeafHeader p533 = true := by decide
private theorem h533_c0 : checkCells p533 (-131072000) [((-122507264), true), ((-113942528), true), ((-96813056), false), ((-62554112), false), (5963776, false), (6815744, false), (49283072, false), (70516736, false), (81133568, false), (91750400, false), (98304000, false), (101580800, true)] 101580800 = true := by decide
private theorem h533_c1 : checkCells p533 101580800 [(103219200, true), (104038400, false), (104857600, true), (108789760, false), (112721920, false), (115998720, true), (117637120, false), (118456320, false), (119275520, true), (120586240, true), (121896960, false), (123207680, false)] 123207680 = true := by decide
private theorem h533_c2 : checkCells p533 123207680 [(123863040, true), (124518400, true), (125337600, true), (126156800, false), (126976000, false), (127385600, true), (127795200, true), (128286720, true), (128778240, false), (129269760, true), (129515520, true), (129761280, true)] 129761280 = true := by decide
private theorem h533_c3 : checkCells p533 129761280 [(129957888, true), (130154496, true), (130351104, true), (130547712, true), (130744320, true), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_533 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((5963776 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((6815744 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((425984 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((851968 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((770048 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h533_hdr h533_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h533_hdr h533_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h533_hdr h533_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h533_hdr h533_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h533_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (hc3))))

private def p547 : LeafParams :=
  ⟨240123904, 4259840, 5111808, 0, 1703936, 3080192, 4620288, 374222, 509749, 54217, [(91750400, 104857600, 19365), (104857600, 112721920, 181577), (112721920, 119275520, 289556), (119275520, 124518400, 383370), (124518400, 127795200, 383370), (127795200, 129761280, 383370), (129761280, 130547712, 383370), (130547712, 130940928, 383370), (130940928, 131072000, 383370)]⟩
private theorem h547_hdr : checkLeafHeader p547 = true := by decide
private theorem h547_c0 : checkCells p547 (-131072000) [((-122613760), true), ((-114155520), false), ((-97239040), false), ((-63406080), false), (4259840, false), (5111808, false), (48431104, false), (70090752, false), (91750400, false), (98304000, false), (101580800, true), (104857600, true)] 104857600 = true := by decide
private theorem h547_c1 : checkCells p547 104857600 [(106823680, false), (107806720, false), (108789760, true), (110755840, true), (112721920, true), (114360320, false), (115998720, true), (117637120, true), (119275520, true), (120586240, true), (121896960, false), (123207680, true)] 123207680 = true := by decide
private theorem h547_c2 : checkCells p547 123207680 [(124518400, true), (125337600, true), (126156800, true), (126976000, true), (127385600, true), (127795200, true), (128040960, true), (128286720, true), (128778240, true), (129269760, false), (129761280, false), (130547712, false)] 130547712 = true := by decide
private theorem h547_c3 : checkCells p547 130547712 [(130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_547 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((4259840 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((5111808 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((1703936 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((3080192 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((4620288 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h547_hdr h547_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h547_hdr h547_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h547_hdr h547_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h547_hdr h547_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h547_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (hc3))))

private def p563 : LeafParams :=
  ⟨240123904, 0, 3407872, 8519680, 10223616, 3080192, 6160384, 394732, 436020, 10406, [(112721920, 119275520, 545003), (119275520, 124518400, 1462135), (124518400, 127795200, 1462135), (127795200, 129761280, 1462135), (129761280, 130547712, 1462135), (130547712, 130940928, 1462135), (130940928, 131072000, 1462135)]⟩
private theorem h563_hdr : checkLeafHeader p563 = true := by decide
private theorem h563_c0 : checkCells p563 (-131072000) [((-114688000), true), ((-98304000), true), ((-65536000), false), (0, false), (3407872, false), (58064896, false), (85393408, false), (99057664, false), (105889792, false), (112721920, false), (112926720, false), (113029120, false)] 113029120 = true := by decide
private theorem h563_c1 : checkCells p563 113029120 [(113131520, true), (113541120, true), (114360320, false), (115998720, false), (119275520, false), (124518400, false), (127795200, false), (129761280, false), (130547712, false), (130940928, false), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_563 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3407872 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((8519680 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((10223616 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((3080192 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((6160384 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h563_hdr h563_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h563_hdr h563_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h563_hdr hbR (intervalNeg_trans hc0 (hc1))

private def p620 : LeafParams :=
  ⟨240123904, 34078720, 40894464, 68157440, 74973184, 0, 6160384, 246590, 753410, 0, []⟩
private theorem h620_hdr : checkLeafHeader p620 = true := by decide
private theorem h620_c0 : checkCells p620 (-131072000) [((-48496640), false), (34078720, false), (40894464, false), (85983232, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_620 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((34078720 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((40894464 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((68157440 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((74973184 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((6160384 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h620_hdr h620_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h620_hdr hbR (hc0)

private def p628 : LeafParams :=
  ⟨240123904, 95420416, 109051904, 0, 6815744, 0, 6160384, 661906, 294892, 43202, []⟩
private theorem h628_hdr : checkLeafHeader p628 = true := by decide
private theorem h628_c0 : checkCells p628 (-131072000) [((-74448896), false), ((-46137344), false), ((-17825792), false), ((-3670016), true), (10485760, true), (38797312, true), (67108864, true), (95420416, false), (109051904, false), (120061952, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_628 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((95420416 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((109051904 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((6815744 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((6160384 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h628_hdr h628_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h628_hdr hbR (hc0)

end Erdos1038.Stage2Cert12
