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
# Stage 2 Pure-Kernel Leaf Certificates — Shard 01

Verifies 26 Stage-2 leaves (1401 adaptive `t`-cells) using pure-kernel `by decide`.
-/

@[expose] public section

open scoped Real
open Polynomial Erdos1038.Canonical Erdos1038.CellEval

namespace Erdos1038.Stage2Cert01

private def p32 : LeafParams :=
  ⟨240123904, 851968, 1703936, 0, 851968, 2310144, 3080192, 285866, 633303, 34610, [(112721920, 119275520, 189994), (119275520, 124518400, 336984), (124518400, 127795200, 464833), (127795200, 129761280, 464833), (129761280, 130547712, 464833), (130547712, 130940928, 464833), (130940928, 131072000, 464833)]⟩
private theorem h32_hdr : checkLeafHeader p32 = true := by decide
private theorem h32_c0 : checkCells p32 (-131072000) [((-126949376), true), ((-122826752), false), ((-114581504), false), ((-98091008), false), ((-65110016), false), (851968, false), (1703936, false), (57212928, false), (84967424, false), (98844672, false), (105783296, false), (109252608, false)] 109252608 = true := by decide
private theorem h32_c1 : checkCells p32 109252608 [(112721920, true), (115998720, false), (116817920, true), (117637120, true), (119275520, true), (120586240, false), (121241600, false), (121896960, true), (122552320, true), (123207680, true), (123863040, true), (124518400, true)] 124518400 = true := by decide
private theorem h32_c2 : checkCells p32 124518400 [(125337600, true), (126156800, false), (126976000, false), (127385600, true), (127795200, true), (128040960, true), (128286720, true), (128532480, true), (128778240, true), (129024000, true), (129146880, true), (129269760, true)] 129269760 = true := by decide
private theorem h32_c3 : checkCells p32 129269760 [(129515520, true), (129761280, false), (129957888, false), (130154496, false), (130547712, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_32 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((851968 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((1703936 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((851968 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((2310144 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((3080192 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h32_hdr h32_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h32_hdr h32_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h32_hdr h32_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h32_hdr h32_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h32_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (hc3))))

private def p55 : LeafParams :=
  ⟨240123904, 1703936, 2129920, 425984, 851968, 0, 385024, 276560, 654242, 480, [(112721920, 119275520, 156743), (119275520, 124518400, 301340), (124518400, 127795200, 340427), (127795200, 129761280, 340427), (129761280, 130547712, 3521069), (130547712, 130940928, 3521069), (130940928, 131072000, 3521069)]⟩
private theorem h55_hdr : checkLeafHeader p55 = true := by decide
private theorem h55_c0 : checkCells p55 (-131072000) [((-128997376), true), ((-126922752), false), ((-122773504), false), ((-114475008), false), ((-97878016), false), ((-64684032), false), (1703936, false), (2129920, false), (57425920, false), (85073920, false), (98897920, false), (105809920, false)] 105809920 = true := by decide
private theorem h55_c1 : checkCells p55 105809920 [(109265920, false), (110993920, false), (111857920, false), (112289920, false), (112505920, true), (112721920, true), (115998720, true), (117637120, true), (118456320, false), (118865920, false), (119070720, true), (119275520, true)] 119275520 = true := by decide
private theorem h55_c2 : checkCells p55 119275520 [(120586240, true), (121896960, false), (123207680, false), (123863040, true), (124026880, false), (124190720, true), (124354560, true), (124436480, true), (124518400, true), (124569600, true), (124620800, true), (124723200, true)] 124723200 = true := by decide
private theorem h55_c3 : checkCells p55 124723200 [(124928000, true), (125337600, true), (125747200, true), (126156800, true), (126566400, true), (126976000, true), (127795200, true), (128778240, false), (129269760, false), (129331200, false), (129361920, false), (129392640, true)] 129392640 = true := by decide
private theorem h55_c4 : checkCells p55 129392640 [(129515520, false), (129761280, false), (130547712, false), (130940928, false), (131006464, false), (131039232, false), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_55 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((1703936 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((2129920 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((425984 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((851968 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((385024 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h55_hdr h55_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h55_hdr h55_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h55_hdr h55_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h55_hdr h55_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h55_hdr h55_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h55_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (hc4)))))

private def p105 : LeafParams :=
  ⟨240123904, 2662400, 2768896, 106496, 212992, 0, 192512, 280641, 652143, 13031, [(112721920, 119275520, 165615), (119275520, 124518400, 307480), (124518400, 127795200, 453308), (127795200, 129761280, 728852), (129761280, 130547712, 1050480), (130547712, 130940928, 1259045), (130940928, 131072000, 1259045)]⟩
private theorem h105_hdr : checkLeafHeader p105 = true := by decide
private theorem h105_c0 : checkCells p105 (-131072000) [((-126892800), true), ((-122713600), false), ((-114355200), false), ((-97638400), false), ((-64204800), false), (2662400, false), (2768896, false), (57745408, false), (85233664, false), (98977792, false), (105849856, false), (109285888, false)] 109285888 = true := by decide
private theorem h105_c1 : checkCells p105 109285888 [(111003904, false), (111862912, true), (112292416, false), (112507168, false), (112721920, true), (115998720, false), (116817920, false), (117637120, true), (118456320, true), (118865920, true), (119070720, false), (119275520, true)] 119275520 = true := by decide
private theorem h105_c2 : checkCells p105 119275520 [(119930880, false), (120586240, false), (121896960, false), (122552320, false), (123207680, false), (123863040, true), (124190720, true), (124272640, false), (124354560, true), (124518400, true), (124928000, true), (125337600, false)] 125337600 = true := by decide
private theorem h105_c3 : checkCells p105 125337600 [(126156800, false), (126976000, true), (127385600, false), (127590400, false), (127692800, true), (127795200, false), (128286720, true), (128778240, false), (129269760, false), (129515520, false), (129638400, true), (129761280, true)] 129761280 = true := by decide
private theorem h105_c4 : checkCells p105 129761280 [(129957888, true), (130154496, false), (130351104, false), (130449408, true), (130473984, true), (130498560, true), (130523136, true), (130547712, true), (130572288, true), (130596864, false), (130646016, false), (130744320, true)] 130744320 = true := by decide
private theorem h105_c5 : checkCells p105 130744320 [(130793472, true), (130842624, true), (130867200, false), (130891776, false), (130916352, false), (130940928, false), (130973696, false), (131006464, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_105 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((2662400 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((2768896 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((106496 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((212992 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((192512 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h105_hdr h105_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h105_hdr h105_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h105_hdr h105_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h105_hdr h105_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h105_hdr h105_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h105_hdr h105_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h105_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p111 : LeafParams :=
  ⟨240123904, 2875392, 2928640, 0, 106496, 0, 96256, 281049, 652490, 10959, [(112721920, 119275520, 167494), (119275520, 124518400, 310017), (124518400, 127795200, 462634), (127795200, 129761280, 736905), (129761280, 130547712, 1125708), (130547712, 130940928, 1338110), (130940928, 131072000, 1338110)]⟩
private theorem h111_hdr : checkLeafHeader p111 = true := by decide
private theorem h111_c0 : checkCells p111 (-131072000) [((-126886144), true), ((-122700288), false), ((-114328576), false), ((-97585152), false), ((-64098304), false), (2875392, false), (2928640, false), (57825280, false), (85273600, false), (98997760, false), (105859840, false), (109290880, false)] 109290880 = true := by decide
private theorem h111_c1 : checkCells p111 109290880 [(111006400, false), (111864160, true), (112293040, false), (112721920, true), (115998720, false), (116817920, false), (117637120, true), (118046720, true), (118456320, true), (118865920, true), (119275520, true), (120586240, true)] 120586240 = true := by decide
private theorem h111_c2 : checkCells p111 120586240 [(121896960, false), (122552320, false), (123207680, false), (123535360, true), (123863040, true), (124190720, true), (124354560, false), (124518400, true), (124928000, true), (125337600, false), (126156800, false), (126566400, false)] 126566400 = true := by decide
private theorem h111_c3 : checkCells p111 126566400 [(126976000, true), (127180800, true), (127385600, true), (127590400, true), (127692800, false), (127795200, false), (128040960, false), (128286720, false), (128778240, false), (129269760, false), (129515520, false), (129638400, false)] 129638400 = true := by decide
private theorem h111_c4 : checkCells p111 129638400 [(129699840, true), (129761280, true), (129957888, true), (130154496, false), (130351104, false), (130449408, false), (130498560, true), (130523136, true), (130547712, true), (130572288, true), (130596864, false), (130646016, false)] 130646016 = true := by decide
private theorem h111_c5 : checkCells p111 130646016 [(130695168, false), (130744320, false), (130793472, false), (130842624, false), (130891776, false), (130940928, false), (131006464, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_111 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((2875392 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((2928640 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((106496 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((96256 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h111_hdr h111_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h111_hdr h111_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h111_hdr h111_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h111_hdr h111_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h111_hdr h111_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h111_hdr h111_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h111_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p115 : LeafParams :=
  ⟨240123904, 2875392, 2981888, 106496, 212992, 0, 96256, 342548, 567518, 149, [(104857600, 112721920, 155316), (112721920, 119275520, 256525), (119275520, 124518400, 384254), (124518400, 127795200, 543818), (127795200, 129761280, 816416), (129761280, 130547712, 816416), (130547712, 130940928, 2687673), (130940928, 131072000, 13467116)]⟩
private theorem h115_hdr : checkLeafHeader p115 = true := by decide
private theorem h115_c0 : checkCells p115 (-131072000) [((-126886144), true), ((-122700288), false), ((-114328576), false), ((-97585152), false), ((-64098304), false), (2875392, false), (2981888, false), (53919744, false), (79388672, false), (92123136, false), (98490368, false), (101673984, false)] 101673984 = true := by decide
private theorem h115_c1 : checkCells p115 101673984 [(103265792, false), (103663744, false), (104061696, false), (104459648, false), (104857600, false), (108789760, false), (110755840, true), (111738880, true), (112230400, false), (112721920, true), (113541120, false), (114360320, false)] 114360320 = true := by decide
private theorem h115_c2 : checkCells p115 114360320 [(115998720, false), (116817920, false), (117637120, false), (118456320, true), (118865920, false), (119275520, false), (119930880, false), (120586240, false), (121896960, false), (122552320, false), (123207680, false), (123535360, false)] 123535360 = true := by decide
private theorem h115_c3 : checkCells p115 123535360 [(123863040, false), (124190720, false), (124354560, false), (124518400, false), (124928000, false), (125337600, false), (126156800, false), (126566400, false), (126976000, false), (127385600, true), (127590400, false), (127692800, false)] 127692800 = true := by decide
private theorem h115_c4 : checkCells p115 127692800 [(127795200, false), (128040960, false), (128286720, false), (128778240, false), (129269760, false), (129515520, false), (129638400, false), (129699840, false), (129761280, false), (129810432, false), (129859584, false), (129957888, false)] 129957888 = true := by decide
private theorem h115_c5 : checkCells p115 129957888 [(130154496, false), (130351104, false), (130449408, false), (130547712, false), (130744320, false), (130842624, false), (130867200, true), (130891776, false), (130940928, false), (131006464, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_115 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((2875392 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((2981888 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((106496 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((212992 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((96256 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h115_hdr h115_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h115_hdr h115_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h115_hdr h115_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h115_hdr h115_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h115_hdr h115_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h115_hdr h115_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h115_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p147 : LeafParams :=
  ⟨240123904, 3075072, 3088384, 0, 106496, 0, 48128, 343285, 567291, 50, [(104857600, 112721920, 156022), (112721920, 119275520, 259656), (119275520, 124518400, 385086), (124518400, 127795200, 566450), (127795200, 129761280, 822911), (129761280, 130547712, 1329492), (130547712, 130940928, 1499841), (130940928, 131072000, 12645333)]⟩
private theorem h147_hdr : checkLeafHeader p147 = true := by decide
private theorem h147_c0 : checkCells p147 (-131072000) [((-126879904), false), ((-122687808), false), ((-114303616), false), ((-97535232), false), ((-63998464), false), (3075072, false), (3088384, false), (53972992, false), (79415296, false), (92136448, false), (98497024, false), (101677312, false)] 101677312 = true := by decide
private theorem h147_c1 : checkCells p147 101677312 [(103267456, false), (104062528, false), (104460064, false), (104857600, false), (108789760, false), (110755840, false), (111738880, false), (112230400, false), (112721920, false), (114360320, false), (115998720, false), (116817920, false)] 116817920 = true := by decide
private theorem h147_c2 : checkCells p147 116817920 [(117637120, false), (118456320, false), (118865920, false), (119275520, false), (119930880, false), (120586240, false), (121896960, false), (122552320, false), (123207680, false), (123535360, false), (123863040, false), (124190720, false)] 124190720 = true := by decide
private theorem h147_c3 : checkCells p147 124190720 [(124518400, true), (124928000, false), (125337600, false), (126156800, false), (126566400, false), (126976000, false), (127385600, false), (127590400, false), (127692800, false), (127795200, false), (128040960, false), (128286720, false)] 128286720 = true := by decide
private theorem h147_c4 : checkCells p147 128286720 [(128778240, false), (129024000, false), (129269760, true), (129392640, true), (129515520, true), (129638400, true), (129699840, false), (129761280, false), (129957888, false), (130154496, false), (130351104, false), (130547712, false)] 130547712 = true := by decide
private theorem h147_c5 : checkCells p147 130547712 [(130744320, false), (130842624, false), (130891776, false), (130916352, true), (130940928, false), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_147 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3075072 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3088384 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((106496 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((48128 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h147_hdr h147_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h147_hdr h147_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h147_hdr h147_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h147_hdr h147_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h147_hdr h147_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h147_hdr h147_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h147_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p241 : LeafParams :=
  ⟨240123904, 2768896, 2981888, 638976, 851968, 385024, 770048, 344596, 560536, 28859, [(104857600, 112721920, 149052), (112721920, 119275520, 245467), (119275520, 124518400, 358294), (124518400, 127795200, 509860), (127795200, 129761280, 684459), (129761280, 130547712, 744704), (130547712, 130940928, 744704), (130940928, 131072000, 744704)]⟩
private theorem h241_hdr : checkLeafHeader p241 = true := by decide
private theorem h241_c0 : checkCells p241 (-131072000) [((-126889472), true), ((-122706944), false), ((-114341888), false), ((-97611776), false), ((-64151552), false), (2768896, false), (2981888, false), (53919744, false), (79388672, false), (92123136, false), (98490368, false), (101673984, false)] 101673984 = true := by decide
private theorem h241_c1 : checkCells p241 101673984 [(103265792, false), (104061696, false), (104857600, true), (108789760, false), (110755840, false), (111738880, false), (112230400, true), (112721920, true), (114360320, true), (115998720, false), (117637120, false), (118456320, false)] 118456320 = true := by decide
private theorem h241_c2 : checkCells p241 118456320 [(118865920, true), (119275520, true), (119930880, false), (120586240, false), (121896960, false), (123207680, false), (123535360, false), (123863040, true), (124190720, true), (124518400, true), (125337600, true), (126156800, false)] 126156800 = true := by decide
private theorem h241_c3 : checkCells p241 126156800 [(126976000, false), (127385600, true), (127590400, true), (127795200, true), (128040960, true), (128286720, false), (128778240, false), (129269760, true), (129515520, true), (129638400, true), (129699840, true), (129761280, true)] 129761280 = true := by decide
private theorem h241_c4 : checkCells p241 129761280 [(129810432, true), (129859584, true), (129957888, true), (130154496, true), (130252800, true), (130351104, true), (130449408, true), (130547712, true), (130596864, true), (130646016, true), (130744320, true), (130842624, true)] 130842624 = true := by decide
private theorem h241_c5 : checkCells p241 130842624 [(130940928, false), (131006464, false), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_241 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((2768896 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((2981888 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((638976 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((851968 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((385024 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((770048 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h241_hdr h241_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h241_hdr h241_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h241_hdr h241_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h241_hdr h241_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h241_hdr h241_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h241_hdr h241_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h241_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p251 : LeafParams :=
  ⟨240123904, 2768896, 2981888, 0, 212992, 770048, 1155072, 344478, 561437, 20774, [(104857600, 112721920, 151514), (112721920, 119275520, 248577), (119275520, 124518400, 369342), (124518400, 127795200, 587534), (127795200, 129761280, 893128), (129761280, 130547712, 893128), (130547712, 130940928, 893128), (130940928, 131072000, 893128)]⟩
private theorem h251_hdr : checkLeafHeader p251 = true := by decide
private theorem h251_c0 : checkCells p251 (-131072000) [((-128980736), true), ((-126889472), false), ((-122706944), false), ((-114341888), false), ((-97611776), false), ((-64151552), false), (2768896, false), (2981888, false), (53919744, false), (79388672, false), (92123136, false), (98490368, false)] 98490368 = true := by decide
private theorem h251_c1 : checkCells p251 98490368 [(101673984, false), (103265792, false), (104061696, true), (104459648, true), (104857600, true), (108789760, false), (110755840, false), (111247360, false), (111493120, false), (111738880, true), (112230400, true), (112721920, true)] 112721920 = true := by decide
private theorem h251_c2 : checkCells p251 112721920 [(114360320, true), (115998720, false), (117637120, false), (118046720, false), (118251520, true), (118456320, true), (118865920, true), (119275520, true), (120586240, true), (121896960, false), (123207680, false), (123289600, false)] 123289600 = true := by decide
private theorem h251_c3 : checkCells p251 123289600 [(123371520, true), (123535360, true), (123863040, true), (124518400, true), (125337600, false), (126156800, false), (126566400, false), (126771200, true), (126976000, true), (127180800, true), (127385600, true), (127590400, true)] 127590400 = true := by decide
private theorem h251_c4 : checkCells p251 127590400 [(127795200, false), (128286720, false), (128778240, false), (129269760, false), (129515520, false), (129638400, false), (129761280, true), (129859584, true), (129957888, true), (130056192, true), (130154496, true), (130203648, true)] 130203648 = true := by decide
private theorem h251_c5 : checkCells p251 130203648 [(130228224, true), (130252800, true), (130277376, true), (130301952, true), (130326528, true), (130351104, true), (130400256, true), (130449408, true), (130498560, true), (130547712, false), (130596864, false), (130646016, false)] 130646016 = true := by decide
private theorem h251_c6 : checkCells p251 130646016 [(130744320, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_251 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((2768896 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((2981888 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((212992 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((770048 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((1155072 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h251_hdr h251_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h251_hdr h251_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h251_hdr h251_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h251_hdr h251_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h251_hdr h251_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h251_hdr h251_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc6 := checkCells_cons_sound h251_hdr h251_c6 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h251_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (intervalNeg_trans hc5 (hc6)))))))

private def p273 : LeafParams :=
  ⟨240123904, 2555904, 2981888, 1277952, 1703936, 770048, 1540096, 347289, 552072, 41430, [(104857600, 112721920, 145512), (112721920, 119275520, 239153), (119275520, 124518400, 346629), (124518400, 127795200, 461682), (127795200, 129761280, 524556), (129761280, 130547712, 524556), (130547712, 130940928, 524556), (130940928, 131072000, 524556)]⟩
private theorem h273_hdr : checkLeafHeader p273 = true := by decide
private theorem h273_c0 : checkCells p273 (-131072000) [((-126896128), true), ((-122720256), false), ((-114368512), false), ((-97665024), false), ((-64258048), false), (2555904, false), (2981888, false), (53919744, false), (79388672, false), (92123136, false), (98490368, false), (101673984, false)] 101673984 = true := by decide
private theorem h273_c1 : checkCells p273 101673984 [(103265792, false), (104061696, true), (104857600, true), (108789760, true), (110755840, false), (111738880, true), (112230400, true), (112721920, true), (114360320, true), (115998720, false), (117637120, false), (118046720, true)] 118046720 = true := by decide
private theorem h273_c2 : checkCells p273 118046720 [(118456320, true), (119275520, true), (120586240, true), (121896960, false), (122552320, false), (123207680, true), (123535360, true), (123863040, true), (124190720, true), (124518400, true), (124928000, true), (125337600, false)] 125337600 = true := by decide
private theorem h273_c3 : checkCells p273 125337600 [(126156800, false), (126566400, true), (126976000, true), (127385600, true), (127590400, true), (127692800, true), (127795200, true), (127918080, true), (128040960, true), (128286720, true), (128778240, true), (129024000, true)] 129024000 = true := by decide
private theorem h273_c4 : checkCells p273 129024000 [(129269760, true), (129392640, true), (129515520, true), (129638400, true), (129699840, true), (129761280, true), (129810432, true), (129859584, true), (129957888, true), (130056192, true), (130154496, true), (130351104, true)] 130351104 = true := by decide
private theorem h273_c5 : checkCells p273 130351104 [(130547712, true), (130646016, true), (130744320, true), (130940928, true), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_273 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((2555904 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((2981888 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((1277952 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((1703936 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((770048 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((1540096 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h273_hdr h273_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h273_hdr h273_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h273_hdr h273_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h273_hdr h273_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h273_hdr h273_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h273_hdr h273_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h273_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p325 : LeafParams :=
  ⟨240123904, 0, 1703936, 5111808, 6815744, 0, 1540096, 333194, 563560, 0, [(104857600, 112721920, 136644), (112721920, 119275520, 148592), (119275520, 124518400, 148592), (124518400, 127795200, 533297), (127795200, 129761280, 2733640), (129761280, 130547712, 2733640), (130547712, 130940928, 2733640), (130940928, 131072000, 2733640)]⟩
private theorem h325_hdr : checkLeafHeader p325 = true := by decide
private theorem h325_c0 : checkCells p325 (-131072000) [((-114688000), true), ((-98304000), false), ((-65536000), false), (0, false), (1703936, false), (53280768, false), (79069184, false), (91963392, false), (98410496, false), (104857600, false), (108789760, false), (112721920, false)] 112721920 = true := by decide
private theorem h325_c1 : checkCells p325 112721920 [(115998720, false), (119275520, false), (121896960, false), (124518400, false), (126156800, false), (126976000, false), (127795200, false), (129761280, false), (130547712, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_325 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((1703936 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((5111808 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((6815744 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((1540096 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h325_hdr h325_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h325_hdr h325_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h325_hdr hbR (intervalNeg_trans hc0 (hc1))

private def p329 : LeafParams :=
  ⟨240123904, 1703936, 3407872, 5111808, 6815744, 0, 3080192, 371987, 502140, 0, [(91750400, 104857600, 3849), (104857600, 112721920, 45230), (112721920, 119275520, 45230), (119275520, 124518400, 460648), (124518400, 127795200, 2041742), (127795200, 129761280, 2041742), (129761280, 130547712, 2041742), (130547712, 130940928, 2041742), (130940928, 131072000, 2041742)]⟩
private theorem h329_hdr : checkLeafHeader p329 = true := by decide
private theorem h329_c0 : checkCells p329 (-131072000) [((-122773504), true), ((-114475008), false), ((-97878016), false), ((-64684032), false), (1703936, false), (3407872, false), (47579136, false), (69664768, false), (91750400, false), (98304000, false), (101580800, false), (103219200, true)] 103219200 = true := by decide
private theorem h329_c1 : checkCells p329 103219200 [(104857600, true), (108789760, true), (112721920, false), (115998720, false), (119275520, false), (120586240, false), (121241600, false), (121405440, false), (121569280, true), (121896960, true), (124518400, true), (127795200, false)] 127795200 = true := by decide
private theorem h329_c2 : checkCells p329 127795200 [(129761280, false), (130547712, false), (130940928, false), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_329 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((1703936 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3407872 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((5111808 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((6815744 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((3080192 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h329_hdr h329_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h329_hdr h329_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h329_hdr h329_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h329_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (hc2)))

private def p332 : LeafParams :=
  ⟨240123904, 0, 1703936, 5111808, 6815744, 3080192, 6160384, 348621, 521202, 87350, [(104857600, 112721920, 155861), (112721920, 119275520, 216781), (119275520, 124518400, 251511), (124518400, 127795200, 251511), (127795200, 129761280, 251511), (129761280, 130547712, 251511), (130547712, 130940928, 251511), (130940928, 131072000, 251511)]⟩
private theorem h332_hdr : checkLeafHeader p332 = true := by decide
private theorem h332_c0 : checkCells p332 (-131072000) [((-122880000), true), ((-114688000), false), ((-98304000), false), ((-65536000), false), (0, false), (1703936, false), (53280768, false), (79069184, false), (91963392, false), (98410496, false), (100022272, true), (101634048, true)] 101634048 = true := by decide
private theorem h332_c1 : checkCells p332 101634048 [(103245824, true), (104051712, true), (104857600, true), (105840640, true), (106332160, false), (106823680, true), (108789760, true), (110755840, true), (112721920, true), (112926720, true), (113131520, true), (113541120, true)] 113541120 = true := by decide
private theorem h332_c2 : checkCells p332 113541120 [(114360320, true), (115998720, true), (117637120, true), (118456320, true), (119275520, true), (120586240, true), (121896960, true), (123207680, true), (123863040, true), (124518400, true), (124928000, true), (125337600, true)] 125337600 = true := by decide
private theorem h332_c3 : checkCells p332 125337600 [(126156800, true), (126976000, true), (127385600, true), (127795200, true), (128286720, true), (128778240, true), (129269760, true), (129761280, true), (130154496, true), (130547712, true), (130940928, true), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_332 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((1703936 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((5111808 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((6815744 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((3080192 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((6160384 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h332_hdr h332_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h332_hdr h332_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h332_hdr h332_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h332_hdr h332_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h332_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (hc3))))

private def p345 : LeafParams :=
  ⟨240123904, 3474432, 3487744, 0, 106496, 0, 48128, 344918, 565795, 50, [(104857600, 112721920, 154847), (112721920, 119275520, 258087), (119275520, 124518400, 386665), (124518400, 127795200, 565251), (127795200, 129761280, 822272), (129761280, 130547712, 1328885), (130547712, 130940928, 1499191), (130940928, 131072000, 12639511)]⟩
private theorem h345_hdr : checkLeafHeader p345 = true := by decide
private theorem h345_c0 : checkCells p345 (-131072000) [((-126867424), false), ((-122662848), false), ((-114253696), false), ((-97435392), false), ((-63798784), false), (3474432, false), (3487744, false), (54172672, false), (79515136, false), (92186368, false), (98521984, false), (101689792, false)] 101689792 = true := by decide
private theorem h345_c1 : checkCells p345 101689792 [(103273696, false), (104857600, false), (108789760, false), (110755840, false), (111738880, false), (112230400, false), (112721920, false), (114360320, false), (115998720, false), (116817920, false), (117637120, false), (118456320, false)] 118456320 = true := by decide
private theorem h345_c2 : checkCells p345 118456320 [(118865920, false), (119275520, false), (119930880, false), (120586240, false), (121896960, false), (122552320, false), (123207680, false), (123863040, false), (124190720, false), (124518400, false), (124928000, false), (125337600, false)] 125337600 = true := by decide
private theorem h345_c3 : checkCells p345 125337600 [(126156800, false), (126976000, true), (127385600, false), (127590400, false), (127795200, false), (128040960, false), (128286720, false), (128778240, false), (129024000, false), (129269760, false), (129392640, false), (129515520, false)] 129515520 = true := by decide
private theorem h345_c4 : checkCells p345 129515520 [(129638400, false), (129699840, false), (129761280, false), (129957888, false), (130154496, false), (130351104, false), (130547712, false), (130744320, false), (130842624, false), (130891776, false), (130916352, false), (130940928, false)] 130940928 = true := by decide
private theorem h345_c5 : checkCells p345 130940928 [(131072000, false)] 131072000 = true := by decide
theorem s2_leaf_345 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3474432 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3487744 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((106496 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((48128 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h345_hdr h345_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h345_hdr h345_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h345_hdr h345_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h345_hdr h345_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h345_hdr h345_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h345_hdr h345_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h345_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p404 : LeafParams :=
  ⟨240123904, 3833856, 4259840, 212992, 425984, 385024, 770048, 349736, 556830, 21270, [(104857600, 112721920, 151191), (112721920, 119275520, 251051), (119275520, 124518400, 366159), (124518400, 127795200, 540441), (127795200, 129761280, 812508), (129761280, 130547712, 1019533), (130547712, 130940928, 1019533), (130940928, 131072000, 1019533)]⟩
private theorem h404_hdr : checkLeafHeader p404 = true := by decide
private theorem h404_c0 : checkCells p404 (-131072000) [((-128964096), true), ((-126856192), false), ((-122640384), false), ((-114208768), false), ((-97345536), false), ((-63619072), false), (3833856, false), (4259840, false), (54558720, false), (79708160, false), (92282880, false), (98570240, false)] 98570240 = true := by decide
private theorem h404_c1 : checkCells p404 98570240 [(101713920, false), (103285760, false), (104071680, false), (104464640, true), (104857600, true), (108789760, false), (110755840, false), (111738880, false), (111984640, true), (112230400, true), (112721920, true), (113541120, true)] 113541120 = true := by decide
private theorem h404_c2 : checkCells p404 113541120 [(114360320, false), (115998720, false), (117637120, false), (118456320, false), (118865920, true), (119275520, true), (119930880, true), (120586240, false), (121896960, false), (123207680, false), (123535360, false), (123699200, false)] 123699200 = true := by decide
private theorem h404_c3 : checkCells p404 123699200 [(123863040, true), (124190720, true), (124518400, true), (125337600, true), (126156800, false), (126976000, false), (127180800, true), (127385600, true), (127590400, true), (127795200, false), (128286720, false), (128778240, false)] 128778240 = true := by decide
private theorem h404_c4 : checkCells p404 128778240 [(129024000, true), (129269760, true), (129392640, true), (129454080, true), (129515520, true), (129546240, true), (129576960, true), (129607680, true), (129638400, true), (129669120, true), (129699840, true), (129761280, true)] 129761280 = true := by decide
private theorem h404_c5 : checkCells p404 129761280 [(129810432, true), (129859584, true), (129957888, false), (130154496, true), (130351104, true), (130449408, true), (130498560, true), (130547712, true), (130572288, true), (130596864, true), (130621440, true), (130646016, true)] 130646016 = true := by decide
private theorem h404_c6 : checkCells p404 130646016 [(130670592, true), (130695168, true), (130719744, true), (130744320, true), (130768896, true), (130793472, true), (130842624, true), (130891776, false), (130940928, false), (131006464, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_404 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3833856 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((4259840 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((212992 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((425984 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((385024 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((770048 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h404_hdr h404_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h404_hdr h404_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h404_hdr h404_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h404_hdr h404_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h404_hdr h404_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h404_hdr h404_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc6 := checkCells_cons_sound h404_hdr h404_c6 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h404_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (intervalNeg_trans hc5 (hc6)))))))

private def p411 : LeafParams :=
  ⟨240123904, 3407872, 3620864, 212992, 425984, 770048, 1155072, 348139, 557011, 22989, [(104857600, 112721920, 151177), (112721920, 119275520, 247753), (119275520, 124518400, 364529), (124518400, 127795200, 569630), (127795200, 129761280, 863191), (129761280, 130547712, 863191), (130547712, 130940928, 863191), (130940928, 131072000, 863191)]⟩
private theorem h411_hdr : checkLeafHeader p411 = true := by decide
private theorem h411_c0 : checkCells p411 (-131072000) [((-122667008), true), ((-114262016), false), ((-97452032), false), ((-63832064), false), (3407872, false), (3620864, false), (54239232, false), (79548416, false), (92203008, false), (98530304, false), (101693952, false), (103275776, false)] 103275776 = true := by decide
private theorem h411_c1 : checkCells p411 103275776 [(104857600, true), (108789760, false), (110755840, false), (111738880, true), (112721920, true), (114360320, true), (115998720, false), (117637120, false), (118456320, true), (119275520, true), (120586240, false), (121896960, false)] 121896960 = true := by decide
private theorem h411_c2 : checkCells p411 121896960 [(123207680, false), (123863040, true), (124518400, true), (126156800, true), (126566400, false), (126976000, true), (127385600, true), (127795200, false), (128286720, false), (128778240, false), (129269760, false), (129515520, false)] 129515520 = true := by decide
private theorem h411_c3 : checkCells p411 129515520 [(129761280, false), (129957888, false), (130154496, false), (130351104, true), (130449408, true), (130547712, true), (130646016, true), (130744320, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_411 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3407872 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3620864 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((212992 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((425984 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((770048 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((1155072 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h411_hdr h411_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h411_hdr h411_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h411_hdr h411_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h411_hdr h411_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h411_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (hc3))))

private def p419 : LeafParams :=
  ⟨240123904, 3407872, 3833856, 851968, 1277952, 0, 385024, 347265, 559805, 0, [(104857600, 112721920, 154348), (112721920, 119275520, 243716), (119275520, 124518400, 374886), (124518400, 127795200, 404882), (127795200, 129761280, 404882), (129761280, 130547712, 4029277), (130547712, 130940928, 4029277), (130940928, 131072000, 4029277)]⟩
private theorem h419_hdr : checkLeafHeader p419 = true := by decide
private theorem h419_c0 : checkCells p419 (-131072000) [((-122667008), true), ((-114262016), false), ((-97452032), false), ((-63832064), false), (3407872, false), (3833856, false), (54345728, false), (79601664, false), (92229632, false), (98543616, false), (101700608, false), (103279104, false)] 103279104 = true := by decide
private theorem h419_c1 : checkCells p419 103279104 [(104857600, true), (108789760, false), (110755840, false), (111738880, false), (112721920, false), (114360320, false), (115998720, false), (117637120, false), (118456320, false), (119275520, true), (120586240, false), (121896960, false)] 121896960 = true := by decide
private theorem h419_c2 : checkCells p419 121896960 [(123207680, false), (123863040, false), (124190720, false), (124518400, false), (124928000, false), (125337600, false), (126156800, false), (126976000, false), (127795200, false), (128778240, false), (129269760, false), (129331200, false)] 129331200 = true := by decide
private theorem h419_c3 : checkCells p419 129331200 [(129392640, false), (129515520, false), (129761280, false), (130547712, false), (130940928, false), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_419 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3407872 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3833856 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((851968 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((1277952 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((385024 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h419_hdr h419_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h419_hdr h419_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h419_hdr h419_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h419_hdr h419_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h419_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (hc3))))

private def p455 : LeafParams :=
  ⟨240123904, 4712448, 4739072, 0, 212992, 96256, 192512, 354415, 553919, 10638, [(104857600, 112721920, 162884), (112721920, 119275520, 258372), (119275520, 124518400, 368680), (124518400, 127795200, 567592), (127795200, 129761280, 693978), (129761280, 130547712, 1001030), (130547712, 130940928, 3245952), (130940928, 131072000, 3245952)]⟩
private theorem h455_hdr : checkLeafHeader p455 = true := by decide
private theorem h455_c0 : checkCells p455 (-131072000) [((-122585472), true), ((-114098944), false), ((-97125888), false), ((-63179776), false), (4712448, false), (4739072, false), (54798336, false), (79827968, false), (92342784, false), (98600192, false), (101728896, false), (103293248, false)] 103293248 = true := by decide
private theorem h455_c1 : checkCells p455 103293248 [(104075424, false), (104857600, true), (108789760, false), (110755840, false), (111738880, false), (112721920, false), (114360320, false), (115998720, false), (117637120, true), (118456320, false), (118865920, false), (119275520, true)] 119275520 = true := by decide
private theorem h455_c2 : checkCells p455 119275520 [(119930880, false), (120586240, false), (121896960, false), (122552320, false), (123207680, true), (123863040, true), (124190720, false), (124518400, true), (125337600, true), (126156800, false), (126976000, false), (127385600, false)] 127385600 = true := by decide
private theorem h455_c3 : checkCells p455 127385600 [(127590400, false), (127795200, true), (128040960, true), (128286720, false), (128778240, false), (129269760, true), (129515520, false), (129638400, false), (129761280, false), (130154496, false), (130351104, false), (130449408, false)] 130449408 = true := by decide
private theorem h455_c4 : checkCells p455 130449408 [(130547712, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_455 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((4712448 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((4739072 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((212992 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((96256 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((192512 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h455_hdr h455_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h455_hdr h455_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h455_hdr h455_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h455_hdr h455_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h455_hdr h455_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h455_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (hc4)))))

private def p483 : LeafParams :=
  ⟨240123904, 4685824, 4898816, 0, 425984, 385024, 770048, 370197, 528787, 25863, [(104857600, 112721920, 244800), (112721920, 119275520, 244800), (119275520, 124518400, 378468), (124518400, 127795200, 556821), (127795200, 129761280, 766644), (129761280, 130547712, 766644), (130547712, 130940928, 766644), (130940928, 131072000, 766644)]⟩
private theorem h483_hdr : checkLeafHeader p483 = true := by decide
private theorem h483_c0 : checkCells p483 (-131072000) [((-130541696), true), ((-130011392), true), ((-128950784), false), ((-126829568), false), ((-122587136), false), ((-114102272), false), ((-97132544), false), ((-63193088), false), (4685824, false), (4898816, false), (54878208, false), (79867904, false)] 79867904 = true := by decide
private theorem h483_c1 : checkCells p483 79867904 [(92362752, false), (98610176, false), (101733888, true), (103295744, false), (104076672, false), (104082773, false), (104085823, false), (104087348, false), (104088874, true), (104101076, true), (104125480, true), (104174288, true)] 104174288 = true := by decide
private theorem h483_c2 : checkCells p483 104174288 [(104271904, true), (104467136, true), (104857600, false), (108789760, false), (112721920, false), (115998720, true), (117637120, false), (118456320, false), (118481920, false), (118494720, false), (118501120, false), (118507520, true)] 118507520 = true := by decide
private theorem h483_c3 : checkCells p483 118507520 [(118558720, true), (118661120, true), (118865920, true), (119275520, true), (119930880, true), (120586240, false), (121896960, false), (123207680, false), (123535360, false), (123699200, false), (123740160, false), (123745280, false)] 123745280 = true := by decide
private theorem h483_c4 : checkCells p483 123745280 [(123750400, true), (123760640, true), (123781120, true), (123863040, true), (124026880, true), (124190720, true), (124518400, true), (125337600, true), (126156800, false), (126976000, false), (127027200, true), (127052800, true)] 127052800 = true := by decide
private theorem h483_c5 : checkCells p483 127052800 [(127078400, true), (127104000, true), (127129600, true), (127155200, true), (127180800, true), (127206400, true), (127232000, true), (127283200, true), (127334400, true), (127385600, true), (127488000, true), (127590400, true)] 127590400 = true := by decide
private theorem h483_c6 : checkCells p483 127590400 [(127795200, true), (128040960, true), (128286720, false), (128778240, false), (129269760, true), (129515520, true), (129638400, true), (129699840, true), (129761280, true), (129785856, true), (129810432, true), (129835008, true)] 129835008 = true := by decide
private theorem h483_c7 : checkCells p483 129835008 [(129859584, true), (129884160, true), (129896448, true), (129908736, true), (129921024, true), (129933312, true), (129939456, true), (129945600, true), (129951744, true), (129957888, true), (129964032, true), (129970176, true)] 129970176 = true := by decide
private theorem h483_c8 : checkCells p483 129970176 [(129973248, true), (129976320, true), (129979392, true), (129982464, true), (129985536, true), (129988608, true), (129991680, true), (129994752, true), (129997824, true), (130000896, true), (130003968, true), (130007040, true)] 130007040 = true := by decide
private theorem h483_c9 : checkCells p483 130007040 [(130010112, true), (130013184, true), (130016256, true), (130019328, true), (130022400, true), (130025472, true), (130028544, true), (130031616, true), (130034688, true), (130037760, true), (130040832, true), (130043904, true)] 130043904 = true := by decide
private theorem h483_c10 : checkCells p483 130043904 [(130046976, true), (130050048, true), (130053120, true), (130056192, true), (130059264, true), (130062336, true), (130065408, true), (130068480, true), (130071552, true), (130074624, true), (130080768, true), (130086912, true)] 130086912 = true := by decide
private theorem h483_c11 : checkCells p483 130086912 [(130093056, true), (130099200, true), (130105344, true), (130111488, true), (130117632, true), (130129920, true), (130142208, true), (130154496, true), (130166784, true), (130179072, true), (130203648, true), (130228224, true)] 130228224 = true := by decide
private theorem h483_c12 : checkCells p483 130228224 [(130252800, true), (130277376, true), (130301952, true), (130351104, true), (130400256, false), (130449408, false), (130547712, false), (130744320, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_483 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((4685824 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((4898816 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((425984 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((385024 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((770048 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h483_hdr h483_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h483_hdr h483_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h483_hdr h483_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h483_hdr h483_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h483_hdr h483_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h483_hdr h483_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc6 := checkCells_cons_sound h483_hdr h483_c6 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc7 := checkCells_cons_sound h483_hdr h483_c7 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc8 := checkCells_cons_sound h483_hdr h483_c8 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc9 := checkCells_cons_sound h483_hdr h483_c9 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc10 := checkCells_cons_sound h483_hdr h483_c10 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc11 := checkCells_cons_sound h483_hdr h483_c11 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc12 := checkCells_cons_sound h483_hdr h483_c12 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h483_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (intervalNeg_trans hc5 (intervalNeg_trans hc6 (intervalNeg_trans hc7 (intervalNeg_trans hc8 (intervalNeg_trans hc9 (intervalNeg_trans hc10 (intervalNeg_trans hc11 (hc12)))))))))))))

private def p484 : LeafParams :=
  ⟨240123904, 4898816, 5111808, 0, 425984, 385024, 770048, 384996, 507372, 26415, [(91750400, 104857600, 30630), (104857600, 112721920, 259425), (112721920, 119275520, 259425), (119275520, 124518400, 392133), (124518400, 127795200, 572306), (127795200, 129761280, 784990), (129761280, 130547712, 784990), (130547712, 130940928, 784990), (130940928, 131072000, 784990)]⟩
private theorem h484_hdr : checkLeafHeader p484 = true := by decide
private theorem h484_c0 : checkCells p484 (-131072000) [((-126822912), true), ((-122573824), false), ((-114075648), false), ((-97079296), false), ((-63086592), false), (4898816, false), (5111808, false), (48431104, false), (70090752, false), (91750400, false), (98304000, false), (101580800, true)] 101580800 = true := by decide
private theorem h484_c1 : checkCells p484 101580800 [(103219200, false), (104038400, false), (104448000, true), (104857600, false), (108789760, false), (112721920, false), (115998720, true), (117637120, false), (118456320, false), (118865920, true), (119275520, true), (119930880, true)] 119930880 = true := by decide
private theorem h484_c2 : checkCells p484 119930880 [(120586240, false), (121896960, false), (123207680, false), (123535360, false), (123863040, true), (124190720, true), (124518400, true), (125337600, true), (126156800, false), (126976000, false), (127180800, true), (127385600, true)] 127385600 = true := by decide
private theorem h484_c3 : checkCells p484 127385600 [(127590400, true), (127795200, true), (128040960, true), (128286720, false), (128778240, false), (129269760, true), (129515520, true), (129638400, true), (129761280, true), (129810432, true), (129859584, true), (129957888, true)] 129957888 = true := by decide
private theorem h484_c4 : checkCells p484 129957888 [(130056192, true), (130105344, true), (130154496, true), (130203648, true), (130252800, true), (130351104, true), (130449408, false), (130547712, false), (130744320, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_484 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((4898816 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((5111808 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((425984 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((385024 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((770048 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h484_hdr h484_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h484_hdr h484_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h484_hdr h484_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h484_hdr h484_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h484_hdr h484_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h484_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (hc4)))))

private def p521 : LeafParams :=
  ⟨240123904, 5111808, 5324800, 212992, 425984, 0, 385024, 409599, 472646, 22616, [(91750400, 104857600, 105352), (104857600, 112721920, 237042), (112721920, 119275520, 301988), (119275520, 124518400, 423565), (124518400, 127795200, 586958), (127795200, 129761280, 856081), (129761280, 130547712, 1082423), (130547712, 130940928, 1082423), (130940928, 131072000, 1082423)]⟩
private theorem h521_hdr : checkLeafHeader p521 = true := by decide
private theorem h521_c0 : checkCells p521 (-131072000) [((-122560512), true), ((-114049024), false), ((-97026048), false), ((-62980096), false), (5111808, false), (5324800, false), (48537600, false), (70144000, false), (80947200, false), (91750400, false), (98304000, false), (101580800, true)] 101580800 = true := by decide
private theorem h521_c1 : checkCells p521 101580800 [(103219200, true), (104038400, true), (104448000, false), (104857600, true), (106823680, false), (108789760, false), (110755840, false), (111738880, false), (112721920, false), (114360320, false), (115998720, false), (117637120, true)] 117637120 = true := by decide
private theorem h521_c2 : checkCells p521 117637120 [(118456320, false), (118865920, false), (119275520, true), (119930880, true), (120586240, false), (121896960, false), (123207680, false), (123863040, false), (124190720, true), (124518400, true), (125337600, true), (126156800, false)] 126156800 = true := by decide
private theorem h521_c3 : checkCells p521 126156800 [(126976000, false), (127385600, false), (127795200, true), (128286720, false), (128778240, false), (129269760, false), (129515520, true), (129761280, true), (129957888, true), (130154496, false), (130351104, false), (130547712, true)] 130547712 = true := by decide
private theorem h521_c4 : checkCells p521 130547712 [(130646016, true), (130744320, false), (130842624, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_521 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((5111808 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((5324800 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((212992 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((425984 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((385024 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h521_hdr h521_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h521_hdr h521_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h521_hdr h521_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h521_hdr h521_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h521_hdr h521_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h521_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (hc4)))))

private def p530 : LeafParams :=
  ⟨240123904, 5111808, 5963776, 0, 425984, 770048, 1540096, 407828, 471916, 27998, [(91750400, 104857600, 106806), (104857600, 112721920, 211138), (112721920, 119275520, 297315), (119275520, 124518400, 427829), (124518400, 127795200, 635051), (127795200, 129761280, 842190), (129761280, 130547712, 842190), (130547712, 130940928, 842190), (130940928, 131072000, 842190)]⟩
private theorem h530_hdr : checkLeafHeader p530 = true := by decide
private theorem h530_c0 : checkCells p530 (-131072000) [((-122560512), true), ((-114049024), true), ((-97026048), false), ((-62980096), false), (5111808, false), (5963776, false), (48857088, false), (70303744, false), (81027072, false), (91750400, false), (98304000, false), (101580800, false)] 101580800 = true := by decide
private theorem h530_c1 : checkCells p530 101580800 [(103219200, false), (104857600, true), (106823680, true), (108789760, false), (110755840, false), (111738880, true), (112721920, true), (114360320, true), (115998720, false), (117637120, false), (118456320, true), (119275520, true)] 119275520 = true := by decide
private theorem h530_c2 : checkCells p530 119275520 [(120586240, true), (121896960, false), (122552320, false), (123207680, true), (123863040, true), (124518400, true), (125337600, false), (126156800, false), (126976000, true), (127385600, true), (127795200, true), (128286720, true)] 128286720 = true := by decide
private theorem h530_c3 : checkCells p530 128286720 [(128778240, false), (129269760, true), (129515520, true), (129761280, true), (129859584, true), (129957888, true), (130154496, true), (130252800, true), (130351104, true), (130449408, false), (130547712, false), (130744320, false)] 130744320 = true := by decide
private theorem h530_c4 : checkCells p530 130744320 [(130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_530 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((5111808 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((5963776 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((425984 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((770048 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((1540096 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h530_hdr h530_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h530_hdr h530_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h530_hdr h530_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h530_hdr h530_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h530_hdr h530_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h530_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (hc4)))))

private def p543 : LeafParams :=
  ⟨240123904, 3407872, 3620864, 0, 1703936, 3080192, 3850240, 358900, 531791, 52929, [(104857600, 112721920, 160789), (112721920, 119275520, 267904), (119275520, 124518400, 364477), (124518400, 127795200, 375166), (127795200, 129761280, 375166), (129761280, 130547712, 375166), (130547712, 130940928, 375166), (130940928, 131072000, 375166)]⟩
private theorem h543_hdr : checkLeafHeader p543 = true := by decide
private theorem h543_c0 : checkCells p543 (-131072000) [((-122667008), true), ((-114262016), false), ((-97452032), false), ((-63832064), false), (3407872, false), (3620864, false), (54239232, false), (79548416, false), (92203008, false), (98530304, false), (101693952, true), (104857600, true)] 104857600 = true := by decide
private theorem h543_c1 : checkCells p543 104857600 [(108789760, true), (110755840, true), (112721920, true), (114360320, false), (115179520, false), (115998720, true), (117637120, true), (119275520, true), (120586240, true), (121896960, false), (123207680, true), (124518400, true)] 124518400 = true := by decide
private theorem h543_c2 : checkCells p543 124518400 [(125337600, true), (126156800, true), (126976000, true), (127385600, true), (127795200, true), (128040960, true), (128286720, true), (128778240, false), (129761280, false), (130547712, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_543 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3407872 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3620864 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((1703936 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((3080192 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((3850240 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h543_hdr h543_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h543_hdr h543_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h543_hdr h543_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h543_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (hc2)))

private def p570 : LeafParams :=
  ⟨240123904, 6815744, 7667712, 0, 851968, 770048, 1540096, 410904, 469104, 38786, [(91750400, 104857600, 94261), (104857600, 112721920, 203357), (112721920, 119275520, 292371), (119275520, 124518400, 413733), (124518400, 127795200, 550840), (127795200, 129761280, 585576), (129761280, 130547712, 585576), (130547712, 130940928, 585576), (130940928, 131072000, 585576)]⟩
private theorem h570_hdr : checkLeafHeader p570 = true := by decide
private theorem h570_c0 : checkCells p570 (-131072000) [((-113836032), true), ((-96600064), false), ((-62128128), false), ((-27656192), false), (6815744, false), (7667712, false), (49709056, false), (70729728, false), (91750400, false), (98304000, false), (101580800, false), (104857600, true)] 104857600 = true := by decide
private theorem h570_c1 : checkCells p570 104857600 [(108789760, true), (110755840, false), (112721920, true), (115998720, true), (117637120, false), (119275520, true), (121896960, true), (123207680, true), (124518400, true), (125337600, false), (126156800, false), (126976000, false)] 126976000 = true := by decide
private theorem h570_c2 : checkCells p570 126976000 [(127795200, true), (128286720, true), (128778240, false), (129269760, false), (129761280, false), (130154496, false), (130547712, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_570 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((6815744 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((7667712 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((851968 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((770048 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((1540096 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h570_hdr h570_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h570_hdr h570_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h570_hdr h570_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h570_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (hc2)))

private def p574 : LeafParams :=
  ⟨240123904, 6815744, 8519680, 0, 1703936, 1540096, 3080192, 408255, 467333, 55166, [(91750400, 104857600, 74314), (104857600, 112721920, 197610), (112721920, 119275520, 289209), (119275520, 124518400, 376122), (124518400, 127795200, 409067), (127795200, 129761280, 409067), (129761280, 130547712, 409067), (130547712, 130940928, 409067), (130940928, 131072000, 409067)]⟩
private theorem h574_hdr : checkLeafHeader p574 = true := by decide
private theorem h574_c0 : checkCells p574 (-131072000) [((-122454016), true), ((-113836032), true), ((-96600064), true), ((-62128128), false), ((-27656192), false), (6815744, false), (8519680, false), (50135040, false), (70942720, false), (91750400, false), (98304000, false), (101580800, false)] 101580800 = true := by decide
private theorem h574_c1 : checkCells p574 101580800 [(104857600, true), (108789760, true), (110755840, true), (112721920, true), (114360320, true), (115998720, false), (117637120, true), (119275520, true), (120586240, true), (121896960, true), (123207680, true), (123863040, true)] 123863040 = true := by decide
private theorem h574_c2 : checkCells p574 123863040 [(124518400, true), (124928000, true), (125337600, true), (126156800, true), (126976000, true), (127385600, true), (127795200, true), (128040960, true), (128286720, true), (128778240, true), (129269760, false), (129761280, false)] 129761280 = true := by decide
private theorem h574_c3 : checkCells p574 129761280 [(130547712, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_574 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((6815744 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((8519680 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((1703936 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((1540096 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((3080192 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h574_hdr h574_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h574_hdr h574_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h574_hdr h574_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h574_hdr h574_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h574_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (hc3))))

private def p600 : LeafParams :=
  ⟨240123904, 17039360, 20447232, 3407872, 6815744, 0, 6160384, 376639, 505764, 117598, []⟩
private theorem h600_hdr : checkLeafHeader p600 = true := by decide
private theorem h600_c0 : checkCells p600 (-131072000) [((-112558080), true), ((-94044160), true), ((-57016320), false), ((-19988480), false), (17039360, false), (20447232, false), (75759616, false), (103415808, false), (110329856, false), (117243904, true), (118972416, true), (119836672, true)] 119836672 = true := by decide
private theorem h600_c1 : checkCells p600 119836672 [(120700928, true), (122429440, true), (124157952, false), (127614976, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_600 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((17039360 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((20447232 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((3407872 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((6815744 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((6160384 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h600_hdr h600_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h600_hdr h600_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h600_hdr hbR (intervalNeg_trans hc0 (hc1))

private def p629 : LeafParams :=
  ⟨240123904, 95420416, 102236160, 6815744, 13631488, 0, 6160384, 494728, 505272, 0, []⟩
private theorem h629_hdr : checkLeafHeader p629 = true := by decide
private theorem h629_c0 : checkCells p629 (-131072000) [(95420416, false), (102236160, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_629 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((95420416 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((102236160 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((6815744 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((13631488 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((6160384 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h629_hdr h629_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h629_hdr hbR (hc0)

end Erdos1038.Stage2Cert01
