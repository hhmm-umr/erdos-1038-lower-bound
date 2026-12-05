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
# Stage 2 Pure-Kernel Leaf Certificates — Shard 10

Verifies 27 Stage-2 leaves (1401 adaptive `t`-cells) using pure-kernel `by decide`.
-/

@[expose] public section

open scoped Real
open Polynomial Erdos1038.Canonical Erdos1038.CellEval

namespace Erdos1038.Stage2Cert10

private def p15 : LeafParams :=
  ⟨240123904, 851968, 1277952, 425984, 851968, 770048, 1540096, 218286, 727097, 23760, [(119275520, 124518400, 202750), (124518400, 127795200, 376103), (127795200, 129761280, 533804), (129761280, 130547712, 533804), (130547712, 130940928, 533804), (130940928, 131072000, 533804)]⟩
private theorem h15_hdr : checkLeafHeader p15 = true := by decide
private theorem h15_c0 : checkCells p15 (-131072000) [((-122826752), true), ((-114581504), false), ((-98091008), false), ((-65110016), false), (851968, false), (1277952, false), (60276736, false), (89776128, false), (104525824, false), (111900672, false), (115588096, false), (117431808, false)] 117431808 = true := by decide
private theorem h15_c1 : checkCells p15 117431808 [(119275520, true), (121896960, false), (123207680, true), (123863040, true), (124518400, false), (126156800, false), (126976000, true), (127385600, true), (127795200, true), (128286720, false), (128778240, false), (129269760, false)] 129269760 = true := by decide
private theorem h15_c2 : checkCells p15 129269760 [(129761280, true), (129957888, false), (130154496, false), (130351104, false), (130547712, false), (130646016, false), (130744320, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_15 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((851968 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((1277952 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((425984 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((851968 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((770048 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((1540096 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h15_hdr h15_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h15_hdr h15_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h15_hdr h15_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h15_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (hc2)))

private def p27 : LeafParams :=
  ⟨240123904, 0, 851968, 0, 851968, 1540096, 3080192, 216106, 725837, 30263, [(119275520, 124518400, 235181), (124518400, 127795200, 367730), (127795200, 129761280, 367730), (129761280, 130547712, 367730), (130547712, 130940928, 367730), (130940928, 131072000, 367730)]⟩
private theorem h27_hdr : checkLeafHeader p27 = true := by decide
private theorem h27_c0 : checkCells p27 (-131072000) [((-126976000), true), ((-122880000), false), ((-114688000), false), ((-98304000), false), ((-65536000), false), (0, false), (851968, false), (60063744, false), (89669632, false), (104472576, false), (111874048, false), (115574784, false)] 115574784 = true := by decide
private theorem h27_c1 : checkCells p27 115574784 [(116499968, true), (117425152, true), (118350336, true), (119275520, true), (120586240, false), (121241600, false), (121896960, true), (122552320, true), (123207680, true), (123535360, true), (123863040, true), (124190720, true)] 124190720 = true := by decide
private theorem h27_c2 : checkCells p27 124190720 [(124518400, true), (125337600, true), (126156800, false), (126976000, true), (127385600, true), (127795200, true), (128040960, true), (128286720, true), (128532480, true), (128655360, true), (128716800, true), (128778240, true)] 128778240 = true := by decide
private theorem h27_c3 : checkCells p27 128778240 [(128839680, true), (128901120, true), (128962560, true), (129024000, true), (129085440, true), (129146880, true), (129269760, true), (129392640, true), (129515520, true), (129638400, true), (129761280, true), (129957888, true)] 129957888 = true := by decide
private theorem h27_c4 : checkCells p27 129957888 [(130154496, false), (130547712, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_27 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((851968 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((851968 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((1540096 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((3080192 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h27_hdr h27_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h27_hdr h27_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h27_hdr h27_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h27_hdr h27_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h27_hdr h27_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h27_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (hc4)))))

private def p70 : LeafParams :=
  ⟨240123904, 2342912, 2555904, 0, 212992, 385024, 577536, 280580, 650474, 15998, [(112721920, 119275520, 167841), (119275520, 124518400, 298436), (124518400, 127795200, 467523), (127795200, 129761280, 751550), (129761280, 130547712, 965795), (130547712, 130940928, 965795), (130940928, 131072000, 965795)]⟩
private theorem h70_hdr : checkLeafHeader p70 = true := by decide
private theorem h70_c0 : checkCells p70 (-131072000) [((-126902784), true), ((-122733568), false), ((-114395136), false), ((-97718272), false), ((-64364544), false), (2342912, false), (2555904, false), (57638912, false), (85180416, false), (98951168, false), (105836544, false), (109279232, false)] 109279232 = true := by decide
private theorem h70_c1 : checkCells p70 109279232 [(111000576, false), (112721920, true), (115998720, false), (117637120, false), (118456320, false), (118661120, false), (118865920, true), (119275520, true), (120586240, true), (121896960, false), (123207680, false), (123863040, false)] 123863040 = true := by decide
private theorem h70_c2 : checkCells p70 123863040 [(124190720, true), (124518400, true), (125337600, false), (126156800, false), (126976000, false), (127180800, false), (127385600, true), (127590400, true), (127795200, false), (128286720, false), (128778240, false), (129269760, true)] 129269760 = true := by decide
private theorem h70_c3 : checkCells p70 129269760 [(129515520, true), (129638400, true), (129699840, true), (129761280, true), (129859584, true), (129957888, false), (130154496, false), (130351104, true), (130449408, true), (130498560, false), (130547712, true), (130572288, true)] 130572288 = true := by decide
private theorem h70_c4 : checkCells p70 130572288 [(130596864, false), (130646016, false), (130744320, false), (130842624, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_70 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((2342912 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((2555904 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((212992 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((385024 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((577536 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h70_hdr h70_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h70_hdr h70_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h70_hdr h70_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h70_hdr h70_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h70_hdr h70_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h70_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (hc4)))))

private def p83 : LeafParams :=
  ⟨240123904, 1703936, 2129920, 425984, 851968, 770048, 1155072, 281309, 645257, 26902, [(112721920, 119275520, 163442), (119275520, 124518400, 291128), (124518400, 127795200, 450095), (127795200, 129761280, 618528), (129761280, 130547712, 618528), (130547712, 130940928, 618528), (130940928, 131072000, 618528)]⟩
private theorem h83_hdr : checkLeafHeader p83 = true := by decide
private theorem h83_c0 : checkCells p83 (-131072000) [((-126922752), true), ((-122773504), false), ((-114475008), false), ((-97878016), false), ((-64684032), false), (1703936, false), (2129920, false), (57425920, false), (85073920, false), (98897920, false), (105809920, false), (109265920, false)] 109265920 = true := by decide
private theorem h83_c1 : checkCells p83 109265920 [(110993920, false), (112721920, true), (115998720, false), (117637120, false), (118456320, true), (119275520, true), (120586240, false), (121896960, false), (123207680, false), (123863040, true), (124518400, true), (125337600, false)] 125337600 = true := by decide
private theorem h83_c2 : checkCells p83 125337600 [(126156800, false), (126566400, false), (126976000, true), (127385600, true), (127590400, true), (127795200, true), (128286720, true), (128778240, false), (129269760, false), (129515520, false), (129761280, true), (129859584, true)] 129859584 = true := by decide
private theorem h83_c3 : checkCells p83 129859584 [(129957888, true), (130154496, true), (130252800, true), (130351104, true), (130449408, true), (130547712, true), (130596864, false), (130646016, false), (130744320, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_83 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((1703936 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((2129920 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((425984 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((851968 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((770048 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((1155072 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h83_hdr h83_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h83_hdr h83_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h83_hdr h83_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h83_hdr h83_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h83_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (hc3))))

private def p91 : LeafParams :=
  ⟨240123904, 1703936, 2129920, 851968, 1277952, 385024, 770048, 281791, 644445, 816, [(112721920, 119275520, 167803), (119275520, 124518400, 216770), (124518400, 127795200, 216770), (127795200, 129761280, 820419), (129761280, 130547712, 3816126), (130547712, 130940928, 3816126), (130940928, 131072000, 3816126)]⟩
private theorem h91_hdr : checkLeafHeader p91 = true := by decide
private theorem h91_c0 : checkCells p91 (-131072000) [((-126922752), true), ((-122773504), false), ((-114475008), false), ((-97878016), false), ((-64684032), false), (1703936, false), (2129920, false), (57425920, false), (85073920, false), (98897920, false), (105809920, false), (109265920, false)] 109265920 = true := by decide
private theorem h91_c1 : checkCells p91 109265920 [(110993920, false), (112721920, true), (115998720, false), (117637120, false), (118456320, false), (118865920, true), (119070720, true), (119275520, true), (119603200, true), (119930880, false), (120586240, true), (121241600, true)] 121241600 = true := by decide
private theorem h91_c2 : checkCells p91 121241600 [(121896960, true), (122552320, true), (123207680, true), (123863040, true), (124518400, false), (125337600, false), (126156800, false), (126976000, false), (127795200, false), (128778240, false), (128901120, false), (128962560, false)] 128962560 = true := by decide
private theorem h91_c3 : checkCells p91 128962560 [(128977920, false), (128993280, true), (129024000, true), (129269760, false), (129761280, false), (130547712, false), (130940928, false), (131006464, false), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_91 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((1703936 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((2129920 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((851968 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((1277952 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((385024 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((770048 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h91_hdr h91_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h91_hdr h91_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h91_hdr h91_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h91_hdr h91_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h91_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (hc3))))

private def p114 : LeafParams :=
  ⟨240123904, 2768896, 2875392, 106496, 212992, 0, 192512, 281603, 651084, 13041, [(112721920, 119275520, 166399), (119275520, 124518400, 307792), (124518400, 127795200, 454126), (127795200, 129761280, 727369), (129761280, 130547712, 1062456), (130547712, 130940928, 1250506), (130940928, 131072000, 1250506)]⟩
private theorem h114_hdr : checkLeafHeader p114 = true := by decide
private theorem h114_c0 : checkCells p114 (-131072000) [((-128980736), true), ((-126889472), false), ((-122706944), false), ((-114341888), false), ((-97611776), false), ((-64151552), false), (2768896, false), (2875392, false), (57798656, false), (85260288, false), (98991104, false), (105856512, false)] 105856512 = true := by decide
private theorem h114_c1 : checkCells p114 105856512 [(109289216, false), (111005568, false), (111434656, false), (111649200, true), (111756472, true), (111863744, true), (111971016, true), (112078288, true), (112292832, true), (112507376, false), (112721920, true), (115998720, true)] 115998720 = true := by decide
private theorem h114_c2 : checkCells p114 115998720 [(116817920, false), (117637120, true), (118046720, true), (118456320, true), (118865920, true), (119070720, false), (119275520, true), (119930880, false), (120586240, false), (121896960, false), (122552320, false), (123207680, false)] 123207680 = true := by decide
private theorem h114_c3 : checkCells p114 123207680 [(123863040, true), (124190720, true), (124272640, false), (124313600, false), (124354560, true), (124518400, true), (124928000, true), (125337600, false), (126156800, false), (126566400, false), (126976000, false), (127385600, false)] 127385600 = true := by decide
private theorem h114_c4 : checkCells p114 127385600 [(127590400, false), (127692800, true), (127795200, true), (128040960, false), (128286720, false), (128778240, false), (129269760, false), (129515520, false), (129576960, true), (129638400, true), (129699840, true), (129761280, true)] 129761280 = true := by decide
private theorem h114_c5 : checkCells p114 129761280 [(129957888, true), (130154496, false), (130351104, false), (130449408, true), (130498560, true), (130523136, true), (130547712, true), (130572288, true), (130596864, true), (130646016, true), (130695168, true), (130744320, true)] 130744320 = true := by decide
private theorem h114_c6 : checkCells p114 130744320 [(130793472, true), (130818048, true), (130842624, true), (130854912, true), (130867200, true), (130879488, true), (130891776, true), (130904064, true), (130916352, false), (130928640, false), (130940928, false), (130957312, false)] 130957312 = true := by decide
private theorem h114_c7 : checkCells p114 130957312 [(130973696, false), (131006464, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_114 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((2768896 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((2875392 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((106496 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((212992 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((192512 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h114_hdr h114_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h114_hdr h114_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h114_hdr h114_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h114_hdr h114_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h114_hdr h114_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h114_hdr h114_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc6 := checkCells_cons_sound h114_hdr h114_c6 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc7 := checkCells_cons_sound h114_hdr h114_c7 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h114_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (intervalNeg_trans hc5 (intervalNeg_trans hc6 (hc7))))))))

private def p125 : LeafParams :=
  ⟨240123904, 2768896, 2981888, 319488, 425984, 192512, 385024, 343019, 565021, 20248, [(104857600, 112721920, 152267), (112721920, 119275520, 250739), (119275520, 124518400, 371065), (124518400, 127795200, 526134), (127795200, 129761280, 784463), (129761280, 130547712, 1027670), (130547712, 130940928, 1027670), (130940928, 131072000, 1027670)]⟩
private theorem h125_hdr : checkLeafHeader p125 = true := by decide
private theorem h125_c0 : checkCells p125 (-131072000) [((-126889472), true), ((-122706944), false), ((-114341888), false), ((-97611776), false), ((-64151552), false), (2768896, false), (2981888, false), (53919744, false), (79388672, false), (92123136, false), (98490368, false), (101673984, false)] 101673984 = true := by decide
private theorem h125_c1 : checkCells p125 101673984 [(103265792, false), (104061696, false), (104459648, false), (104857600, true), (108789760, false), (110755840, true), (111738880, false), (112230400, false), (112476160, true), (112721920, true), (113541120, false), (114360320, false)] 114360320 = true := by decide
private theorem h125_c2 : checkCells p125 114360320 [(115998720, false), (117637120, true), (118456320, false), (118865920, false), (119070720, true), (119275520, false), (119930880, false), (120586240, false), (121896960, false), (123207680, false), (123863040, false), (124026880, false)] 124026880 = true := by decide
private theorem h125_c3 : checkCells p125 124026880 [(124190720, true), (124518400, true), (124928000, false), (125337600, false), (126156800, false), (126976000, false), (127385600, false), (127590400, true), (127795200, false), (128286720, false), (128778240, false), (129269760, false)] 129269760 = true := by decide
private theorem h125_c4 : checkCells p125 129269760 [(129515520, true), (129638400, true), (129761280, true), (129859584, false), (129957888, false), (130154496, false), (130351104, false), (130449408, false), (130498560, false), (130547712, true), (130596864, true), (130646016, true)] 130646016 = true := by decide
private theorem h125_c5 : checkCells p125 130646016 [(130744320, true), (130842624, true), (130891776, false), (130940928, false), (130973696, false), (131006464, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_125 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((2768896 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((2981888 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((319488 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((425984 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((192512 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((385024 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h125_hdr h125_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h125_hdr h125_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h125_hdr h125_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h125_hdr h125_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h125_hdr h125_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h125_hdr h125_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h125_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p153 : LeafParams :=
  ⟨240123904, 3088384, 3101696, 0, 106496, 48128, 96256, 343635, 566503, 12315, [(104857600, 112721920, 155669), (112721920, 119275520, 256471), (119275520, 124518400, 386150), (124518400, 127795200, 544466), (127795200, 129761280, 842802), (129761280, 130547712, 1274275), (130547712, 130940928, 1509609), (130940928, 131072000, 1509609)]⟩
private theorem h153_hdr : checkLeafHeader p153 = true := by decide
private theorem h153_c0 : checkCells p153 (-131072000) [((-126879488), false), ((-122686976), false), ((-114301952), false), ((-97531904), false), ((-63991808), false), (3088384, false), (3101696, false), (53979648, false), (79418624, false), (92138112, false), (98497856, false), (101677728, false)] 101677728 = true := by decide
private theorem h153_c1 : checkCells p153 101677728 [(103267664, false), (104062632, true), (104460116, false), (104857600, false), (108789760, false), (110755840, true), (111738880, true), (112230400, false), (112721920, true), (113541120, false), (114360320, false), (115998720, false)] 115998720 = true := by decide
private theorem h153_c2 : checkCells p153 115998720 [(116817920, false), (117637120, false), (118456320, true), (118865920, false), (119275520, false), (119930880, false), (120586240, false), (121896960, false), (122552320, false), (123207680, false), (123535360, false), (123863040, false)] 123863040 = true := by decide
private theorem h153_c3 : checkCells p153 123863040 [(124190720, true), (124354560, false), (124518400, false), (124928000, false), (125337600, false), (126156800, false), (126566400, false), (126976000, false), (127385600, true), (127590400, false), (127692800, false), (127795200, false)] 127795200 = true := by decide
private theorem h153_c4 : checkCells p153 127795200 [(128040960, false), (128286720, false), (128778240, false), (129269760, false), (129515520, false), (129638400, false), (129699840, false), (129761280, false), (129957888, false), (130154496, false), (130351104, false), (130449408, false)] 130449408 = true := by decide
private theorem h153_c5 : checkCells p153 130449408 [(130498560, false), (130547712, true), (130596864, true), (130646016, false), (130744320, false), (130842624, false), (130940928, false), (131006464, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_153 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3088384 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3101696 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((106496 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((48128 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((96256 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h153_hdr h153_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h153_hdr h153_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h153_hdr h153_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h153_hdr h153_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h153_hdr h153_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h153_hdr h153_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h153_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p180 : LeafParams :=
  ⟨240123904, 3194880, 3248128, 0, 106496, 0, 48128, 343993, 566555, 50, [(104857600, 112721920, 156113), (112721920, 119275520, 259771), (119275520, 124518400, 385175), (124518400, 127795200, 566621), (127795200, 129761280, 823132), (129761280, 130547712, 1329830), (130547712, 130940928, 1500243), (130940928, 131072000, 12648271)]⟩
private theorem h180_hdr : checkLeafHeader p180 = true := by decide
private theorem h180_c0 : checkCells p180 (-131072000) [((-126876160), false), ((-122680320), false), ((-114288640), false), ((-97505280), false), ((-63938560), false), (3194880, false), (3248128, false), (54052864, false), (79455232, false), (92156416, false), (98507008, false), (101682304, false)] 101682304 = true := by decide
private theorem h180_c1 : checkCells p180 101682304 [(103269952, false), (104063776, false), (104460688, false), (104857600, false), (108789760, false), (110755840, false), (111738880, false), (112230400, false), (112721920, false), (114360320, false), (115998720, false), (116817920, false)] 116817920 = true := by decide
private theorem h180_c2 : checkCells p180 116817920 [(117637120, false), (118456320, false), (118865920, false), (119275520, false), (119930880, false), (120586240, false), (121896960, false), (122552320, false), (123207680, false), (123535360, false), (123863040, false), (124190720, false)] 124190720 = true := by decide
private theorem h180_c3 : checkCells p180 124190720 [(124518400, true), (124928000, false), (125337600, false), (126156800, false), (126566400, false), (126976000, false), (127385600, true), (127590400, false), (127692800, false), (127795200, false), (128040960, false), (128286720, false)] 128286720 = true := by decide
private theorem h180_c4 : checkCells p180 128286720 [(128778240, false), (129024000, false), (129269760, true), (129392640, true), (129515520, true), (129638400, true), (129699840, false), (129761280, false), (129957888, false), (130154496, false), (130351104, false), (130547712, false)] 130547712 = true := by decide
private theorem h180_c5 : checkCells p180 130547712 [(130744320, false), (130842624, false), (130891776, false), (130916352, true), (130940928, false), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_180 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3194880 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3248128 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((106496 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((48128 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h180_hdr h180_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h180_hdr h180_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h180_hdr h180_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h180_hdr h180_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h180_hdr h180_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h180_hdr h180_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h180_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p203 : LeafParams :=
  ⟨240123904, 3381248, 3394560, 0, 106496, 0, 48128, 344617, 566033, 50, [(104857600, 112721920, 155348), (112721920, 119275520, 258412), (119275520, 124518400, 386697), (124518400, 127795200, 565499), (127795200, 129761280, 822504), (129761280, 130547712, 1329185), (130547712, 130940928, 1499515), (130940928, 131072000, 12642333)]⟩
private theorem h203_hdr : checkLeafHeader p203 = true := by decide
private theorem h203_c0 : checkCells p203 (-131072000) [((-126870336), false), ((-122668672), false), ((-114265344), false), ((-97458688), false), ((-63845376), false), (3381248, false), (3394560, false), (54126080, false), (79491840, false), (92174720, false), (98516160, false), (101686880, false)] 101686880 = true := by decide
private theorem h203_c1 : checkCells p203 101686880 [(103272240, false), (104857600, true), (108789760, false), (110755840, false), (111738880, false), (112230400, false), (112721920, false), (114360320, false), (115998720, false), (116817920, false), (117637120, false), (118456320, false)] 118456320 = true := by decide
private theorem h203_c2 : checkCells p203 118456320 [(118865920, false), (119275520, false), (119930880, false), (120586240, false), (121896960, false), (122552320, false), (123207680, false), (123863040, false), (124190720, false), (124518400, false), (124928000, false), (125337600, false)] 125337600 = true := by decide
private theorem h203_c3 : checkCells p203 125337600 [(126156800, false), (126976000, true), (127385600, false), (127590400, false), (127795200, false), (128040960, false), (128286720, false), (128778240, false), (129024000, false), (129269760, false), (129392640, false), (129515520, false)] 129515520 = true := by decide
private theorem h203_c4 : checkCells p203 129515520 [(129638400, false), (129699840, false), (129761280, false), (129957888, false), (130154496, false), (130351104, false), (130547712, false), (130744320, false), (130842624, false), (130891776, false), (130916352, false), (130940928, false)] 130940928 = true := by decide
private theorem h203_c5 : checkCells p203 130940928 [(131072000, false)] 131072000 = true := by decide
theorem s2_leaf_203 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3381248 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3394560 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((106496 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((48128 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h203_hdr h203_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h203_hdr h203_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h203_hdr h203_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h203_hdr h203_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h203_hdr h203_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h203_hdr h203_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h203_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p254 : LeafParams :=
  ⟨240123904, 2981888, 3194880, 0, 212992, 770048, 1155072, 345642, 560232, 21309, [(104857600, 112721920, 151566), (112721920, 119275520, 248996), (119275520, 124518400, 371937), (124518400, 127795200, 586505), (127795200, 129761280, 869315), (129761280, 130547712, 869315), (130547712, 130940928, 869315), (130940928, 131072000, 869315)]⟩
private theorem h254_hdr : checkLeafHeader p254 = true := by decide
private theorem h254_c0 : checkCells p254 (-131072000) [((-128977408), true), ((-126882816), false), ((-122693632), false), ((-114315264), false), ((-97558528), false), ((-64045056), false), (2981888, false), (3194880, false), (54026240, false), (79441920, false), (92149760, false), (98503680, false)] 98503680 = true := by decide
private theorem h254_c1 : checkCells p254 98503680 [(101680640, false), (103269120, false), (104063360, true), (104460480, true), (104857600, true), (108789760, false), (110755840, false), (111247360, false), (111738880, true), (112230400, true), (112721920, true), (114360320, true)] 114360320 = true := by decide
private theorem h254_c2 : checkCells p254 114360320 [(115998720, false), (117637120, false), (118046720, false), (118456320, true), (118865920, true), (119275520, true), (120586240, true), (121896960, false), (123207680, false), (123371520, true), (123535360, true), (123863040, true)] 123863040 = true := by decide
private theorem h254_c3 : checkCells p254 123863040 [(124518400, true), (125337600, false), (126156800, false), (126566400, false), (126771200, true), (126976000, true), (127180800, true), (127385600, true), (127590400, true), (127795200, false), (128286720, false), (128778240, false)] 128778240 = true := by decide
private theorem h254_c4 : checkCells p254 128778240 [(129269760, false), (129515520, false), (129638400, false), (129761280, true), (129859584, true), (129957888, true), (130056192, true), (130105344, true), (130154496, true), (130179072, true), (130203648, true), (130228224, true)] 130228224 = true := by decide
private theorem h254_c5 : checkCells p254 130228224 [(130252800, true), (130301952, true), (130351104, true), (130400256, true), (130449408, true), (130547712, true), (130646016, false), (130744320, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_254 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((2981888 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3194880 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((212992 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((770048 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((1155072 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h254_hdr h254_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h254_hdr h254_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h254_hdr h254_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h254_hdr h254_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h254_hdr h254_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h254_hdr h254_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h254_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p275 : LeafParams :=
  ⟨240123904, 1703936, 2129920, 0, 425984, 1540096, 2310144, 286959, 636070, 26237, [(112721920, 119275520, 175941), (119275520, 124518400, 333208), (124518400, 127795200, 517123), (127795200, 129761280, 627221), (129761280, 130547712, 627221), (130547712, 130940928, 627221), (130940928, 131072000, 627221)]⟩
private theorem h275_hdr : checkLeafHeader p275 = true := by decide
private theorem h275_c0 : checkCells p275 (-131072000) [((-126922752), true), ((-122773504), false), ((-114475008), false), ((-97878016), false), ((-64684032), false), (1703936, false), (2129920, false), (57425920, false), (85073920, false), (98897920, false), (105809920, false), (109265920, false)] 109265920 = true := by decide
private theorem h275_c1 : checkCells p275 109265920 [(110993920, true), (111857920, true), (112721920, true), (115998720, false), (116817920, false), (117637120, true), (118456320, true), (119275520, false), (121896960, false), (122552320, true), (123207680, true), (123863040, true)] 123863040 = true := by decide
private theorem h275_c2 : checkCells p275 123863040 [(124518400, true), (125337600, false), (126156800, true), (126976000, true), (127385600, true), (127590400, true), (127795200, true), (128040960, true), (128286720, true), (128778240, true), (129024000, true), (129269760, true)] 129269760 = true := by decide
private theorem h275_c3 : checkCells p275 129269760 [(129392640, true), (129515520, true), (129638400, true), (129699840, true), (129761280, true), (129810432, true), (129859584, true), (129957888, true), (130154496, true), (130351104, false), (130547712, false), (130940928, false)] 130940928 = true := by decide
private theorem h275_c4 : checkCells p275 130940928 [(131072000, false)] 131072000 = true := by decide
theorem s2_leaf_275 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((1703936 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((2129920 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((425984 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((1540096 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((2310144 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h275_hdr h275_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h275_hdr h275_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h275_hdr h275_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h275_hdr h275_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h275_hdr h275_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h275_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (hc4)))))

private def p310 : LeafParams :=
  ⟨240123904, 0, 1703936, 0, 1703936, 4620288, 6160384, 281630, 630064, 49687, [(112721920, 119275520, 231998), (119275520, 124518400, 300202), (124518400, 127795200, 300202), (127795200, 129761280, 300202), (129761280, 130547712, 300202), (130547712, 130940928, 300202), (130940928, 131072000, 300202)]⟩
private theorem h310_hdr : checkLeafHeader p310 = true := by decide
private theorem h310_c0 : checkCells p310 (-131072000) [((-126976000), true), ((-122880000), false), ((-114688000), false), ((-98304000), false), ((-65536000), false), (0, false), (1703936, false), (57212928, false), (84967424, false), (98844672, false), (105783296, false), (109252608, true)] 109252608 = true := by decide
private theorem h310_c1 : checkCells p310 109252608 [(110987264, true), (111854592, true), (112721920, true), (112926720, false), (113029120, false), (113131520, true), (113541120, true), (114360320, true), (115998720, false), (119275520, true), (121896960, true), (123207680, false)] 123207680 = true := by decide
private theorem h310_c2 : checkCells p310 123207680 [(124518400, true), (125337600, true), (126156800, true), (126566400, true), (126976000, true), (127385600, true), (127590400, true), (127795200, true), (128040960, true), (128286720, true), (128778240, true), (129761280, false)] 129761280 = true := by decide
private theorem h310_c3 : checkCells p310 129761280 [(130547712, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_310 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((1703936 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((1703936 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((4620288 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((6160384 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h310_hdr h310_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h310_hdr h310_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h310_hdr h310_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h310_hdr h310_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h310_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (hc3))))

private def p319 : LeafParams :=
  ⟨240123904, 1703936, 3407872, 1703936, 3407872, 3080192, 4620288, 354480, 529026, 62710, [(104857600, 112721920, 160202), (112721920, 119275520, 259410), (119275520, 124518400, 346685), (124518400, 127795200, 346685), (127795200, 129761280, 346685), (129761280, 130547712, 346685), (130547712, 130940928, 346685), (130940928, 131072000, 346685)]⟩
private theorem h319_hdr : checkLeafHeader p319 = true := by decide
private theorem h319_c0 : checkCells p319 (-131072000) [((-126922752), true), ((-122773504), true), ((-114475008), false), ((-97878016), false), ((-64684032), false), (1703936, false), (3407872, false), (54132736, false), (79495168, false), (92176384, false), (98516992, false), (101687296, true)] 101687296 = true := by decide
private theorem h319_c1 : checkCells p319 101687296 [(103272448, true), (104065024, true), (104857600, true), (106823680, true), (107806720, false), (108789760, true), (110755840, true), (112721920, true), (114360320, true), (115179520, true), (115998720, true), (117637120, true)] 117637120 = true := by decide
private theorem h319_c2 : checkCells p319 117637120 [(119275520, true), (120586240, true), (121896960, false), (123207680, true), (124518400, true), (125337600, true), (126156800, true), (126976000, true), (127385600, true), (127795200, true), (127918080, true), (128040960, true)] 128040960 = true := by decide
private theorem h319_c3 : checkCells p319 128040960 [(128286720, true), (128532480, true), (128778240, true), (129024000, true), (129269760, true), (129515520, true), (129761280, true), (129957888, true), (130154496, true), (130351104, true), (130547712, true), (130744320, true)] 130744320 = true := by decide
private theorem h319_c4 : checkCells p319 130744320 [(130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_319 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((1703936 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3407872 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((1703936 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((3407872 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((3080192 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((4620288 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h319_hdr h319_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h319_hdr h319_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h319_hdr h319_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h319_hdr h319_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h319_hdr h319_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h319_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (hc4)))))

private def p338 : LeafParams :=
  ⟨240123904, 3421184, 3434496, 0, 106496, 48128, 96256, 344997, 565256, 12312, [(104857600, 112721920, 154613), (112721920, 119275520, 255754), (119275520, 124518400, 386340), (124518400, 127795200, 543991), (127795200, 129761280, 842476), (129761280, 130547712, 1273897), (130547712, 130940928, 1509202), (130940928, 131072000, 1509202)]⟩
private theorem h338_hdr : checkLeafHeader p338 = true := by decide
private theorem h338_c0 : checkCells p338 (-131072000) [((-126869088), false), ((-122666176), false), ((-114260352), false), ((-97448704), false), ((-63825408), false), (3421184, false), (3434496, false), (54146048, false), (79501824, false), (92179712, false), (98518656, false), (101688128, false)] 101688128 = true := by decide
private theorem h338_c1 : checkCells p338 101688128 [(103272864, false), (104065232, false), (104857600, true), (108789760, false), (110755840, false), (111738880, false), (112230400, false), (112721920, false), (113541120, false), (114360320, false), (115998720, false), (116817920, false)] 116817920 = true := by decide
private theorem h338_c2 : checkCells p338 116817920 [(117637120, false), (118456320, false), (118865920, false), (119275520, false), (119930880, false), (120586240, false), (121896960, false), (122552320, false), (123207680, false), (123863040, true), (124190720, false), (124354560, false)] 124354560 = true := by decide
private theorem h338_c3 : checkCells p338 124354560 [(124518400, false), (124928000, false), (125337600, false), (126156800, false), (126566400, false), (126976000, false), (127385600, false), (127590400, false), (127795200, true), (128286720, true), (128778240, false), (129269760, false)] 129269760 = true := by decide
private theorem h338_c4 : checkCells p338 129269760 [(129515520, false), (129638400, false), (129761280, true), (129957888, false), (130154496, false), (130351104, false), (130449408, false), (130498560, false), (130547712, false), (130596864, false), (130646016, false), (130744320, false)] 130744320 = true := by decide
private theorem h338_c5 : checkCells p338 130744320 [(130842624, false), (130940928, false), (131006464, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_338 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3421184 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3434496 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((106496 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((48128 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((96256 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h338_hdr h338_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h338_hdr h338_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h338_hdr h338_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h338_hdr h338_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h338_hdr h338_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h338_hdr h338_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h338_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p353 : LeafParams :=
  ⟨240123904, 3514368, 3540992, 0, 106496, 0, 192512, 346199, 563615, 12456, [(104857600, 112721920, 154936), (112721920, 119275520, 254549), (119275520, 124518400, 386609), (124518400, 127795200, 537934), (127795200, 129761280, 859186), (129761280, 130547712, 1293149), (130547712, 130940928, 1536801), (130940928, 131072000, 1536801)]⟩
private theorem h353_hdr : checkLeafHeader p353 = true := by decide
private theorem h353_c0 : checkCells p353 (-131072000) [((-128969088), true), ((-126866176), false), ((-122660352), false), ((-114248704), false), ((-97425408), false), ((-63778816), false), (3514368, false), (3540992, false), (54199296, false), (79528448, false), (92193024, false), (98525312, false)] 98525312 = true := by decide
private theorem h353_c1 : checkCells p353 98525312 [(101691456, false), (102482992, false), (103274528, false), (103670296, true), (104066064, true), (104461832, true), (104659716, false), (104857600, false), (108789760, false), (109772800, false), (110755840, true), (111247360, true)] 111247360 = true := by decide
private theorem h353_c2 : checkCells p353 111247360 [(111738880, true), (112230400, true), (112476160, true), (112721920, true), (113541120, true), (114360320, false), (115998720, false), (116817920, true), (117227520, true), (117637120, true), (118046720, true), (118456320, true)] 118456320 = true := by decide
private theorem h353_c3 : checkCells p353 118456320 [(118865920, true), (119070720, false), (119275520, true), (119930880, true), (120586240, false), (121896960, false), (122552320, false), (123207680, true), (123535360, true), (123863040, true), (124190720, true), (124272640, false)] 124272640 = true := by decide
private theorem h353_c4 : checkCells p353 124272640 [(124354560, true), (124518400, true), (124723200, true), (124928000, false), (125337600, false), (126156800, false), (126566400, false), (126976000, true), (127385600, true), (127590400, false), (127692800, true), (127795200, true)] 127795200 = true := by decide
private theorem h353_c5 : checkCells p353 127795200 [(128040960, false), (128286720, false), (128778240, false), (129269760, false), (129515520, false), (129576960, true), (129638400, true), (129699840, true), (129761280, false), (129957888, true), (130154496, false), (130351104, false)] 130351104 = true := by decide
private theorem h353_c6 : checkCells p353 130351104 [(130400256, true), (130449408, true), (130473984, true), (130486272, true), (130492416, true), (130498560, true), (130504704, true), (130510848, true), (130516992, true), (130523136, true), (130529280, true), (130535424, true)] 130535424 = true := by decide
private theorem h353_c7 : checkCells p353 130535424 [(130547712, true), (130560000, true), (130572288, true), (130596864, true), (130646016, true), (130695168, true), (130719744, true), (130744320, true), (130768896, true), (130793472, true), (130818048, true), (130842624, true)] 130842624 = true := by decide
private theorem h353_c8 : checkCells p353 130842624 [(130867200, false), (130891776, false), (130940928, false), (131006464, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_353 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3514368 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3540992 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((106496 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((192512 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h353_hdr h353_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h353_hdr h353_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h353_hdr h353_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h353_hdr h353_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h353_hdr h353_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h353_hdr h353_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc6 := checkCells_cons_sound h353_hdr h353_c6 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc7 := checkCells_cons_sound h353_hdr h353_c7 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc8 := checkCells_cons_sound h353_hdr h353_c8 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h353_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (intervalNeg_trans hc5 (intervalNeg_trans hc6 (intervalNeg_trans hc7 (hc8)))))))))

private def p357 : LeafParams :=
  ⟨240123904, 3407872, 3514368, 0, 106496, 192512, 385024, 346141, 562851, 12742, [(104857600, 112721920, 154753), (112721920, 119275520, 254111), (119275520, 124518400, 381171), (124518400, 127795200, 539027), (127795200, 129761280, 876602), (129761280, 130547712, 1347357), (130547712, 130940928, 1579817), (130940928, 131072000, 1579817)]⟩
private theorem h357_hdr : checkLeafHeader p357 = true := by decide
private theorem h357_c0 : checkCells p357 (-131072000) [((-126869504), true), ((-122667008), false), ((-114262016), false), ((-97452032), false), ((-63832064), false), (3407872, false), (3514368, false), (54185984, false), (79521792, false), (92189696, false), (98523648, false), (101690624, false)] 101690624 = true := by decide
private theorem h357_c1 : checkCells p357 101690624 [(103274112, false), (104065856, false), (104461728, false), (104857600, true), (108789760, false), (110755840, true), (111738880, false), (112230400, false), (112476160, true), (112721920, true), (113541120, false), (114360320, false)] 114360320 = true := by decide
private theorem h357_c2 : checkCells p357 114360320 [(115998720, false), (116817920, false), (117637120, false), (118456320, false), (118865920, false), (119070720, true), (119275520, false), (119930880, false), (120586240, false), (121896960, false), (123207680, false), (123863040, false)] 123863040 = true := by decide
private theorem h357_c3 : checkCells p357 123863040 [(124026880, false), (124190720, true), (124354560, true), (124518400, false), (124928000, false), (125337600, false), (126156800, false), (126976000, false), (127385600, false), (127590400, true), (127795200, false), (128286720, false)] 128286720 = true := by decide
private theorem h357_c4 : checkCells p357 128286720 [(128778240, false), (129269760, false), (129392640, true), (129515520, true), (129638400, true), (129761280, true), (129957888, false), (130154496, false), (130351104, true), (130449408, true), (130498560, true), (130523136, true)] 130523136 = true := by decide
private theorem h357_c5 : checkCells p357 130523136 [(130547712, true), (130572288, true), (130596864, false), (130646016, true), (130695168, true), (130744320, true), (130793472, true), (130818048, false), (130842624, false), (130891776, false), (130940928, false), (131006464, false)] 131006464 = true := by decide
private theorem h357_c6 : checkCells p357 131006464 [(131072000, false)] 131072000 = true := by decide
theorem s2_leaf_357 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3407872 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3514368 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((106496 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((192512 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((385024 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h357_hdr h357_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h357_hdr h357_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h357_hdr h357_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h357_hdr h357_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h357_hdr h357_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h357_hdr h357_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc6 := checkCells_cons_sound h357_hdr h357_c6 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h357_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (intervalNeg_trans hc5 (hc6)))))))

private def p365 : LeafParams :=
  ⟨240123904, 3620864, 3727360, 106496, 212992, 0, 192512, 347233, 562098, 14645, [(104857600, 112721920, 155108), (112721920, 119275520, 254165), (119275520, 124518400, 383497), (124518400, 127795200, 533507), (127795200, 129761280, 833857), (129761280, 130547712, 1189844), (130547712, 130940928, 1421239), (130940928, 131072000, 1421239)]⟩
private theorem h365_hdr : checkLeafHeader p365 = true := by decide
private theorem h365_c0 : checkCells p365 (-131072000) [((-126862848), true), ((-122653696), false), ((-114235392), false), ((-97398784), false), ((-63725568), false), (3620864, false), (3727360, false), (54292480, false), (79575040, false), (92216320, false), (98536960, false), (101697280, false)] 101697280 = true := by decide
private theorem h365_c1 : checkCells p365 101697280 [(102487360, false), (103277440, false), (103672480, true), (104067520, true), (104462560, true), (104660080, false), (104857600, false), (108789760, false), (109772800, false), (110755840, true), (111247360, true), (111738880, true)] 111738880 = true := by decide
private theorem h365_c2 : checkCells p365 111738880 [(112230400, true), (112476160, false), (112721920, true), (113541120, true), (114360320, false), (115998720, false), (116817920, false), (117637120, true), (118456320, true), (118865920, true), (119070720, false), (119275520, false)] 119275520 = true := by decide
private theorem h365_c3 : checkCells p365 119275520 [(119930880, false), (120586240, false), (121896960, false), (122552320, false), (123207680, false), (123863040, true), (124190720, true), (124272640, false), (124354560, true), (124518400, true), (124928000, true), (125337600, false)] 125337600 = true := by decide
private theorem h365_c4 : checkCells p365 125337600 [(126156800, false), (126976000, true), (127385600, false), (127590400, false), (127692800, true), (127795200, false), (128286720, true), (128778240, false), (129269760, false), (129515520, false), (129638400, true), (129761280, true)] 129761280 = true := by decide
private theorem h365_c5 : checkCells p365 129761280 [(129957888, true), (130154496, false), (130351104, false), (130449408, true), (130498560, true), (130523136, true), (130547712, true), (130572288, true), (130596864, false), (130646016, false), (130744320, true), (130793472, true)] 130793472 = true := by decide
private theorem h365_c6 : checkCells p365 130793472 [(130842624, true), (130867200, false), (130891776, false), (130916352, false), (130940928, false), (130973696, false), (131006464, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_365 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3620864 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3727360 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((106496 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((212992 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((192512 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h365_hdr h365_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h365_hdr h365_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h365_hdr h365_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h365_hdr h365_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h365_hdr h365_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h365_hdr h365_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc6 := checkCells_cons_sound h365_hdr h365_c6 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h365_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (intervalNeg_trans hc5 (hc6)))))))

private def p451 : LeafParams :=
  ⟨240123904, 4259840, 4685824, 212992, 425984, 385024, 770048, 351987, 554484, 21305, [(104857600, 112721920, 151407), (112721920, 119275520, 251314), (119275520, 124518400, 366996), (124518400, 127795200, 541322), (127795200, 129761280, 807563), (129761280, 130547712, 1024704), (130547712, 130940928, 1024704), (130940928, 131072000, 1024704)]⟩
private theorem h451_hdr : checkLeafHeader p451 = true := by decide
private theorem h451_c0 : checkCells p451 (-131072000) [((-126842880), true), ((-122613760), false), ((-114155520), false), ((-97239040), false), ((-63406080), false), (4259840, false), (4685824, false), (54771712, false), (79814656, false), (92336128, false), (98596864, false), (101727232, false)] 101727232 = true := by decide
private theorem h451_c1 : checkCells p451 101727232 [(103292416, false), (104857600, true), (108789760, false), (110755840, false), (111738880, false), (112230400, true), (112721920, true), (114360320, true), (115998720, false), (117637120, false), (118456320, false), (118865920, true)] 118865920 = true := by decide
private theorem h451_c2 : checkCells p451 118865920 [(119275520, true), (120586240, true), (121896960, false), (123207680, false), (123535360, false), (123863040, true), (124190720, true), (124518400, false), (125337600, false), (126156800, false), (126976000, false), (127385600, true)] 127385600 = true := by decide
private theorem h451_c3 : checkCells p451 127385600 [(127795200, true), (128286720, false), (128778240, false), (129024000, true), (129269760, true), (129392640, true), (129515520, true), (129576960, true), (129638400, true), (129699840, true), (129761280, true), (129859584, true)] 129859584 = true := by decide
private theorem h451_c4 : checkCells p451 129859584 [(129957888, false), (130154496, false), (130351104, true), (130449408, true), (130547712, true), (130596864, true), (130646016, true), (130744320, true), (130793472, false), (130842624, false), (130940928, false), (131006464, false)] 131006464 = true := by decide
private theorem h451_c5 : checkCells p451 131006464 [(131072000, false)] 131072000 = true := by decide
theorem s2_leaf_451 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((4259840 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((4685824 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((212992 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((425984 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((385024 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((770048 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h451_hdr h451_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h451_hdr h451_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h451_hdr h451_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h451_hdr h451_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h451_hdr h451_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h451_hdr h451_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h451_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p493 : LeafParams :=
  ⟨240123904, 4259840, 5111808, 425984, 851968, 770048, 1540096, 382619, 506411, 31735, [(91750400, 104857600, 59171), (104857600, 112721920, 183040), (112721920, 119275520, 272581), (119275520, 124518400, 393747), (124518400, 127795200, 570758), (127795200, 129761280, 747497), (129761280, 130547712, 747497), (130547712, 130940928, 747497), (130940928, 131072000, 747497)]⟩
private theorem h493_hdr : checkLeafHeader p493 = true := by decide
private theorem h493_c0 : checkCells p493 (-131072000) [((-126842880), true), ((-122613760), true), ((-114155520), false), ((-97239040), false), ((-63406080), false), (4259840, false), (5111808, false), (48431104, false), (70090752, false), (91750400, false), (98304000, false), (101580800, false)] 101580800 = true := by decide
private theorem h493_c1 : checkCells p493 101580800 [(103219200, false), (104038400, true), (104857600, true), (108789760, true), (110755840, false), (111738880, true), (112721920, true), (114360320, true), (115998720, false), (117637120, false), (118456320, true), (119275520, true)] 119275520 = true := by decide
private theorem h493_c2 : checkCells p493 119275520 [(120586240, true), (121896960, false), (122552320, false), (123207680, true), (123863040, true), (124518400, true), (125337600, true), (126156800, false), (126566400, true), (126976000, true), (127385600, true), (127590400, true)] 127590400 = true := by decide
private theorem h493_c3 : checkCells p493 127590400 [(127795200, true), (128040960, true), (128286720, false), (128778240, false), (129269760, true), (129515520, true), (129761280, true), (129859584, true), (129957888, true), (130154496, true), (130252800, true), (130351104, true)] 130351104 = true := by decide
private theorem h493_c4 : checkCells p493 130351104 [(130449408, true), (130547712, true), (130596864, true), (130646016, true), (130744320, true), (130842624, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_493 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((4259840 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((5111808 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((425984 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((851968 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((770048 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((1540096 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h493_hdr h493_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h493_hdr h493_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h493_hdr h493_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h493_hdr h493_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h493_hdr h493_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h493_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (hc4)))))

private def p504 : LeafParams :=
  ⟨240123904, 3407872, 4259840, 0, 851968, 2310144, 3080192, 357286, 538388, 37606, [(104857600, 112721920, 156717), (112721920, 119275520, 268363), (119275520, 124518400, 410091), (124518400, 127795200, 549904), (127795200, 129761280, 549904), (129761280, 130547712, 549904), (130547712, 130940928, 549904), (130940928, 131072000, 549904)]⟩
private theorem h504_hdr : checkLeafHeader p504 = true := by decide
private theorem h504_c0 : checkCells p504 (-131072000) [((-122667008), true), ((-114262016), false), ((-97452032), false), ((-63832064), false), (3407872, false), (4259840, false), (54558720, false), (79708160, false), (92282880, false), (98570240, false), (101713920, false), (104857600, true)] 104857600 = true := by decide
private theorem h504_c1 : checkCells p504 104857600 [(108789760, false), (110755840, true), (112721920, true), (115998720, true), (117637120, true), (119275520, true), (120586240, false), (121241600, false), (121896960, true), (123207680, true), (123863040, true), (124518400, true)] 124518400 = true := by decide
private theorem h504_c2 : checkCells p504 124518400 [(125337600, true), (126156800, false), (126976000, false), (127795200, true), (128286720, true), (128778240, true), (129269760, true), (129515520, true), (129761280, false), (129957888, false), (130154496, false), (130547712, false)] 130547712 = true := by decide
private theorem h504_c3 : checkCells p504 130547712 [(130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_504 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3407872 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((4259840 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((851968 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((2310144 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((3080192 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h504_hdr h504_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h504_hdr h504_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h504_hdr h504_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h504_hdr h504_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h504_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (hc3))))

private def p527 : LeafParams :=
  ⟨240123904, 5111808, 5537792, 425984, 851968, 0, 385024, 409060, 473000, 716, [(91750400, 104857600, 91518), (104857600, 112721920, 259721), (112721920, 119275520, 288217), (119275520, 124518400, 425783), (124518400, 127795200, 457088), (127795200, 129761280, 457088), (129761280, 130547712, 4276385), (130547712, 130940928, 4276385), (130940928, 131072000, 4276385)]⟩
private theorem h527_hdr : checkLeafHeader p527 = true := by decide
private theorem h527_c0 : checkCells p527 (-131072000) [((-122560512), true), ((-114049024), false), ((-97026048), false), ((-62980096), false), (5111808, false), (5537792, false), (48644096, false), (70197248, false), (80973824, false), (91750400, false), (98304000, false), (99942400, false)] 99942400 = true := by decide
private theorem h527_c1 : checkCells p527 99942400 [(101580800, true), (103219200, true), (104038400, true), (104857600, true), (108789760, false), (110755840, false), (112721920, false), (115998720, true), (117637120, false), (118456320, false), (119275520, true), (120586240, true)] 120586240 = true := by decide
private theorem h527_c2 : checkCells p527 120586240 [(121896960, false), (123207680, false), (123863040, false), (124190720, false), (124518400, false), (124928000, true), (125337600, false), (126156800, false), (126976000, false), (127795200, false), (128778240, false), (129269760, false)] 129269760 = true := by decide
private theorem h527_c3 : checkCells p527 129269760 [(129331200, false), (129392640, false), (129515520, false), (129761280, false), (130547712, false), (130940928, false), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_527 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((5111808 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((5537792 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((425984 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((851968 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((385024 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h527_hdr h527_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h527_hdr h527_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h527_hdr h527_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h527_hdr h527_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h527_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (hc3))))

private def p552 : LeafParams :=
  ⟨240123904, 3407872, 5111808, 3407872, 5111808, 0, 1540096, 375666, 509607, 0, [(91750400, 104857600, 47892), (104857600, 112721920, 163651), (112721920, 119275520, 168809), (119275520, 124518400, 168809), (124518400, 127795200, 555825), (127795200, 129761280, 2841208), (129761280, 130547712, 2841208), (130547712, 130940928, 2841208), (130940928, 131072000, 2841208)]⟩
private theorem h552_hdr : checkLeafHeader p552 = true := by decide
private theorem h552_c0 : checkCells p552 (-131072000) [((-114262016), true), ((-97452032), false), ((-63832064), false), (3407872, false), (5111808, false), (48431104, false), (70090752, false), (91750400, false), (98304000, false), (101580800, false), (104857600, false), (108789760, false)] 108789760 = true := by decide
private theorem h552_c1 : checkCells p552 108789760 [(112721920, true), (115998720, true), (119275520, false), (121896960, false), (124518400, false), (126156800, false), (126976000, true), (127795200, false), (129761280, false), (130547712, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_552 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3407872 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((5111808 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((3407872 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((5111808 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((1540096 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h552_hdr h552_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h552_hdr h552_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h552_hdr hbR (intervalNeg_trans hc0 (hc1))

private def p556 : LeafParams :=
  ⟨240123904, 5111808, 6815744, 3407872, 5111808, 1540096, 3080192, 404427, 459733, 4803, [(91750400, 104857600, 45783), (104857600, 112721920, 69909), (112721920, 119275520, 69909), (119275520, 124518400, 479820), (124518400, 127795200, 1991501), (127795200, 129761280, 1991501), (129761280, 130547712, 1991501), (130547712, 130940928, 1991501), (130940928, 131072000, 1991501)]⟩
private theorem h556_hdr : checkLeafHeader p556 = true := by decide
private theorem h556_c0 : checkCells p556 (-131072000) [((-114049024), true), ((-97026048), false), ((-62980096), false), (5111808, false), (6815744, false), (49283072, false), (70516736, false), (91750400, false), (98304000, false), (104857600, true), (108789760, false), (112721920, false)] 112721920 = true := by decide
private theorem h556_c1 : checkCells p556 112721920 [(115998720, false), (119275520, false), (120586240, false), (121241600, false), (121896960, true), (124518400, false), (127795200, false), (129761280, false), (130547712, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_556 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((5111808 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((6815744 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((3407872 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((5111808 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((1540096 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((3080192 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h556_hdr h556_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h556_hdr h556_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h556_hdr hbR (intervalNeg_trans hc0 (hc1))

private def p596 : LeafParams :=
  ⟨240123904, 13631488, 17039360, 0, 3407872, 0, 3080192, 415073, 466074, 74017, [(91750400, 104857600, 645), (104857600, 112721920, 147115), (112721920, 119275520, 214034), (119275520, 124518400, 258607), (124518400, 127795200, 297990), (127795200, 129761280, 297990), (129761280, 130547712, 297990), (130547712, 130940928, 297990), (130940928, 131072000, 297990)]⟩
private theorem h596_hdr : checkLeafHeader p596 = true := by decide
private theorem h596_c0 : checkCells p596 (-131072000) [((-126550016), true), ((-122028032), true), ((-112984064), true), ((-94896128), true), ((-58720256), true), ((-22544384), false), (13631488, false), (17039360, false), (54394880, false), (73072640, false), (91750400, false), (98304000, false)] 98304000 = true := by decide
private theorem h596_c1 : checkCells p596 98304000 [(101580800, false), (104857600, true), (108789760, true), (110755840, true), (112721920, true), (114360320, true), (115998720, true), (117637120, true), (119275520, true), (120586240, true), (121896960, true), (123207680, true)] 123207680 = true := by decide
private theorem h596_c2 : checkCells p596 123207680 [(124518400, true), (125337600, true), (126156800, true), (127795200, true), (128778240, false), (129761280, false), (130547712, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_596 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((13631488 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((17039360 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((3407872 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((3080192 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h596_hdr h596_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h596_hdr h596_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h596_hdr h596_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h596_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (hc2)))

private def p624 : LeafParams :=
  ⟨240123904, 61341696, 68157440, 40894464, 47710208, 0, 6160384, 394805, 605195, 0, []⟩
private theorem h624_hdr : checkLeafHeader p624 = true := by decide
private theorem h624_c0 : checkCells p624 (-131072000) [(61341696, false), (68157440, false), (99614720, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_624 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((61341696 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((68157440 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((40894464 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((47710208 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((6160384 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h624_hdr h624_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h624_hdr hbR (hc0)

private def p630 : LeafParams :=
  ⟨240123904, 81788928, 95420416, 13631488, 20447232, 0, 6160384, 667929, 193210, 0, [(112721920, 119275520, 991863), (119275520, 124518400, 991863), (124518400, 127795200, 991863), (127795200, 129761280, 991863), (129761280, 130547712, 991863), (130547712, 130940928, 991863), (130940928, 131072000, 991863)]⟩
private theorem h630_hdr : checkLeafHeader p630 = true := by decide
private theorem h630_c0 : checkCells p630 (-131072000) [((-77856768), false), ((-24641536), false), (81788928, true), (95420416, false), (112721920, false), (119275520, false), (124518400, false), (127795200, false), (129761280, false), (130547712, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_630 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((81788928 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((95420416 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((13631488 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((20447232 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((6160384 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h630_hdr h630_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h630_hdr hbR (hc0)

end Erdos1038.Stage2Cert10
