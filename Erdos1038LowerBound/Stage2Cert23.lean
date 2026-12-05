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
# Stage 2 Pure-Kernel Leaf Certificates — Shard 23

Verifies 26 Stage-2 leaves (1398 adaptive `t`-cells) using pure-kernel `by decide`.
-/

@[expose] public section

open scoped Real
open Polynomial Erdos1038.Canonical Erdos1038.CellEval

namespace Erdos1038.Stage2Cert23

private def p39 : LeafParams :=
  ⟨240123904, 851968, 1277952, 1703936, 2555904, 770048, 1540096, 265539, 659947, 1542, [(112721920, 119275520, 40644), (119275520, 124518400, 40644), (124518400, 127795200, 472038), (127795200, 129761280, 2300548), (129761280, 130547712, 2300548), (130547712, 130940928, 2300548), (130940928, 131072000, 2300548)]⟩
private theorem h39_hdr : checkLeafHeader p39 = true := by decide
private theorem h39_c0 : checkCells p39 (-131072000) [((-122826752), true), ((-114581504), false), ((-98091008), false), ((-65110016), false), (851968, false), (1277952, false), (56999936, false), (84860928, false), (98791424, false), (105756672, false), (112721920, false), (115998720, false)] 115998720 = true := by decide
private theorem h39_c1 : checkCells p39 115998720 [(119275520, true), (121896960, true), (122552320, false), (123207680, false), (124518400, false), (126156800, false), (126208000, false), (126259200, true), (126361600, false), (126566400, false), (126976000, false), (127795200, false)] 127795200 = true := by decide
private theorem h39_c2 : checkCells p39 127795200 [(129761280, false), (130547712, false), (130940928, false), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_39 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((851968 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((1277952 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((1703936 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((2555904 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((770048 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((1540096 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h39_hdr h39_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h39_hdr h39_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h39_hdr h39_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h39_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (hc2)))

private def p62 : LeafParams :=
  ⟨240123904, 2449408, 2555904, 0, 106496, 0, 192512, 279402, 653623, 11097, [(112721920, 119275520, 167499), (119275520, 124518400, 311161), (124518400, 127795200, 458107), (127795200, 129761280, 752474), (129761280, 130547712, 1143840), (130547712, 130940928, 1363684), (130940928, 131072000, 1363684)]⟩
private theorem h62_hdr : checkLeafHeader p62 = true := by decide
private theorem h62_c0 : checkCells p62 (-131072000) [((-126899456), true), ((-122726912), false), ((-114381824), false), ((-97691648), false), ((-64311296), false), (2449408, false), (2555904, false), (57638912, false), (85180416, false), (98951168, false), (105836544, false), (109279232, false)] 109279232 = true := by decide
private theorem h62_c1 : checkCells p62 109279232 [(111000576, false), (111430912, false), (111861248, true), (112291584, true), (112506752, false), (112721920, true), (115998720, false), (116817920, false), (117637120, true), (118456320, true), (118865920, true), (119070720, false)] 119070720 = true := by decide
private theorem h62_c2 : checkCells p62 119070720 [(119275520, false), (120586240, true), (121896960, false), (123207680, true), (123863040, true), (124190720, false), (124354560, true), (124518400, true), (124928000, true), (125337600, false), (126156800, false), (126976000, true)] 126976000 = true := by decide
private theorem h62_c3 : checkCells p62 126976000 [(127385600, false), (127590400, false), (127692800, true), (127795200, false), (128286720, false), (128778240, false), (129269760, false), (129515520, false), (129638400, true), (129761280, true), (129957888, false), (130154496, false)] 130154496 = true := by decide
private theorem h62_c4 : checkCells p62 130154496 [(130351104, false), (130449408, true), (130498560, true), (130547712, true), (130572288, true), (130596864, false), (130646016, false), (130744320, true), (130793472, false), (130842624, false), (130891776, false), (130940928, false)] 130940928 = true := by decide
private theorem h62_c5 : checkCells p62 130940928 [(131006464, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_62 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((2449408 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((2555904 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((106496 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((192512 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h62_hdr h62_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h62_hdr h62_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h62_hdr h62_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h62_hdr h62_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h62_hdr h62_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h62_hdr h62_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h62_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p65 : LeafParams :=
  ⟨240123904, 2129920, 2342912, 212992, 425984, 0, 192512, 278348, 653913, 241, [(112721920, 119275520, 171773), (119275520, 124518400, 293253), (124518400, 127795200, 479797), (127795200, 129761280, 528663), (129761280, 130547712, 747611), (130547712, 130940928, 5692172), (130940928, 131072000, 5692172)]⟩
private theorem h65_hdr : checkLeafHeader p65 = true := by decide
private theorem h65_c0 : checkCells p65 (-131072000) [((-126909440), true), ((-122746880), false), ((-114421760), false), ((-97771520), false), ((-64471040), false), (2129920, false), (2342912, false), (57532416, false), (85127168, false), (98924544, false), (105823232, false), (109272576, false)] 109272576 = true := by decide
private theorem h65_c1 : checkCells p65 109272576 [(110997248, false), (112721920, true), (115998720, false), (117637120, false), (118456320, false), (118865920, false), (119275520, true), (120586240, true), (121896960, false), (122552320, false), (123207680, false), (123863040, false)] 123863040 = true := by decide
private theorem h65_c2 : checkCells p65 123863040 [(124190720, false), (124518400, true), (125337600, false), (126156800, false), (126976000, false), (127385600, false), (127590400, false), (127795200, true), (128040960, true), (128286720, false), (128778240, false), (129269760, false)] 129269760 = true := by decide
private theorem h65_c3 : checkCells p65 129269760 [(129761280, false), (130154496, false), (130351104, false), (130449408, true), (130547712, false), (130940928, false), (131006464, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_65 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((2129920 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((2342912 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((212992 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((425984 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((192512 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h65_hdr h65_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h65_hdr h65_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h65_hdr h65_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h65_hdr h65_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h65_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (hc3))))

private def p73 : LeafParams :=
  ⟨240123904, 2342912, 2555904, 212992, 425984, 385024, 770048, 282096, 647519, 18996, [(112721920, 119275520, 166407), (119275520, 124518400, 293787), (124518400, 127795200, 461866), (127795200, 129761280, 716776), (129761280, 130547712, 901991), (130547712, 130940928, 901991), (130940928, 131072000, 901991)]⟩
private theorem h73_hdr : checkLeafHeader p73 = true := by decide
private theorem h73_c0 : checkCells p73 (-131072000) [((-128987392), true), ((-126902784), false), ((-122733568), false), ((-114395136), false), ((-97718272), false), ((-64364544), false), (2342912, false), (2555904, false), (57638912, false), (85180416, false), (98951168, false), (105836544, false)] 105836544 = true := by decide
private theorem h73_c1 : checkCells p73 105836544 [(109279232, false), (111000576, false), (111861248, false), (112291584, true), (112721920, true), (115998720, false), (117637120, false), (118456320, false), (118865920, true), (119275520, true), (120586240, true), (121896960, false)] 121896960 = true := by decide
private theorem h73_c2 : checkCells p73 121896960 [(123207680, false), (123535360, false), (123699200, false), (123863040, true), (124190720, true), (124518400, true), (125337600, false), (126156800, false), (126976000, false), (127180800, true), (127385600, true), (127590400, true)] 127590400 = true := by decide
private theorem h73_c3 : checkCells p73 127590400 [(127795200, false), (128286720, false), (128778240, false), (129024000, true), (129269760, true), (129392640, true), (129515520, true), (129576960, true), (129638400, true), (129699840, true), (129761280, true), (129859584, true)] 129859584 = true := by decide
private theorem h73_c4 : checkCells p73 129859584 [(129957888, false), (130154496, true), (130351104, true), (130449408, true), (130498560, true), (130547712, true), (130572288, true), (130596864, true), (130621440, true), (130646016, true), (130670592, true), (130695168, true)] 130695168 = true := by decide
private theorem h73_c5 : checkCells p73 130695168 [(130719744, true), (130744320, true), (130768896, true), (130793472, true), (130818048, true), (130842624, false), (130891776, false), (130940928, false), (131006464, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_73 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((2342912 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((2555904 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((212992 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((425984 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((385024 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((770048 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h73_hdr h73_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h73_hdr h73_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h73_hdr h73_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h73_hdr h73_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h73_hdr h73_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h73_hdr h73_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h73_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p85 : LeafParams :=
  ⟨240123904, 2129920, 2555904, 0, 212992, 770048, 1155072, 282138, 646593, 18632, [(112721920, 119275520, 165682), (119275520, 124518400, 298218), (124518400, 127795200, 506720), (127795200, 129761280, 790253), (129761280, 130547712, 790253), (130547712, 130940928, 790253), (130940928, 131072000, 790253)]⟩
private theorem h85_hdr : checkLeafHeader p85 = true := by decide
private theorem h85_c0 : checkCells p85 (-131072000) [((-130031360), true), ((-128990720), false), ((-126909440), false), ((-122746880), false), ((-114421760), false), ((-97771520), false), ((-64471040), false), (2129920, false), (2555904, false), (57638912, false), (85180416, false), (98951168, false)] 98951168 = true := by decide
private theorem h85_c1 : checkCells p85 98951168 [(105836544, false), (109279232, false), (111000576, false), (111430912, false), (111646080, true), (111861248, true), (112076416, true), (112291584, true), (112721920, true), (115998720, false), (117637120, false), (118046720, false)] 118046720 = true := by decide
private theorem h85_c2 : checkCells p85 118046720 [(118097920, false), (118149120, true), (118251520, true), (118456320, true), (118865920, true), (119275520, true), (120586240, false), (121896960, false), (123207680, false), (123289600, false), (123330560, false), (123351040, false)] 123351040 = true := by decide
private theorem h85_c3 : checkCells p85 123351040 [(123371520, true), (123535360, true), (123863040, true), (124518400, true), (126156800, true), (126566400, false), (126668800, true), (126771200, true), (126976000, true), (127180800, true), (127385600, true), (127590400, true)] 127590400 = true := by decide
private theorem h85_c4 : checkCells p85 127590400 [(127795200, false), (128286720, false), (128778240, false), (129269760, false), (129515520, false), (129638400, false), (129761280, true), (129859584, true), (129957888, true), (130056192, true), (130154496, true), (130179072, true)] 130179072 = true := by decide
private theorem h85_c5 : checkCells p85 130179072 [(130203648, true), (130228224, true), (130240512, true), (130252800, true), (130265088, true), (130277376, true), (130289664, true), (130301952, true), (130314240, true), (130326528, true), (130351104, true), (130375680, true)] 130375680 = true := by decide
private theorem h85_c6 : checkCells p85 130375680 [(130400256, true), (130449408, true), (130498560, true), (130547712, false), (130596864, false), (130646016, false), (130744320, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_85 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((2129920 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((2555904 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((212992 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((770048 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((1155072 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h85_hdr h85_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h85_hdr h85_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h85_hdr h85_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h85_hdr h85_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h85_hdr h85_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h85_hdr h85_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc6 := checkCells_cons_sound h85_hdr h85_c6 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h85_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (intervalNeg_trans hc5 (hc6)))))))

private def p86 : LeafParams :=
  ⟨240123904, 2129920, 2555904, 212992, 425984, 770048, 1155072, 282564, 645523, 20627, [(112721920, 119275520, 164876), (119275520, 124518400, 293776), (124518400, 127795200, 490167), (127795200, 129761280, 761473), (129761280, 130547712, 761473), (130547712, 130940928, 761473), (130940928, 131072000, 761473)]⟩
private theorem h86_hdr : checkLeafHeader p86 = true := by decide
private theorem h86_c0 : checkCells p86 (-131072000) [((-126909440), true), ((-122746880), false), ((-114421760), false), ((-97771520), false), ((-64471040), false), (2129920, false), (2555904, false), (57638912, false), (85180416, false), (98951168, false), (105836544, false), (109279232, false)] 109279232 = true := by decide
private theorem h86_c1 : checkCells p86 109279232 [(111000576, false), (112721920, true), (115998720, false), (117637120, false), (118046720, false), (118456320, true), (119275520, true), (120586240, false), (121896960, false), (123207680, false), (123535360, true), (123863040, true)] 123863040 = true := by decide
private theorem h86_c2 : checkCells p86 123863040 [(124518400, true), (126156800, true), (126566400, false), (126976000, true), (127385600, true), (127795200, true), (128286720, false), (128778240, false), (129269760, false), (129515520, false), (129761280, true), (129957888, false)] 129957888 = true := by decide
private theorem h86_c3 : checkCells p86 129957888 [(130154496, true), (130351104, true), (130449408, true), (130498560, true), (130547712, true), (130572288, true), (130596864, true), (130646016, true), (130744320, false), (130842624, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_86 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((2129920 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((2555904 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((212992 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((425984 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((770048 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((1155072 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h86_hdr h86_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h86_hdr h86_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h86_hdr h86_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h86_hdr h86_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h86_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (hc3))))

private def p101 : LeafParams :=
  ⟨240123904, 2129920, 2555904, 1277952, 1703936, 770048, 1540096, 288563, 633213, 37389, [(112721920, 119275520, 161077), (119275520, 124518400, 281617), (124518400, 127795200, 398747), (127795200, 129761280, 461924), (129761280, 130547712, 461924), (130547712, 130940928, 461924), (130940928, 131072000, 461924)]⟩
private theorem h101_hdr : checkLeafHeader p101 = true := by decide
private theorem h101_c0 : checkCells p101 (-131072000) [((-130031360), true), ((-128990720), false), ((-126909440), false), ((-122746880), false), ((-114421760), false), ((-97771520), false), ((-64471040), false), (2129920, false), (2555904, false), (57638912, false), (85180416, false), (98951168, false)] 98951168 = true := by decide
private theorem h101_c1 : checkCells p101 98951168 [(105836544, false), (109279232, false), (111000576, false), (111430912, true), (111861248, true), (112291584, true), (112721920, true), (115998720, true), (117637120, false), (117841920, true), (118046720, true), (118456320, true)] 118456320 = true := by decide
private theorem h101_c2 : checkCells p101 118456320 [(118865920, true), (119275520, true), (120586240, true), (121896960, false), (122552320, false), (122880000, false), (123043840, true), (123207680, true), (123371520, true), (123535360, true), (123699200, true), (123863040, true)] 123863040 = true := by decide
private theorem h101_c3 : checkCells p101 123863040 [(124190720, true), (124518400, true), (125337600, true), (126156800, false), (126566400, true), (126976000, true), (127180800, true), (127283200, true), (127385600, true), (127436800, true), (127488000, true), (127539200, true)] 127539200 = true := by decide
private theorem h101_c4 : checkCells p101 127539200 [(127590400, true), (127641600, true), (127692800, true), (127744000, true), (127795200, true), (127856640, true), (127918080, true), (128040960, true), (128286720, true), (128532480, true), (128778240, true), (129024000, true)] 129024000 = true := by decide
private theorem h101_c5 : checkCells p101 129024000 [(129146880, true), (129269760, true), (129392640, true), (129454080, true), (129515520, true), (129546240, true), (129576960, true), (129607680, true), (129638400, true), (129669120, true), (129699840, true), (129730560, true)] 129730560 = true := by decide
private theorem h101_c6 : checkCells p101 129730560 [(129745920, true), (129761280, true), (129767424, true), (129773568, true), (129785856, true), (129810432, true), (129835008, true), (129859584, true), (129908736, true), (129957888, true), (130007040, true), (130056192, true)] 130056192 = true := by decide
private theorem h101_c7 : checkCells p101 130056192 [(130154496, true), (130252800, true), (130351104, true), (130449408, true), (130547712, true), (130646016, true), (130744320, true), (130940928, true), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_101 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((2129920 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((2555904 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((1277952 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((1703936 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((770048 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((1540096 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h101_hdr h101_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h101_hdr h101_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h101_hdr h101_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h101_hdr h101_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h101_hdr h101_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h101_hdr h101_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc6 := checkCells_cons_sound h101_hdr h101_c6 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc7 := checkCells_cons_sound h101_hdr h101_c7 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h101_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (intervalNeg_trans hc5 (intervalNeg_trans hc6 (hc7))))))))

private def p134 : LeafParams :=
  ⟨240123904, 2768896, 2981888, 212992, 425984, 385024, 577536, 343218, 564224, 20991, [(104857600, 112721920, 150963), (112721920, 119275520, 250860), (119275520, 124518400, 367406), (124518400, 127795200, 532038), (127795200, 129761280, 796689), (129761280, 130547712, 1001891), (130547712, 130940928, 1001891), (130940928, 131072000, 1001891)]⟩
private theorem h134_hdr : checkLeafHeader p134 = true := by decide
private theorem h134_c0 : checkCells p134 (-131072000) [((-126889472), true), ((-122706944), false), ((-114341888), false), ((-97611776), false), ((-64151552), false), (2768896, false), (2981888, false), (53919744, false), (79388672, false), (92123136, false), (98490368, false), (101673984, false)] 101673984 = true := by decide
private theorem h134_c1 : checkCells p134 101673984 [(103265792, false), (104061696, false), (104459648, true), (104857600, true), (108789760, false), (110755840, false), (111738880, false), (111984640, false), (112230400, true), (112721920, true), (113541120, false), (114360320, false)] 114360320 = true := by decide
private theorem h134_c2 : checkCells p134 114360320 [(115998720, false), (117637120, false), (118456320, false), (118661120, false), (118865920, true), (119275520, true), (119930880, false), (120586240, false), (121896960, false), (123207680, false), (123863040, false), (124190720, true)] 124190720 = true := by decide
private theorem h134_c3 : checkCells p134 124190720 [(124518400, true), (125337600, true), (126156800, false), (126976000, false), (127180800, false), (127385600, true), (127590400, true), (127795200, false), (128286720, false), (128778240, false), (129024000, false), (129269760, true)] 129269760 = true := by decide
private theorem h134_c4 : checkCells p134 129269760 [(129515520, true), (129638400, true), (129699840, true), (129761280, true), (129859584, true), (129957888, false), (130154496, false), (130351104, true), (130449408, true), (130498560, true), (130547712, true), (130572288, true)] 130572288 = true := by decide
private theorem h134_c5 : checkCells p134 130572288 [(130596864, true), (130646016, true), (130695168, true), (130744320, true), (130793472, false), (130842624, false), (130940928, false), (131006464, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_134 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((2768896 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((2981888 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((212992 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((425984 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((385024 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((577536 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h134_hdr h134_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h134_hdr h134_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h134_hdr h134_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h134_hdr h134_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h134_hdr h134_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h134_hdr h134_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h134_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p156 : LeafParams :=
  ⟨240123904, 3115008, 3128320, 0, 106496, 0, 48128, 343465, 567119, 50, [(104857600, 112721920, 155944), (112721920, 119275520, 259521), (119275520, 124518400, 385263), (124518400, 127795200, 566350), (127795200, 129761280, 822873), (129761280, 130547712, 1329468), (130547712, 130940928, 1499818), (130940928, 131072000, 12645089)]⟩
private theorem h156_hdr : checkLeafHeader p156 = true := by decide
private theorem h156_c0 : checkCells p156 (-131072000) [((-126878656), false), ((-122685312), false), ((-114298624), false), ((-97525248), false), ((-63978496), false), (3115008, false), (3128320, false), (53992960, false), (79425280, false), (92141440, false), (98499520, false), (101678560, false)] 101678560 = true := by decide
private theorem h156_c1 : checkCells p156 101678560 [(103268080, false), (104062840, false), (104460220, false), (104857600, false), (108789760, false), (110755840, false), (111738880, false), (112230400, false), (112721920, false), (114360320, false), (115998720, false), (116817920, false)] 116817920 = true := by decide
private theorem h156_c2 : checkCells p156 116817920 [(117637120, false), (118456320, false), (118865920, false), (119275520, false), (119930880, false), (120586240, false), (121896960, false), (122552320, false), (123207680, false), (123535360, false), (123863040, false), (124190720, false)] 124190720 = true := by decide
private theorem h156_c3 : checkCells p156 124190720 [(124518400, false), (124928000, false), (125337600, false), (126156800, false), (126566400, false), (126976000, false), (127385600, false), (127590400, false), (127795200, true), (128040960, false), (128286720, false), (128778240, false)] 128778240 = true := by decide
private theorem h156_c4 : checkCells p156 128778240 [(129024000, false), (129269760, true), (129392640, true), (129515520, true), (129638400, true), (129699840, false), (129761280, false), (129957888, false), (130154496, false), (130351104, false), (130547712, false), (130744320, false)] 130744320 = true := by decide
private theorem h156_c5 : checkCells p156 130744320 [(130842624, false), (130891776, false), (130916352, true), (130940928, false), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_156 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3115008 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3128320 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((106496 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((48128 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h156_hdr h156_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h156_hdr h156_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h156_hdr h156_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h156_hdr h156_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h156_hdr h156_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h156_hdr h156_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h156_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p162 : LeafParams :=
  ⟨240123904, 3154944, 3168256, 0, 106496, 0, 48128, 343640, 566953, 50, [(104857600, 112721920, 155857), (112721920, 119275520, 259368), (119275520, 124518400, 385459), (124518400, 127795200, 566234), (127795200, 129761280, 822823), (129761280, 130547712, 1329431), (130547712, 130940928, 1499779), (130940928, 131072000, 12644726)]⟩
private theorem h162_hdr : checkLeafHeader p162 = true := by decide
private theorem h162_c0 : checkCells p162 (-131072000) [((-126877408), false), ((-122682816), false), ((-114293632), false), ((-97515264), false), ((-63958528), false), (3154944, false), (3168256, false), (54012928, false), (79435264, false), (92146432, false), (98502016, false), (101679808, false)] 101679808 = true := by decide
private theorem h162_c1 : checkCells p162 101679808 [(103268704, false), (104063152, false), (104460376, false), (104857600, false), (108789760, false), (110755840, false), (111738880, false), (112230400, false), (112721920, false), (114360320, false), (115998720, false), (116817920, false)] 116817920 = true := by decide
private theorem h162_c2 : checkCells p162 116817920 [(117637120, false), (118456320, false), (118865920, false), (119275520, false), (119930880, false), (120586240, false), (121896960, false), (122552320, false), (123207680, false), (123863040, true), (124190720, false), (124518400, false)] 124518400 = true := by decide
private theorem h162_c3 : checkCells p162 124518400 [(124928000, false), (125337600, false), (126156800, false), (126566400, false), (126976000, false), (127385600, false), (127590400, false), (127795200, true), (128040960, false), (128286720, false), (128778240, false), (129024000, false)] 129024000 = true := by decide
private theorem h162_c4 : checkCells p162 129024000 [(129269760, true), (129392640, false), (129515520, true), (129638400, true), (129699840, false), (129761280, false), (129957888, false), (130154496, false), (130351104, false), (130547712, false), (130744320, false), (130842624, false)] 130842624 = true := by decide
private theorem h162_c5 : checkCells p162 130842624 [(130891776, false), (130916352, false), (130940928, false), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_162 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3154944 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3168256 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((106496 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((48128 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h162_hdr h162_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h162_hdr h162_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h162_hdr h162_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h162_hdr h162_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h162_hdr h162_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h162_hdr h162_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h162_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p173 : LeafParams :=
  ⟨240123904, 3141632, 3168256, 106496, 212992, 0, 96256, 344261, 565655, 150, [(104857600, 112721920, 155650), (112721920, 119275520, 260123), (119275520, 124518400, 378499), (124518400, 127795200, 551260), (127795200, 129761280, 798619), (129761280, 130547712, 799172), (130547712, 130940928, 3258991), (130940928, 131072000, 12116585)]⟩
private theorem h173_hdr : checkLeafHeader p173 = true := by decide
private theorem h173_c0 : checkCells p173 (-131072000) [((-126877824), false), ((-122683648), false), ((-114295296), false), ((-97518592), false), ((-63965184), false), (3141632, false), (3168256, false), (54012928, false), (79435264, false), (92146432, false), (98502016, false), (101679808, false)] 101679808 = true := by decide
private theorem h173_c1 : checkCells p173 101679808 [(103268704, false), (103665928, false), (104063152, false), (104460376, false), (104857600, false), (108789760, false), (110755840, false), (111738880, false), (112230400, false), (112721920, false), (114360320, true), (115998720, false)] 115998720 = true := by decide
private theorem h173_c2 : checkCells p173 115998720 [(116817920, false), (117637120, false), (118456320, false), (118865920, false), (119275520, false), (119930880, false), (120586240, false), (121896960, false), (122552320, false), (122880000, false), (123207680, false), (123371520, true)] 123371520 = true := by decide
private theorem h173_c3 : checkCells p173 123371520 [(123535360, true), (123699200, true), (123863040, true), (124026880, true), (124190720, true), (124354560, false), (124518400, false), (124928000, false), (125337600, false), (126156800, false), (126566400, false), (126976000, false)] 126976000 = true := by decide
private theorem h173_c4 : checkCells p173 126976000 [(127385600, false), (127590400, false), (127692800, false), (127795200, false), (128040960, false), (128286720, false), (128778240, false), (129269760, false), (129515520, false), (129638400, false), (129761280, false), (129859584, false)] 129859584 = true := by decide
private theorem h173_c5 : checkCells p173 129859584 [(129957888, false), (130154496, false), (130351104, false), (130547712, true), (130744320, false), (130940928, false), (131006464, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_173 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3141632 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3168256 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((106496 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((212992 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((96256 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h173_hdr h173_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h173_hdr h173_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h173_hdr h173_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h173_hdr h173_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h173_hdr h173_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h173_hdr h173_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h173_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p232 : LeafParams :=
  ⟨240123904, 3194880, 3407872, 212992, 425984, 577536, 770048, 345810, 560858, 21267, [(104857600, 112721920, 150990), (112721920, 119275520, 250691), (119275520, 124518400, 366189), (124518400, 127795200, 540235), (127795200, 129761280, 806033), (129761280, 130547712, 1022812), (130547712, 130940928, 1022812), (130940928, 131072000, 1022812)]⟩
private theorem h232_hdr : checkLeafHeader p232 = true := by decide
private theorem h232_c0 : checkCells p232 (-131072000) [((-126876160), true), ((-122680320), false), ((-114288640), false), ((-97505280), false), ((-63938560), false), (3194880, false), (3407872, false), (54132736, false), (79495168, false), (92176384, false), (98516992, false), (101687296, false)] 101687296 = true := by decide
private theorem h232_c1 : checkCells p232 101687296 [(103272448, false), (104857600, true), (108789760, false), (110755840, false), (111738880, false), (112721920, true), (114360320, true), (115998720, false), (117637120, false), (118456320, false), (119275520, true), (120586240, true)] 120586240 = true := by decide
private theorem h232_c2 : checkCells p232 120586240 [(121896960, false), (123207680, false), (123863040, true), (124518400, true), (125337600, false), (126156800, false), (126976000, false), (127385600, true), (127795200, true), (128286720, false), (128778240, false), (129269760, true)] 129269760 = true := by decide
private theorem h232_c3 : checkCells p232 129269760 [(129515520, true), (129638400, true), (129761280, true), (129859584, true), (129957888, false), (130154496, false), (130351104, false), (130449408, false), (130547712, true), (130596864, false), (130646016, false), (130744320, false)] 130744320 = true := by decide
private theorem h232_c4 : checkCells p232 130744320 [(130842624, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_232 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3194880 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3407872 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((212992 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((425984 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((577536 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((770048 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h232_hdr h232_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h232_hdr h232_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h232_hdr h232_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h232_hdr h232_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h232_hdr h232_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h232_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (hc4)))))

private def p246 : LeafParams :=
  ⟨240123904, 2981888, 3407872, 638976, 851968, 0, 385024, 345231, 561964, 0, [(104857600, 112721920, 154089), (112721920, 119275520, 243343), (119275520, 124518400, 374369), (124518400, 127795200, 404342), (127795200, 129761280, 404342), (129761280, 130547712, 4024381), (130547712, 130940928, 4024381), (130940928, 131072000, 4024381)]⟩
private theorem h246_hdr : checkLeafHeader p246 = true := by decide
private theorem h246_c0 : checkCells p246 (-131072000) [((-126882816), true), ((-122693632), false), ((-114315264), false), ((-97558528), false), ((-64045056), false), (2981888, false), (3407872, false), (54132736, false), (79495168, false), (92176384, false), (98516992, false), (101687296, false)] 101687296 = true := by decide
private theorem h246_c1 : checkCells p246 101687296 [(103272448, false), (104065024, false), (104461312, false), (104857600, true), (108789760, false), (110755840, true), (111738880, true), (112230400, false), (112476160, true), (112721920, true), (113541120, true), (114360320, false)] 114360320 = true := by decide
private theorem h246_c2 : checkCells p246 114360320 [(115998720, false), (116817920, false), (117637120, true), (118456320, true), (118865920, false), (119070720, true), (119275520, false), (119930880, false), (120586240, false), (121896960, false), (123207680, false), (123863040, true)] 123863040 = true := by decide
private theorem h246_c3 : checkCells p246 123863040 [(124190720, true), (124354560, true), (124436480, true), (124518400, true), (124620800, true), (124723200, true), (124928000, true), (125337600, true), (125747200, true), (126156800, true), (126566400, true), (126976000, false)] 126976000 = true := by decide
private theorem h246_c4 : checkCells p246 126976000 [(127795200, false), (128778240, false), (129269760, false), (129331200, false), (129361920, false), (129392640, false), (129515520, false), (129761280, false), (130547712, false), (130940928, false), (131006464, false), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_246 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((2981888 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3407872 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((638976 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((851968 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((385024 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h246_hdr h246_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h246_hdr h246_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h246_hdr h246_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h246_hdr h246_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h246_hdr h246_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h246_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (hc4)))))

private def p261 : LeafParams :=
  ⟨240123904, 2981888, 3407872, 425984, 851968, 770048, 1155072, 346910, 556867, 29990, [(104857600, 112721920, 149089), (112721920, 119275520, 245020), (119275520, 124518400, 360737), (124518400, 127795200, 523672), (127795200, 129761280, 700614), (129761280, 130547712, 700614), (130547712, 130940928, 700614), (130940928, 131072000, 700614)]⟩
private theorem h261_hdr : checkLeafHeader p261 = true := by decide
private theorem h261_c0 : checkCells p261 (-131072000) [((-128977408), true), ((-126882816), false), ((-122693632), false), ((-114315264), false), ((-97558528), false), ((-64045056), false), (2981888, false), (3407872, false), (54132736, false), (79495168, false), (92176384, false), (98516992, false)] 98516992 = true := by decide
private theorem h261_c1 : checkCells p261 98516992 [(101687296, false), (103272448, false), (104065024, true), (104461312, true), (104857600, true), (108789760, true), (110755840, false), (111247360, false), (111738880, true), (112230400, true), (112721920, true), (114360320, true)] 114360320 = true := by decide
private theorem h261_c2 : checkCells p261 114360320 [(115998720, false), (117637120, false), (118046720, false), (118456320, true), (118865920, true), (119275520, true), (120586240, true), (121896960, false), (123207680, false), (123535360, true), (123863040, true), (124190720, true)] 124190720 = true := by decide
private theorem h261_c3 : checkCells p261 124190720 [(124518400, true), (125337600, true), (126156800, false), (126566400, false), (126771200, true), (126976000, true), (127180800, true), (127385600, true), (127590400, true), (127795200, true), (128040960, true), (128286720, false)] 128286720 = true := by decide
private theorem h261_c4 : checkCells p261 128286720 [(128778240, false), (129269760, true), (129515520, true), (129638400, true), (129761280, true), (129859584, true), (129957888, true), (130056192, true), (130154496, true), (130203648, true), (130252800, true), (130301952, true)] 130301952 = true := by decide
private theorem h261_c5 : checkCells p261 130301952 [(130351104, true), (130400256, true), (130449408, true), (130498560, true), (130547712, true), (130572288, true), (130596864, true), (130646016, true), (130695168, false), (130744320, false), (130842624, false), (130940928, false)] 130940928 = true := by decide
private theorem h261_c6 : checkCells p261 130940928 [(131072000, false)] 131072000 = true := by decide
theorem s2_leaf_261 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((2981888 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3407872 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((425984 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((851968 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((770048 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((1155072 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h261_hdr h261_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h261_hdr h261_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h261_hdr h261_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h261_hdr h261_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h261_hdr h261_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h261_hdr h261_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc6 := checkCells_cons_sound h261_hdr h261_c6 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h261_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (intervalNeg_trans hc5 (hc6)))))))

private def p266 : LeafParams :=
  ⟨240123904, 2981888, 3407872, 851968, 1277952, 0, 385024, 344951, 562213, 0, [(104857600, 112721920, 154143), (112721920, 119275520, 243428), (119275520, 124518400, 374496), (124518400, 127795200, 404479), (127795200, 129761280, 404479), (129761280, 130547712, 4025729), (130547712, 130940928, 4025729), (130940928, 131072000, 4025729)]⟩
private theorem h266_hdr : checkLeafHeader p266 = true := by decide
private theorem h266_c0 : checkCells p266 (-131072000) [((-122693632), true), ((-114315264), false), ((-97558528), false), ((-64045056), false), (2981888, false), (3407872, false), (54132736, false), (79495168, false), (92176384, false), (98516992, false), (101687296, false), (103272448, false)] 103272448 = true := by decide
private theorem h266_c1 : checkCells p266 103272448 [(104857600, true), (108789760, false), (110755840, false), (111738880, false), (112721920, true), (114360320, true), (115998720, false), (117637120, false), (118456320, false), (118865920, false), (119275520, false), (120586240, true)] 120586240 = true := by decide
private theorem h266_c2 : checkCells p266 120586240 [(121896960, false), (123207680, false), (123863040, false), (124190720, false), (124518400, true), (124928000, true), (125337600, false), (126156800, false), (126976000, false), (127795200, false), (128778240, false), (129269760, false)] 129269760 = true := by decide
private theorem h266_c3 : checkCells p266 129269760 [(129331200, false), (129392640, false), (129515520, false), (129761280, false), (130547712, false), (130940928, false), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_266 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((2981888 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3407872 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((851968 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((1277952 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((385024 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h266_hdr h266_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h266_hdr h266_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h266_hdr h266_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h266_hdr h266_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h266_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (hc3))))

private def p322 : LeafParams :=
  ⟨240123904, 0, 851968, 3407872, 4259840, 1540096, 3080192, 286681, 621142, 60798, [(112721920, 119275520, 154363), (119275520, 124518400, 239603), (124518400, 127795200, 281533), (127795200, 129761280, 281533), (129761280, 130547712, 281533), (130547712, 130940928, 281533), (130940928, 131072000, 281533)]⟩
private theorem h322_hdr : checkLeafHeader p322 = true := by decide
private theorem h322_c0 : checkCells p322 (-131072000) [((-122880000), true), ((-114688000), false), ((-98304000), false), ((-65536000), false), (0, false), (851968, false), (56786944, false), (84754432, false), (98738176, false), (105730048, false), (109225984, false), (112721920, true)] 112721920 = true := by decide
private theorem h322_c1 : checkCells p322 112721920 [(115998720, true), (117637120, true), (118456320, true), (119275520, true), (120586240, true), (121896960, true), (123207680, true), (123863040, true), (124518400, true), (124928000, true), (125337600, true), (126156800, true)] 126156800 = true := by decide
private theorem h322_c2 : checkCells p322 126156800 [(126976000, true), (127385600, true), (127795200, true), (128040960, true), (128286720, true), (128778240, true), (129269760, true), (129761280, true), (130154496, true), (130547712, true), (130940928, true), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_322 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((851968 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((3407872 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((4259840 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((1540096 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((3080192 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h322_hdr h322_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h322_hdr h322_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h322_hdr h322_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h322_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (hc2)))

private def p363 : LeafParams :=
  ⟨240123904, 3620864, 3674112, 0, 106496, 0, 192512, 346673, 563168, 12456, [(104857600, 112721920, 154658), (112721920, 119275520, 254441), (119275520, 124518400, 386547), (124518400, 127795200, 537891), (127795200, 129761280, 859150), (129761280, 130547712, 1293112), (130547712, 130940928, 1536763), (130940928, 131072000, 1536763)]⟩
private theorem h363_hdr : checkLeafHeader p363 = true := by decide
private theorem h363_c0 : checkCells p363 (-131072000) [((-128967424), true), ((-126862848), false), ((-122653696), false), ((-114235392), false), ((-97398784), false), ((-63725568), false), (3620864, false), (3674112, false), (54265856, false), (79561728, false), (92209664, false), (98533632, false)] 98533632 = true := by decide
private theorem h363_c1 : checkCells p363 98533632 [(101695616, false), (103276608, false), (103671856, false), (104067104, false), (104462352, false), (104857600, true), (108789760, false), (109772800, false), (110755840, true), (111247360, true), (111738880, true), (112230400, true)] 112230400 = true := by decide
private theorem h363_c2 : checkCells p363 112230400 [(112476160, true), (112721920, true), (113541120, true), (114360320, false), (115998720, false), (116817920, false), (117227520, true), (117637120, true), (118046720, true), (118456320, true), (118865920, true), (119070720, false)] 119070720 = true := by decide
private theorem h363_c3 : checkCells p363 119070720 [(119275520, true), (119930880, true), (120586240, false), (121896960, false), (122552320, false), (123207680, true), (123535360, true), (123863040, true), (124190720, true), (124272640, false), (124354560, true), (124518400, true)] 124518400 = true := by decide
private theorem h363_c4 : checkCells p363 124518400 [(124723200, false), (124928000, false), (125337600, false), (126156800, false), (126566400, false), (126976000, true), (127385600, true), (127590400, false), (127692800, true), (127795200, false), (128040960, false), (128286720, false)] 128286720 = true := by decide
private theorem h363_c5 : checkCells p363 128286720 [(128778240, false), (129269760, false), (129515520, false), (129576960, true), (129638400, true), (129699840, true), (129761280, false), (129957888, true), (130154496, false), (130351104, false), (130400256, true), (130449408, true)] 130449408 = true := by decide
private theorem h363_c6 : checkCells p363 130449408 [(130473984, true), (130486272, true), (130498560, true), (130510848, true), (130523136, true), (130535424, true), (130547712, true), (130560000, true), (130572288, true), (130596864, true), (130646016, true), (130695168, true)] 130695168 = true := by decide
private theorem h363_c7 : checkCells p363 130695168 [(130744320, true), (130768896, true), (130793472, true), (130818048, true), (130842624, true), (130891776, false), (130940928, false), (131006464, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_363 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3620864 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3674112 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((106496 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((192512 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h363_hdr h363_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h363_hdr h363_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h363_hdr h363_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h363_hdr h363_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h363_hdr h363_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h363_hdr h363_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc6 := checkCells_cons_sound h363_hdr h363_c6 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc7 := checkCells_cons_sound h363_hdr h363_c7 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h363_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (intervalNeg_trans hc5 (intervalNeg_trans hc6 (hc7))))))))

private def p373 : LeafParams :=
  ⟨240123904, 3407872, 3620864, 0, 212992, 577536, 770048, 346756, 560522, 18132, [(104857600, 112721920, 151894), (112721920, 119275520, 252817), (119275520, 124518400, 368261), (124518400, 127795200, 555735), (127795200, 129761280, 877518), (129761280, 130547712, 1104891), (130547712, 130940928, 1104891), (130940928, 131072000, 1104891)]⟩
private theorem h373_hdr : checkLeafHeader p373 = true := by decide
private theorem h373_c0 : checkCells p373 (-131072000) [((-126869504), true), ((-122667008), false), ((-114262016), false), ((-97452032), false), ((-63832064), false), (3407872, false), (3620864, false), (54239232, false), (79548416, false), (92203008, false), (98530304, false), (101693952, false)] 101693952 = true := by decide
private theorem h373_c1 : checkCells p373 101693952 [(103275776, false), (104857600, true), (108789760, false), (110755840, false), (111738880, false), (112230400, true), (112721920, true), (114360320, true), (115998720, false), (117637120, false), (118456320, false), (118865920, true)] 118865920 = true := by decide
private theorem h373_c2 : checkCells p373 118865920 [(119275520, true), (119930880, false), (120586240, false), (121896960, false), (123207680, false), (123535360, false), (123863040, true), (124190720, true), (124518400, false), (125337600, false), (126156800, false), (126976000, false)] 126976000 = true := by decide
private theorem h373_c3 : checkCells p373 126976000 [(127385600, true), (127795200, true), (128286720, false), (128778240, false), (129269760, true), (129515520, true), (129638400, true), (129761280, true), (129859584, true), (129957888, false), (130154496, false), (130351104, true)] 130351104 = true := by decide
private theorem h373_c4 : checkCells p373 130351104 [(130449408, false), (130498560, false), (130547712, true), (130572288, false), (130596864, false), (130646016, false), (130744320, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_373 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3407872 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3620864 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((212992 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((577536 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((770048 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h373_hdr h373_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h373_hdr h373_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h373_hdr h373_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h373_hdr h373_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h373_hdr h373_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h373_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (hc4)))))

private def p414 : LeafParams :=
  ⟨240123904, 3407872, 3833856, 425984, 851968, 770048, 1155072, 349191, 554488, 30017, [(104857600, 112721920, 149292), (112721920, 119275520, 245312), (119275520, 124518400, 361119), (124518400, 127795200, 524181), (127795200, 129761280, 701260), (129761280, 130547712, 701260), (130547712, 130940928, 701260), (130940928, 131072000, 701260)]⟩
private theorem h414_hdr : checkLeafHeader p414 = true := by decide
private theorem h414_c0 : checkCells p414 (-131072000) [((-126869504), true), ((-122667008), false), ((-114262016), false), ((-97452032), false), ((-63832064), false), (3407872, false), (3833856, false), (54345728, false), (79601664, false), (92229632, false), (98543616, false), (101700608, false)] 101700608 = true := by decide
private theorem h414_c1 : checkCells p414 101700608 [(103279104, false), (104857600, true), (108789760, false), (110755840, false), (111738880, true), (112230400, true), (112721920, true), (114360320, true), (115998720, false), (117637120, false), (118046720, false), (118456320, true)] 118456320 = true := by decide
private theorem h414_c2 : checkCells p414 118456320 [(119275520, true), (120586240, true), (121896960, false), (123207680, false), (123863040, true), (124518400, true), (125337600, true), (126156800, false), (126566400, false), (126976000, true), (127385600, true), (127590400, true)] 127590400 = true := by decide
private theorem h414_c3 : checkCells p414 127590400 [(127795200, true), (128286720, true), (128778240, false), (129269760, false), (129515520, false), (129761280, true), (129859584, true), (129957888, true), (130154496, true), (130252800, true), (130351104, true), (130449408, true)] 130449408 = true := by decide
private theorem h414_c4 : checkCells p414 130449408 [(130547712, true), (130596864, true), (130646016, false), (130744320, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_414 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3407872 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3833856 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((425984 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((851968 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((770048 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((1155072 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h414_hdr h414_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h414_hdr h414_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h414_hdr h414_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h414_hdr h414_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h414_hdr h414_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h414_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (hc4)))))

private def p459 : LeafParams :=
  ⟨240123904, 4765696, 4792320, 0, 212992, 96256, 192512, 355468, 552503, 10644, [(104857600, 112721920, 167436), (112721920, 119275520, 258207), (119275520, 124518400, 369270), (124518400, 127795200, 568481), (127795200, 129761280, 694814), (129761280, 130547712, 1002306), (130547712, 130940928, 3252318), (130940928, 131072000, 3252318)]⟩
private theorem h459_hdr : checkLeafHeader p459 = true := by decide
private theorem h459_c0 : checkCells p459 (-131072000) [((-122582144), true), ((-114092288), false), ((-97112576), false), ((-63153152), false), (4765696, false), (4792320, false), (54824960, false), (79841280, false), (92349440, false), (98603520, false), (101730560, false), (103294080, false)] 103294080 = true := by decide
private theorem h459_c1 : checkCells p459 103294080 [(104075840, false), (104857600, true), (108789760, false), (110755840, false), (111738880, false), (112721920, false), (114360320, false), (115998720, false), (117637120, true), (118456320, false), (118865920, false), (119275520, true)] 119275520 = true := by decide
private theorem h459_c2 : checkCells p459 119275520 [(119930880, false), (120586240, false), (121896960, false), (122552320, false), (123207680, false), (123863040, true), (124190720, false), (124518400, true), (125337600, true), (126156800, false), (126976000, false), (127385600, false)] 127385600 = true := by decide
private theorem h459_c3 : checkCells p459 127385600 [(127590400, false), (127795200, true), (128040960, true), (128286720, false), (128778240, false), (129269760, true), (129515520, false), (129638400, false), (129761280, false), (130154496, false), (130351104, false), (130449408, false)] 130449408 = true := by decide
private theorem h459_c4 : checkCells p459 130449408 [(130547712, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_459 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((4765696 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((4792320 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((212992 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((96256 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((192512 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h459_hdr h459_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h459_hdr h459_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h459_hdr h459_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h459_hdr h459_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h459_hdr h459_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h459_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (hc4)))))

private def p464 : LeafParams :=
  ⟨240123904, 4845568, 4872192, 0, 212992, 0, 96256, 353502, 556067, 103, [(104857600, 112721920, 158638), (112721920, 119275520, 259773), (119275520, 124518400, 379467), (124518400, 127795200, 553028), (127795200, 129761280, 800991), (129761280, 130547712, 801556), (130547712, 130940928, 3292629), (130940928, 131072000, 12114598)]⟩
private theorem h464_hdr : checkLeafHeader p464 = true := by decide
private theorem h464_c0 : checkCells p464 (-131072000) [((-122577152), false), ((-114082304), false), ((-97092608), false), ((-63113216), false), (4845568, false), (4872192, false), (54864896, false), (79861248, false), (92359424, false), (98608512, false), (101733056, false), (103295328, false)] 103295328 = true := by decide
private theorem h464_c1 : checkCells p464 103295328 [(104857600, false), (108789760, false), (110755840, false), (111738880, false), (112721920, false), (114360320, false), (115998720, false), (117637120, false), (118456320, false), (119275520, true), (120586240, true), (121896960, false)] 121896960 = true := by decide
private theorem h464_c2 : checkCells p464 121896960 [(122552320, false), (123207680, false), (123863040, false), (124190720, false), (124518400, true), (124928000, false), (125337600, false), (126156800, false), (126976000, false), (127385600, false), (127590400, false), (127795200, false)] 127795200 = true := by decide
private theorem h464_c3 : checkCells p464 127795200 [(128286720, false), (128778240, false), (129269760, false), (129515520, false), (129761280, true), (129957888, false), (130154496, false), (130351104, false), (130547712, false), (130744320, false), (130940928, false), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_464 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((4845568 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((4872192 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((212992 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((96256 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h464_hdr h464_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h464_hdr h464_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h464_hdr h464_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h464_hdr h464_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h464_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (hc3))))

private def p516 : LeafParams :=
  ⟨240123904, 3407872, 4259840, 1703936, 2555904, 1540096, 3080192, 377035, 504715, 53975, [(91750400, 104857600, 40331), (104857600, 112721920, 173269), (112721920, 119275520, 264990), (119275520, 124518400, 363038), (124518400, 127795200, 441483), (127795200, 129761280, 441483), (129761280, 130547712, 441483), (130547712, 130940928, 441483), (130940928, 131072000, 441483)]⟩
private theorem h516_hdr : checkLeafHeader p516 = true := by decide
private theorem h516_c0 : checkCells p516 (-131072000) [((-122667008), true), ((-114262016), false), ((-97452032), false), ((-63832064), false), (3407872, false), (4259840, false), (48005120, false), (69877760, false), (91750400, false), (98304000, false), (101580800, false), (103219200, true)] 103219200 = true := by decide
private theorem h516_c1 : checkCells p516 103219200 [(104038400, true), (104857600, true), (108789760, true), (110755840, true), (112721920, true), (115998720, true), (117637120, true), (119275520, true), (120586240, true), (121896960, true), (123207680, true), (123863040, true)] 123863040 = true := by decide
private theorem h516_c2 : checkCells p516 123863040 [(124518400, true), (125337600, true), (126156800, true), (126976000, true), (127385600, true), (127795200, true), (128040960, true), (128286720, true), (128778240, true), (129269760, true), (129761280, true), (129957888, true)] 129957888 = true := by decide
private theorem h516_c3 : checkCells p516 129957888 [(130154496, true), (130547712, true), (130744320, true), (130940928, true), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_516 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3407872 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((4259840 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((1703936 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((2555904 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((1540096 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((3080192 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h516_hdr h516_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h516_hdr h516_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h516_hdr h516_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h516_hdr h516_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h516_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (hc3))))

private def p519 : LeafParams :=
  ⟨240123904, 4259840, 5111808, 2555904, 3407872, 1540096, 3080192, 400898, 467570, 63702, [(91750400, 104857600, 84772), (104857600, 112721920, 193810), (112721920, 119275520, 273547), (119275520, 124518400, 351317), (124518400, 127795200, 399898), (127795200, 129761280, 399898), (129761280, 130547712, 399898), (130547712, 130940928, 399898), (130940928, 131072000, 399898)]⟩
private theorem h519_hdr : checkLeafHeader p519 = true := by decide
private theorem h519_c0 : checkCells p519 (-131072000) [((-114155520), true), ((-97239040), false), ((-63406080), false), (4259840, false), (5111808, false), (48431104, false), (70090752, false), (91750400, false), (98304000, false), (101580800, false), (104857600, true), (108789760, true)] 108789760 = true := by decide
private theorem h519_c1 : checkCells p519 108789760 [(112721920, true), (115998720, true), (117637120, true), (119275520, true), (120586240, true), (121896960, true), (123207680, true), (124518400, true), (125337600, true), (126156800, false), (127795200, true), (128778240, true)] 128778240 = true := by decide
private theorem h519_c2 : checkCells p519 128778240 [(129761280, true), (130547712, true), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_519 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((4259840 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((5111808 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((2555904 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((3407872 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((1540096 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((3080192 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h519_hdr h519_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h519_hdr h519_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h519_hdr h519_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h519_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (hc2)))

private def p537 : LeafParams :=
  ⟨240123904, 5963776, 6815744, 851968, 1703936, 0, 770048, 407115, 474425, 1433, [(91750400, 104857600, 65440), (104857600, 112721920, 272970), (112721920, 119275520, 272970), (119275520, 124518400, 315076), (124518400, 127795200, 315076), (127795200, 129761280, 985414), (129761280, 130547712, 4519534), (130547712, 130940928, 4519534), (130940928, 131072000, 4519534)]⟩
private theorem h537_hdr : checkLeafHeader p537 = true := by decide
private theorem h537_c0 : checkCells p537 (-131072000) [((-122507264), true), ((-113942528), false), ((-96813056), false), ((-62554112), false), (5963776, false), (6815744, false), (49283072, false), (70516736, false), (91750400, true), (98304000, false), (101580800, false), (103219200, false)] 103219200 = true := by decide
private theorem h537_c1 : checkCells p537 103219200 [(104038400, false), (104857600, false), (108789760, false), (112721920, false), (115998720, false), (117637120, false), (118456320, false), (119275520, true), (120586240, true), (121896960, false), (123207680, false), (124518400, false)] 124518400 = true := by decide
private theorem h537_c2 : checkCells p537 124518400 [(126156800, false), (126976000, false), (127795200, false), (128778240, false), (128901120, false), (129024000, true), (129269760, false), (129761280, false), (130547712, false), (130940928, false), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_537 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((5963776 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((6815744 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((851968 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((1703936 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((770048 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h537_hdr h537_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h537_hdr h537_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h537_hdr h537_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h537_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (hc2)))

private def p566 : LeafParams :=
  ⟨240123904, 3407872, 6815744, 6815744, 10223616, 0, 3080192, 399565, 462714, 0, [(91750400, 104857600, 50114), (104857600, 112721920, 63841), (112721920, 119275520, 63841), (119275520, 124518400, 485950), (124518400, 127795200, 2124972), (127795200, 129761280, 2124972), (129761280, 130547712, 2124972), (130547712, 130940928, 2124972), (130940928, 131072000, 2124972)]⟩
private theorem h566_hdr : checkLeafHeader p566 = true := by decide
private theorem h566_c0 : checkCells p566 (-131072000) [((-97452032), true), ((-63832064), false), (3407872, false), (6815744, false), (49283072, false), (70516736, false), (91750400, false), (98304000, false), (104857600, false), (112721920, false), (115998720, false), (119275520, false)] 119275520 = true := by decide
private theorem h566_c1 : checkCells p566 119275520 [(120586240, false), (121241600, false), (121896960, false), (124518400, false), (127795200, false), (129761280, false), (130547712, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_566 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3407872 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((6815744 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((6815744 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((10223616 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((3080192 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h566_hdr h566_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h566_hdr h566_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h566_hdr hbR (intervalNeg_trans hc0 (hc1))

private def p619 : LeafParams :=
  ⟨240123904, 27262976, 34078720, 68157440, 81788928, 0, 6160384, 683217, 62443, 0, [(52428800, 73400320, 115611), (73400320, 91750400, 115611), (91750400, 104857600, 115611), (104857600, 112721920, 115611), (112721920, 119275520, 1150266), (119275520, 124518400, 1596070), (124518400, 127795200, 1596070), (127795200, 129761280, 1596070), (129761280, 130547712, 1596070), (130547712, 130940928, 1596070), (130940928, 131072000, 1596070)]⟩
private theorem h619_hdr : checkLeafHeader p619 = true := by decide
private theorem h619_c0 : checkCells p619 (-131072000) [((-51904512), false), (27262976, false), (34078720, false), (52428800, false), (73400320, false), (91750400, false), (104857600, false), (112721920, true), (119275520, false), (124518400, false), (127795200, false), (129761280, false)] 129761280 = true := by decide
private theorem h619_c1 : checkCells p619 129761280 [(130547712, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_619 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((27262976 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((34078720 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((68157440 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((81788928 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((6160384 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h619_hdr h619_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h619_hdr h619_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h619_hdr hbR (intervalNeg_trans hc0 (hc1))

end Erdos1038.Stage2Cert23
