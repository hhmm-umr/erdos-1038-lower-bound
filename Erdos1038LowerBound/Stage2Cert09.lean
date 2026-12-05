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
# Stage 2 Pure-Kernel Leaf Certificates — Shard 09

Verifies 26 Stage-2 leaves (1398 adaptive `t`-cells) using pure-kernel `by decide`.
-/

@[expose] public section

open scoped Real
open Polynomial Erdos1038.Canonical Erdos1038.CellEval

namespace Erdos1038.Stage2Cert09

private def p0 : LeafParams :=
  ⟨240123904, 0, 425984, 0, 851968, 0, 770048, 146091, 819429, 22674, [(124518400, 127795200, 199884), (127795200, 129761280, 272349), (129761280, 130547712, 272349), (130547712, 130940928, 272349), (130940928, 131072000, 272349)]⟩
private theorem h0_hdr : checkLeafHeader p0 = true := by decide
private theorem h0_c0 : checkCells p0 (-131072000) [((-122880000), true), ((-114688000), false), ((-98304000), false), ((-65536000), false), (0, false), (425984, false), (62472192, false), (93495296, false), (109006848, false), (116762624, false), (120640512, false), (122579456, false)] 122579456 = true := by decide
private theorem h0_c1 : checkCells p0 122579456 [(124518400, true), (126156800, false), (126976000, false), (127795200, true), (128286720, false), (128778240, false), (129269760, false), (129761280, false), (130154496, false), (130547712, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_0 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((425984 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((851968 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((770048 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h0_hdr h0_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h0_hdr h0_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h0_hdr hbR (intervalNeg_trans hc0 (hc1))

private def p3 : LeafParams :=
  ⟨240123904, 0, 851968, 0, 851968, 770048, 1540096, 212725, 732559, 28232, [(119275520, 124518400, 203630), (124518400, 127795200, 341923), (127795200, 129761280, 391618), (129761280, 130547712, 391618), (130547712, 130940928, 391618), (130940928, 131072000, 391618)]⟩
private theorem h3_hdr : checkLeafHeader p3 = true := by decide
private theorem h3_c0 : checkCells p3 (-131072000) [((-129024000), true), ((-126976000), false), ((-122880000), false), ((-114688000), false), ((-98304000), false), ((-65536000), false), (0, false), (851968, false), (60063744, false), (89669632, false), (104472576, false), (111874048, false)] 111874048 = true := by decide
private theorem h3_c1 : checkCells p3 111874048 [(115574784, false), (117425152, false), (117887744, true), (118350336, true), (118812928, true), (119275520, true), (121896960, false), (122552320, false), (123207680, true), (123535360, true), (123863040, true), (124190720, true)] 124190720 = true := by decide
private theorem h3_c2 : checkCells p3 124190720 [(124518400, true), (125337600, true), (126156800, false), (126976000, true), (127385600, true), (127488000, true), (127590400, true), (127692800, true), (127744000, true), (127795200, true), (127856640, true), (127918080, true)] 127918080 = true := by decide
private theorem h3_c3 : checkCells p3 127918080 [(128040960, true), (128286720, true), (128532480, true), (128655360, true), (128778240, true), (128901120, true), (129024000, true), (129146880, true), (129269760, true), (129392640, true), (129515520, true), (129638400, true)] 129638400 = true := by decide
private theorem h3_c4 : checkCells p3 129638400 [(129761280, false), (129957888, false), (130154496, false), (130547712, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_3 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((851968 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((851968 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((770048 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((1540096 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h3_hdr h3_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h3_hdr h3_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h3_hdr h3_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h3_hdr h3_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h3_hdr h3_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h3_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (hc4)))))

private def p9 : LeafParams :=
  ⟨240123904, 1277952, 1703936, 212992, 425984, 0, 385024, 273865, 657356, 18516, [(112721920, 119275520, 164555), (119275520, 124518400, 296662), (124518400, 127795200, 448130), (127795200, 129761280, 680839), (129761280, 130547712, 875307), (130547712, 130940928, 875307), (130940928, 131072000, 875307)]⟩
private theorem h9_hdr : checkLeafHeader p9 = true := by decide
private theorem h9_c0 : checkCells p9 (-131072000) [((-126936064), true), ((-122800128), false), ((-114528256), false), ((-97984512), false), ((-64897024), false), (1277952, false), (1703936, false), (57212928, false), (84967424, false), (98844672, false), (105783296, false), (109252608, false)] 109252608 = true := by decide
private theorem h9_c1 : checkCells p9 109252608 [(110987264, false), (112721920, true), (115998720, false), (117637120, true), (118456320, false), (118865920, false), (119275520, true), (120586240, true), (121896960, false), (123207680, false), (123863040, false), (124190720, true)] 124190720 = true := by decide
private theorem h9_c2 : checkCells p9 124190720 [(124518400, true), (125337600, true), (126156800, false), (126976000, false), (127385600, false), (127590400, true), (127795200, true), (128286720, true), (128778240, false), (129269760, false), (129515520, true), (129638400, true)] 129638400 = true := by decide
private theorem h9_c3 : checkCells p9 129638400 [(129761280, true), (129859584, true), (129957888, false), (130154496, false), (130351104, true), (130449408, true), (130547712, true), (130596864, true), (130646016, true), (130695168, true), (130744320, false), (130793472, false)] 130793472 = true := by decide
private theorem h9_c4 : checkCells p9 130793472 [(130842624, false), (130940928, false), (131006464, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_9 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((1277952 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((1703936 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((212992 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((425984 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((385024 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h9_hdr h9_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h9_hdr h9_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h9_hdr h9_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h9_hdr h9_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h9_hdr h9_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h9_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (hc4)))))

private def p14 : LeafParams :=
  ⟨240123904, 851968, 1277952, 0, 425984, 770048, 1540096, 216950, 729780, 20259, [(119275520, 124518400, 210945), (124518400, 127795200, 403984), (127795200, 129761280, 578954), (129761280, 130547712, 578954), (130547712, 130940928, 578954), (130940928, 131072000, 578954)]⟩
private theorem h14_hdr : checkLeafHeader p14 = true := by decide
private theorem h14_c0 : checkCells p14 (-131072000) [((-122826752), true), ((-114581504), false), ((-98091008), false), ((-65110016), false), (851968, false), (1277952, false), (60276736, false), (89776128, false), (104525824, false), (111900672, false), (115588096, false), (117431808, false)] 117431808 = true := by decide
private theorem h14_c1 : checkCells p14 117431808 [(119275520, true), (121896960, false), (123207680, true), (123863040, true), (124518400, false), (126156800, false), (126976000, true), (127385600, true), (127795200, true), (128286720, true), (128778240, false), (129269760, false)] 129269760 = true := by decide
private theorem h14_c2 : checkCells p14 129269760 [(129515520, false), (129761280, true), (129957888, true), (130154496, true), (130351104, false), (130547712, false), (130744320, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_14 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((851968 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((1277952 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((425984 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((770048 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((1540096 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h14_hdr h14_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h14_hdr h14_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h14_hdr h14_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h14_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (hc2)))

private def p25 : LeafParams :=
  ⟨240123904, 1277952, 1703936, 851968, 1277952, 770048, 1540096, 281861, 641740, 32593, [(112721920, 119275520, 163191), (119275520, 124518400, 290433), (124518400, 127795200, 429840), (127795200, 129761280, 531323), (129761280, 130547712, 531323), (130547712, 130940928, 531323), (130940928, 131072000, 531323)]⟩
private theorem h25_hdr : checkLeafHeader p25 = true := by decide
private theorem h25_c0 : checkCells p25 (-131072000) [((-126936064), true), ((-122800128), false), ((-114528256), false), ((-97984512), false), ((-64897024), false), (1277952, false), (1703936, false), (57212928, false), (84967424, false), (98844672, false), (105783296, false), (109252608, false)] 109252608 = true := by decide
private theorem h25_c1 : checkCells p25 109252608 [(110987264, false), (112721920, true), (115998720, false), (117637120, false), (118456320, true), (119275520, true), (120586240, false), (121896960, false), (122552320, false), (123207680, true), (123863040, true), (124518400, true)] 124518400 = true := by decide
private theorem h25_c2 : checkCells p25 124518400 [(125337600, true), (126156800, false), (126976000, true), (127385600, true), (127590400, true), (127795200, true), (128040960, true), (128286720, false), (128778240, true), (129269760, true), (129515520, true), (129761280, true)] 129761280 = true := by decide
private theorem h25_c3 : checkCells p25 129761280 [(129859584, true), (129957888, true), (130154496, true), (130351104, true), (130547712, true), (130646016, true), (130744320, false), (130940928, true), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_25 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((1277952 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((1703936 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((851968 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((1277952 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((770048 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((1540096 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h25_hdr h25_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h25_hdr h25_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h25_hdr h25_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h25_hdr h25_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h25_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (hc3))))

private def p77 : LeafParams :=
  ⟨240123904, 2129920, 2555904, 638976, 851968, 0, 385024, 279246, 651456, 0, [(112721920, 119275520, 157023), (119275520, 124518400, 301051), (124518400, 127795200, 338052), (127795200, 129761280, 338052), (129761280, 130547712, 3588273), (130547712, 130940928, 3588273), (130940928, 131072000, 3588273)]⟩
private theorem h77_hdr : checkLeafHeader p77 = true := by decide
private theorem h77_c0 : checkCells p77 (-131072000) [((-126909440), true), ((-122746880), false), ((-114421760), false), ((-97771520), false), ((-64471040), false), (2129920, false), (2555904, false), (57638912, false), (85180416, false), (98951168, false), (105836544, false), (109279232, false)] 109279232 = true := by decide
private theorem h77_c1 : checkCells p77 109279232 [(111000576, false), (111861248, false), (112291584, false), (112721920, true), (115998720, false), (117637120, true), (118456320, false), (118865920, false), (119275520, true), (120586240, true), (121896960, false), (123207680, false)] 123207680 = true := by decide
private theorem h77_c2 : checkCells p77 123207680 [(123863040, false), (124190720, true), (124354560, true), (124518400, true), (124723200, true), (124928000, true), (125337600, true), (125747200, true), (126156800, true), (126566400, true), (126976000, false), (127795200, false)] 127795200 = true := by decide
private theorem h77_c3 : checkCells p77 127795200 [(128778240, false), (129269760, false), (129331200, false), (129361920, false), (129392640, false), (129515520, false), (129761280, false), (130547712, false), (130940928, false), (131006464, false), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_77 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((2129920 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((2555904 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((638976 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((851968 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((385024 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h77_hdr h77_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h77_hdr h77_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h77_hdr h77_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h77_hdr h77_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h77_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (hc3))))

private def p87 : LeafParams :=
  ⟨240123904, 2129920, 2555904, 0, 425984, 1155072, 1540096, 284916, 641464, 23327, [(112721920, 119275520, 166545), (119275520, 124518400, 308191), (124518400, 127795200, 500109), (127795200, 129761280, 685421), (129761280, 130547712, 685421), (130547712, 130940928, 685421), (130940928, 131072000, 685421)]⟩
private theorem h87_hdr : checkLeafHeader p87 = true := by decide
private theorem h87_c0 : checkCells p87 (-131072000) [((-128990720), true), ((-126909440), false), ((-122746880), false), ((-114421760), false), ((-97771520), false), ((-64471040), false), (2129920, false), (2555904, false), (57638912, false), (85180416, false), (98951168, false), (105836544, false)] 105836544 = true := by decide
private theorem h87_c1 : checkCells p87 105836544 [(109279232, false), (111000576, false), (111861248, true), (112291584, true), (112721920, true), (115998720, false), (117637120, false), (118046720, true), (118456320, true), (119275520, true), (120586240, false), (121896960, false)] 121896960 = true := by decide
private theorem h87_c2 : checkCells p87 121896960 [(122552320, false), (122880000, false), (123207680, true), (123535360, true), (123863040, true), (124518400, true), (126156800, true), (126566400, true), (126976000, true), (127180800, true), (127385600, true), (127590400, true)] 127590400 = true := by decide
private theorem h87_c3 : checkCells p87 127590400 [(127795200, true), (128040960, true), (128286720, false), (128778240, false), (129269760, true), (129515520, true), (129638400, true), (129761280, true), (129810432, true), (129859584, true), (129908736, true), (129957888, true)] 129957888 = true := by decide
private theorem h87_c4 : checkCells p87 129957888 [(130007040, true), (130056192, true), (130105344, true), (130154496, true), (130203648, true), (130252800, true), (130301952, false), (130351104, false), (130449408, false), (130547712, false), (130744320, false), (130940928, false)] 130940928 = true := by decide
private theorem h87_c5 : checkCells p87 130940928 [(131072000, false)] 131072000 = true := by decide
theorem s2_leaf_87 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((2129920 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((2555904 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((425984 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((1155072 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((1540096 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h87_hdr h87_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h87_hdr h87_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h87_hdr h87_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h87_hdr h87_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h87_hdr h87_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h87_hdr h87_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h87_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p98 : LeafParams :=
  ⟨240123904, 1703936, 2129920, 1277952, 1703936, 770048, 1540096, 285883, 635928, 37371, [(112721920, 119275520, 161183), (119275520, 124518400, 281490), (124518400, 127795200, 397955), (127795200, 129761280, 462012), (129761280, 130547712, 462012), (130547712, 130940928, 462012), (130940928, 131072000, 462012)]⟩
private theorem h98_hdr : checkLeafHeader p98 = true := by decide
private theorem h98_c0 : checkCells p98 (-131072000) [((-126922752), true), ((-122773504), false), ((-114475008), false), ((-97878016), false), ((-64684032), false), (1703936, false), (2129920, false), (57425920, false), (85073920, false), (98897920, false), (105809920, false), (109265920, false)] 109265920 = true := by decide
private theorem h98_c1 : checkCells p98 109265920 [(110993920, false), (111857920, true), (112721920, true), (115998720, false), (117637120, false), (118456320, true), (119275520, true), (120586240, true), (121896960, false), (122552320, false), (123207680, true), (123863040, true)] 123863040 = true := by decide
private theorem h98_c2 : checkCells p98 123863040 [(124190720, true), (124518400, true), (125337600, true), (126156800, false), (126976000, true), (127385600, true), (127590400, true), (127795200, true), (127918080, true), (128040960, true), (128286720, true), (128778240, true)] 128778240 = true := by decide
private theorem h98_c3 : checkCells p98 128778240 [(129269760, true), (129515520, true), (129638400, true), (129761280, true), (129859584, true), (129957888, true), (130154496, true), (130351104, true), (130547712, true), (130646016, true), (130744320, true), (130940928, true)] 130940928 = true := by decide
private theorem h98_c4 : checkCells p98 130940928 [(131072000, true)] 131072000 = true := by decide
theorem s2_leaf_98 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((1703936 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((2129920 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((1277952 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((1703936 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((770048 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((1540096 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h98_hdr h98_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h98_hdr h98_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h98_hdr h98_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h98_hdr h98_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h98_hdr h98_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h98_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (hc4)))))

private def p149 : LeafParams :=
  ⟨240123904, 2981888, 3088384, 0, 106496, 96256, 192512, 343568, 566169, 12454, [(104857600, 112721920, 155903), (112721920, 119275520, 254872), (119275520, 124518400, 386747), (124518400, 127795200, 537977), (127795200, 129761280, 859147), (129761280, 130547712, 1293036), (130547712, 130940928, 1536646), (130940928, 131072000, 1536646)]⟩
private theorem h149_hdr : checkLeafHeader p149 = true := by decide
private theorem h149_c0 : checkCells p149 (-131072000) [((-126882816), true), ((-122693632), false), ((-114315264), false), ((-97558528), false), ((-64045056), false), (2981888, false), (3088384, false), (53972992, false), (79415296, false), (92136448, false), (98497024, false), (101677312, false)] 101677312 = true := by decide
private theorem h149_c1 : checkCells p149 101677312 [(102472384, false), (103267456, false), (103664992, true), (104062528, true), (104460064, true), (104658832, false), (104857600, false), (108789760, false), (109772800, false), (110755840, false), (111247360, true), (111738880, true)] 111738880 = true := by decide
private theorem h149_c2 : checkCells p149 111738880 [(112230400, true), (112476160, false), (112721920, true), (113541120, false), (114360320, false), (115998720, false), (116817920, false), (117637120, true), (118046720, true), (118456320, true), (118865920, true), (119070720, false)] 119070720 = true := by decide
private theorem h149_c3 : checkCells p149 119070720 [(119275520, false), (119930880, false), (120586240, false), (121896960, false), (122552320, false), (123207680, false), (123863040, true), (124190720, false), (124272640, false), (124354560, true), (124518400, true), (124928000, true)] 124928000 = true := by decide
private theorem h149_c4 : checkCells p149 124928000 [(125337600, false), (126156800, false), (126566400, false), (126976000, false), (127385600, false), (127590400, false), (127692800, true), (127795200, false), (128286720, true), (128778240, false), (129269760, false), (129515520, false)] 129515520 = true := by decide
private theorem h149_c5 : checkCells p149 129515520 [(129638400, true), (129761280, true), (129957888, false), (130154496, false), (130351104, false), (130449408, true), (130498560, true), (130523136, true), (130547712, true), (130572288, true), (130596864, false), (130646016, false)] 130646016 = true := by decide
private theorem h149_c6 : checkCells p149 130646016 [(130695168, false), (130744320, false), (130793472, false), (130842624, false), (130891776, false), (130940928, false), (131006464, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_149 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((2981888 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3088384 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((106496 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((96256 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((192512 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h149_hdr h149_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h149_hdr h149_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h149_hdr h149_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h149_hdr h149_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h149_hdr h149_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h149_hdr h149_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc6 := checkCells_cons_sound h149_hdr h149_c6 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h149_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (intervalNeg_trans hc5 (hc6)))))))

private def p151 : LeafParams :=
  ⟨240123904, 2981888, 3088384, 106496, 212992, 96256, 192512, 343344, 566175, 14624, [(104857600, 112721920, 154367), (112721920, 119275520, 253525), (119275520, 124518400, 382760), (124518400, 127795200, 532610), (127795200, 129761280, 832574), (129761280, 130547712, 1188079), (130547712, 130940928, 1419157), (130940928, 131072000, 1419157)]⟩
private theorem h151_hdr : checkLeafHeader p151 = true := by decide
private theorem h151_c0 : checkCells p151 (-131072000) [((-126882816), true), ((-122693632), false), ((-114315264), false), ((-97558528), false), ((-64045056), false), (2981888, false), (3088384, false), (53972992, false), (79415296, false), (92136448, false), (98497024, false), (101677312, false)] 101677312 = true := by decide
private theorem h151_c1 : checkCells p151 101677312 [(103267456, false), (104062528, false), (104460064, false), (104857600, true), (108789760, false), (110755840, true), (111738880, true), (112230400, false), (112476160, false), (112721920, false), (113541120, false), (114360320, false)] 114360320 = true := by decide
private theorem h151_c2 : checkCells p151 114360320 [(115998720, false), (116817920, false), (117637120, true), (118456320, true), (118865920, false), (119275520, true), (119930880, false), (120586240, false), (121896960, false), (122552320, false), (123207680, false), (123863040, true)] 123863040 = true := by decide
private theorem h151_c3 : checkCells p151 123863040 [(124190720, false), (124354560, true), (124518400, true), (124928000, true), (125337600, false), (126156800, false), (126976000, true), (127385600, false), (127590400, false), (127692800, false), (127795200, false), (128286720, true)] 128286720 = true := by decide
private theorem h151_c4 : checkCells p151 128286720 [(128778240, false), (129269760, false), (129515520, false), (129638400, true), (129761280, true), (129957888, false), (130154496, false), (130351104, false), (130449408, true), (130498560, true), (130547712, true), (130572288, false)] 130572288 = true := by decide
private theorem h151_c5 : checkCells p151 130572288 [(130596864, false), (130646016, false), (130744320, false), (130842624, false), (130891776, false), (130940928, false), (130973696, false), (131006464, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_151 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((2981888 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3088384 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((106496 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((212992 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((96256 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((192512 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h151_hdr h151_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h151_hdr h151_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h151_hdr h151_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h151_hdr h151_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h151_hdr h151_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h151_hdr h151_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h151_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p179 : LeafParams :=
  ⟨240123904, 3088384, 3194880, 106496, 212992, 192512, 385024, 344447, 564303, 14933, [(104857600, 112721920, 153912), (112721920, 119275520, 253093), (119275520, 124518400, 378035), (124518400, 127795200, 536012), (127795200, 129761280, 844221), (129761280, 130547712, 1236800), (130547712, 130940928, 1455327), (130940928, 131072000, 1455327)]⟩
private theorem h179_hdr : checkLeafHeader p179 = true := by decide
private theorem h179_c0 : checkCells p179 (-131072000) [((-126879488), true), ((-122686976), false), ((-114301952), false), ((-97531904), false), ((-63991808), false), (3088384, false), (3194880, false), (54026240, false), (79441920, false), (92149760, false), (98503680, false), (101680640, false)] 101680640 = true := by decide
private theorem h179_c1 : checkCells p179 101680640 [(103269120, false), (104063360, false), (104460480, false), (104857600, true), (108789760, false), (110755840, true), (111738880, false), (112230400, false), (112476160, true), (112721920, true), (113541120, false), (114360320, false)] 114360320 = true := by decide
private theorem h179_c2 : checkCells p179 114360320 [(115998720, false), (117637120, true), (118456320, false), (118865920, false), (119070720, true), (119275520, false), (119930880, false), (120586240, false), (121896960, false), (123207680, false), (123863040, false), (124026880, false)] 124026880 = true := by decide
private theorem h179_c3 : checkCells p179 124026880 [(124190720, true), (124518400, true), (124928000, false), (125337600, false), (126156800, false), (126976000, false), (127385600, false), (127590400, true), (127795200, false), (128286720, false), (128778240, false), (129269760, false)] 129269760 = true := by decide
private theorem h179_c4 : checkCells p179 129269760 [(129515520, true), (129638400, true), (129761280, true), (129957888, false), (130154496, false), (130351104, true), (130449408, true), (130498560, true), (130523136, true), (130547712, true), (130572288, true), (130596864, false)] 130596864 = true := by decide
private theorem h179_c5 : checkCells p179 130596864 [(130646016, false), (130744320, true), (130793472, false), (130842624, false), (130891776, false), (130916352, false), (130940928, false), (130973696, false), (131006464, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_179 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3088384 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3194880 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((106496 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((212992 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((192512 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((385024 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h179_hdr h179_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h179_hdr h179_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h179_hdr h179_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h179_hdr h179_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h179_hdr h179_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h179_hdr h179_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h179_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p206 : LeafParams :=
  ⟨240123904, 3394560, 3407872, 0, 106496, 48128, 96256, 344916, 565317, 12313, [(104857600, 112721920, 154771), (112721920, 119275520, 255838), (119275520, 124518400, 386383), (124518400, 127795200, 544054), (127795200, 129761280, 842546), (129761280, 130547712, 1273990), (130547712, 130940928, 1509307), (130940928, 131072000, 1509307)]⟩
private theorem h206_hdr : checkLeafHeader p206 = true := by decide
private theorem h206_c0 : checkCells p206 (-131072000) [((-126869920), false), ((-122667840), false), ((-114263680), false), ((-97455360), false), ((-63838720), false), (3394560, false), (3407872, false), (54132736, false), (79495168, false), (92176384, false), (98516992, false), (101687296, false)] 101687296 = true := by decide
private theorem h206_c1 : checkCells p206 101687296 [(103272448, false), (104065024, false), (104461312, false), (104857600, false), (108789760, false), (110755840, true), (111738880, false), (112230400, false), (112721920, false), (113541120, false), (114360320, false), (115998720, false)] 115998720 = true := by decide
private theorem h206_c2 : checkCells p206 115998720 [(116817920, false), (117637120, false), (118456320, false), (118865920, false), (119275520, false), (119930880, false), (120586240, false), (121896960, false), (122552320, false), (123207680, false), (123863040, true), (124190720, false)] 124190720 = true := by decide
private theorem h206_c3 : checkCells p206 124190720 [(124354560, false), (124518400, false), (124928000, false), (125337600, false), (126156800, false), (126566400, false), (126976000, false), (127385600, false), (127590400, false), (127795200, true), (128286720, true), (128778240, false)] 128778240 = true := by decide
private theorem h206_c4 : checkCells p206 128778240 [(129269760, false), (129515520, false), (129638400, false), (129761280, true), (129957888, false), (130154496, false), (130351104, false), (130449408, false), (130498560, false), (130547712, false), (130596864, false), (130646016, false)] 130646016 = true := by decide
private theorem h206_c5 : checkCells p206 130646016 [(130744320, false), (130842624, false), (130940928, false), (131006464, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_206 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3394560 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3407872 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((106496 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((48128 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((96256 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h206_hdr h206_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h206_hdr h206_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h206_hdr h206_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h206_hdr h206_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h206_hdr h206_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h206_hdr h206_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h206_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p218 : LeafParams :=
  ⟨240123904, 2981888, 3088384, 212992, 425984, 192512, 385024, 344304, 563683, 20779, [(104857600, 112721920, 152048), (112721920, 119275520, 250613), (119275520, 124518400, 370568), (124518400, 127795200, 525720), (127795200, 129761280, 782009), (129761280, 130547712, 988569), (130547712, 130940928, 988569), (130940928, 131072000, 988569)]⟩
private theorem h218_hdr : checkLeafHeader p218 = true := by decide
private theorem h218_c0 : checkCells p218 (-131072000) [((-128977408), true), ((-126882816), false), ((-122693632), false), ((-114315264), false), ((-97558528), false), ((-64045056), false), (2981888, false), (3088384, false), (53972992, false), (79415296, false), (92136448, false), (98497024, false)] 98497024 = true := by decide
private theorem h218_c1 : checkCells p218 98497024 [(101677312, false), (103267456, false), (104062528, false), (104460064, false), (104658832, true), (104857600, true), (108789760, true), (110755840, true), (111738880, true), (112230400, true), (112291840, false), (112353280, true)] 112353280 = true := by decide
private theorem h218_c2 : checkCells p218 112353280 [(112476160, true), (112721920, true), (113541120, true), (114360320, false), (115998720, false), (116817920, false), (117637120, true), (118456320, true), (118865920, false), (119070720, true), (119275520, true), (119930880, true)] 119930880 = true := by decide
private theorem h218_c3 : checkCells p218 119930880 [(120586240, false), (121896960, false), (123207680, true), (123863040, false), (124026880, false), (124108800, false), (124190720, true), (124354560, true), (124518400, true), (124928000, true), (125337600, false), (126156800, false)] 126156800 = true := by decide
private theorem h218_c4 : checkCells p218 126156800 [(126976000, false), (127385600, false), (127488000, true), (127590400, true), (127795200, true), (128286720, true), (128778240, false), (129269760, false), (129392640, true), (129515520, true), (129576960, true), (129638400, true)] 129638400 = true := by decide
private theorem h218_c5 : checkCells p218 129638400 [(129699840, true), (129761280, true), (129859584, true), (129957888, false), (130154496, false), (130351104, true), (130449408, true), (130498560, true), (130523136, true), (130547712, true), (130560000, true), (130572288, true)] 130572288 = true := by decide
private theorem h218_c6 : checkCells p218 130572288 [(130596864, true), (130621440, true), (130646016, true), (130670592, true), (130695168, true), (130719744, true), (130744320, true), (130768896, true), (130793472, false), (130842624, false), (130891776, false), (130940928, false)] 130940928 = true := by decide
private theorem h218_c7 : checkCells p218 130940928 [(131006464, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_218 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((2981888 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3088384 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((212992 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((425984 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((192512 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((385024 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h218_hdr h218_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h218_hdr h218_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h218_hdr h218_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h218_hdr h218_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h218_hdr h218_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h218_hdr h218_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc6 := checkCells_cons_sound h218_hdr h218_c6 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc7 := checkCells_cons_sound h218_hdr h218_c7 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h218_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (intervalNeg_trans hc5 (intervalNeg_trans hc6 (hc7))))))))

private def p257 : LeafParams :=
  ⟨240123904, 2981888, 3407872, 0, 425984, 1155072, 1540096, 347313, 556425, 25947, [(104857600, 112721920, 150166), (112721920, 119275520, 247579), (119275520, 124518400, 378464), (124518400, 127795200, 577338), (127795200, 129761280, 774135), (129761280, 130547712, 774135), (130547712, 130940928, 774135), (130940928, 131072000, 774135)]⟩
private theorem h257_hdr : checkLeafHeader p257 = true := by decide
private theorem h257_c0 : checkCells p257 (-131072000) [((-126882816), true), ((-122693632), false), ((-114315264), false), ((-97558528), false), ((-64045056), false), (2981888, false), (3407872, false), (54132736, false), (79495168, false), (92176384, false), (98516992, false), (101687296, false)] 101687296 = true := by decide
private theorem h257_c1 : checkCells p257 101687296 [(103272448, false), (104065024, true), (104857600, true), (108789760, false), (110755840, false), (111738880, true), (112230400, true), (112721920, true), (114360320, true), (115998720, false), (117637120, false), (118046720, true)] 118046720 = true := by decide
private theorem h257_c2 : checkCells p257 118046720 [(118456320, true), (119275520, true), (120586240, false), (121896960, false), (122552320, false), (122880000, false), (123207680, true), (123863040, true), (124518400, true), (125337600, false), (126156800, false), (126566400, true)] 126566400 = true := by decide
private theorem h257_c3 : checkCells p257 126566400 [(126976000, true), (127180800, true), (127385600, true), (127590400, true), (127795200, true), (128040960, true), (128286720, false), (128778240, false), (129269760, true), (129515520, true), (129638400, true), (129761280, true)] 129761280 = true := by decide
private theorem h257_c4 : checkCells p257 129761280 [(129810432, true), (129859584, true), (129957888, true), (130007040, true), (130056192, true), (130105344, true), (130154496, true), (130203648, true), (130252800, true), (130301952, false), (130351104, false), (130449408, false)] 130449408 = true := by decide
private theorem h257_c5 : checkCells p257 130449408 [(130547712, false), (130744320, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_257 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((2981888 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3407872 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((425984 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((1155072 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((1540096 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h257_hdr h257_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h257_hdr h257_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h257_hdr h257_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h257_hdr h257_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h257_hdr h257_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h257_hdr h257_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h257_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p284 : LeafParams :=
  ⟨240123904, 2555904, 2981888, 0, 425984, 1540096, 1925120, 346250, 555974, 26775, [(104857600, 112721920, 149702), (112721920, 119275520, 248707), (119275520, 124518400, 388611), (124518400, 127795200, 592280), (127795200, 129761280, 769317), (129761280, 130547712, 769317), (130547712, 130940928, 769317), (130940928, 131072000, 769317)]⟩
private theorem h284_hdr : checkLeafHeader p284 = true := by decide
private theorem h284_c0 : checkCells p284 (-131072000) [((-126896128), true), ((-122720256), false), ((-114368512), false), ((-97665024), false), ((-64258048), false), (2555904, false), (2981888, false), (53919744, false), (79388672, false), (92123136, false), (98490368, false), (101673984, false)] 101673984 = true := by decide
private theorem h284_c1 : checkCells p284 101673984 [(103265792, true), (104857600, true), (108789760, false), (110755840, false), (111738880, true), (112721920, true), (114360320, false), (115998720, false), (116817920, false), (117637120, true), (118456320, true), (119275520, false)] 119275520 = true := by decide
private theorem h284_c2 : checkCells p284 119275520 [(121896960, true), (122552320, false), (123207680, true), (123863040, true), (124518400, false), (125337600, false), (125747200, false), (126156800, true), (126976000, true), (127385600, true), (127795200, true), (128040960, false)] 128040960 = true := by decide
private theorem h284_c3 : checkCells p284 128040960 [(128286720, false), (128778240, false), (129269760, true), (129515520, true), (129761280, true), (129859584, true), (129957888, true), (130056192, false), (130154496, false), (130351104, false), (130547712, false), (130744320, false)] 130744320 = true := by decide
private theorem h284_c4 : checkCells p284 130744320 [(130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_284 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((2555904 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((2981888 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((425984 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((1540096 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((1925120 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h284_hdr h284_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h284_hdr h284_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h284_hdr h284_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h284_hdr h284_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h284_hdr h284_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h284_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (hc4)))))

private def p299 : LeafParams :=
  ⟨240123904, 2981888, 3407872, 1703936, 2555904, 770048, 1540096, 351326, 545269, 2052, [(104857600, 112721920, 138490), (112721920, 119275520, 153854), (119275520, 124518400, 153854), (124518400, 127795200, 534561), (127795200, 129761280, 2633346), (129761280, 130547712, 2633346), (130547712, 130940928, 2633346), (130940928, 131072000, 2633346)]⟩
private theorem h299_hdr : checkLeafHeader p299 = true := by decide
private theorem h299_c0 : checkCells p299 (-131072000) [((-126882816), true), ((-122693632), false), ((-114315264), false), ((-97558528), false), ((-64045056), false), (2981888, false), (3407872, false), (54132736, false), (79495168, false), (92176384, false), (98516992, false), (101687296, false)] 101687296 = true := by decide
private theorem h299_c1 : checkCells p299 101687296 [(103272448, false), (104857600, true), (108789760, false), (110755840, false), (111738880, true), (112230400, true), (112721920, true), (113541120, true), (114360320, true), (115998720, true), (117637120, true), (119275520, false)] 119275520 = true := by decide
private theorem h299_c2 : checkCells p299 119275520 [(121896960, false), (124518400, true), (126156800, false), (126208000, false), (126233600, false), (126259200, true), (126361600, true), (126566400, false), (126976000, false), (127795200, false), (129761280, false), (130547712, false)] 130547712 = true := by decide
private theorem h299_c3 : checkCells p299 130547712 [(130940928, false), (131006464, false), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_299 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((2981888 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3407872 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((1703936 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((2555904 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((770048 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((1540096 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h299_hdr h299_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h299_hdr h299_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h299_hdr h299_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h299_hdr h299_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h299_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (hc3))))

private def p344 : LeafParams :=
  ⟨240123904, 3461120, 3474432, 0, 106496, 48128, 96256, 346049, 563892, 12340, [(104857600, 112721920, 156180), (112721920, 119275520, 260559), (119275520, 124518400, 379766), (124518400, 127795200, 554740), (127795200, 129761280, 816296), (129761280, 130547712, 1360231), (130547712, 130940928, 1463825), (130940928, 131072000, 1463825)]⟩
private theorem h344_hdr : checkLeafHeader p344 = true := by decide
private theorem h344_c0 : checkCells p344 (-131072000) [((-126867840), false), ((-122663680), false), ((-114255360), false), ((-97438720), false), ((-63805440), false), (3461120, false), (3474432, false), (54166016, false), (79511808, false), (92184704, false), (98521152, false), (101689376, false)] 101689376 = true := by decide
private theorem h344_c1 : checkCells p344 101689376 [(103273488, true), (103669516, true), (104065544, true), (104461572, true), (104857600, true), (108789760, false), (110755840, false), (111738880, false), (112230400, false), (112721920, false), (114360320, true), (115998720, false)] 115998720 = true := by decide
private theorem h344_c2 : checkCells p344 115998720 [(116817920, false), (117637120, false), (118456320, true), (118865920, false), (119275520, false), (119930880, false), (120586240, false), (121896960, false), (122552320, false), (122880000, false), (123207680, true), (123371520, true)] 123371520 = true := by decide
private theorem h344_c3 : checkCells p344 123371520 [(123535360, true), (123617280, true), (123699200, true), (123781120, true), (123863040, true), (124026880, true), (124190720, true), (124354560, false), (124518400, true), (124928000, true), (125337600, false), (126156800, false)] 126156800 = true := by decide
private theorem h344_c4 : checkCells p344 126156800 [(126566400, false), (126976000, false), (127385600, true), (127590400, false), (127692800, false), (127795200, false), (128040960, false), (128286720, false), (128778240, false), (129269760, false), (129515520, false), (129638400, false)] 129638400 = true := by decide
private theorem h344_c5 : checkCells p344 129638400 [(129699840, false), (129761280, false), (129957888, false), (130154496, false), (130351104, false), (130449408, false), (130547712, false), (130646016, false), (130744320, false), (130842624, false), (130940928, false), (131006464, false)] 131006464 = true := by decide
private theorem h344_c6 : checkCells p344 131006464 [(131072000, false)] 131072000 = true := by decide
theorem s2_leaf_344 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3461120 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3474432 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((106496 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((48128 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((96256 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h344_hdr h344_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h344_hdr h344_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h344_hdr h344_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h344_hdr h344_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h344_hdr h344_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h344_hdr h344_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc6 := checkCells_cons_sound h344_hdr h344_c6 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h344_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (intervalNeg_trans hc5 (hc6)))))))

private def p355 : LeafParams :=
  ⟨240123904, 3567616, 3620864, 0, 106496, 0, 192512, 346528, 563267, 12458, [(104857600, 112721920, 155016), (112721920, 119275520, 254615), (119275520, 124518400, 386680), (124518400, 127795200, 538020), (127795200, 129761280, 859311), (129761280, 130547712, 1293330), (130547712, 130940928, 1537013), (130940928, 131072000, 1537013)]⟩
private theorem h355_hdr : checkLeafHeader p355 = true := by decide
private theorem h355_c0 : checkCells p355 (-131072000) [((-128968256), true), ((-126864512), false), ((-122657024), false), ((-114242048), false), ((-97412096), false), ((-63752192), false), (3567616, false), (3620864, false), (54239232, false), (79548416, false), (92203008, false), (98530304, false)] 98530304 = true := by decide
private theorem h355_c1 : checkCells p355 98530304 [(101693952, false), (102484864, false), (103275776, false), (103671232, true), (104066688, true), (104264416, true), (104462144, false), (104659872, false), (104857600, false), (108789760, false), (109772800, false), (110755840, true)] 110755840 = true := by decide
private theorem h355_c2 : checkCells p355 110755840 [(111247360, true), (111738880, true), (112230400, true), (112476160, true), (112721920, true), (113541120, true), (114360320, false), (115998720, false), (116817920, true), (117227520, true), (117637120, true), (118046720, true)] 118046720 = true := by decide
private theorem h355_c3 : checkCells p355 118046720 [(118456320, true), (118865920, true), (119070720, false), (119275520, true), (119930880, true), (120586240, false), (121896960, false), (122552320, false), (123207680, true), (123535360, true), (123863040, true), (124190720, true)] 124190720 = true := by decide
private theorem h355_c4 : checkCells p355 124190720 [(124272640, false), (124354560, true), (124518400, true), (124723200, true), (124928000, false), (125337600, false), (126156800, false), (126566400, false), (126976000, true), (127385600, true), (127590400, false), (127692800, true)] 127692800 = true := by decide
private theorem h355_c5 : checkCells p355 127692800 [(127795200, true), (128040960, false), (128286720, false), (128778240, false), (129269760, false), (129515520, false), (129576960, true), (129638400, true), (129699840, true), (129761280, false), (129957888, true), (130154496, false)] 130154496 = true := by decide
private theorem h355_c6 : checkCells p355 130154496 [(130351104, false), (130400256, true), (130449408, true), (130473984, true), (130486272, true), (130492416, true), (130498560, true), (130504704, true), (130510848, true), (130516992, true), (130523136, true), (130529280, true)] 130529280 = true := by decide
private theorem h355_c7 : checkCells p355 130529280 [(130535424, true), (130547712, true), (130560000, true), (130572288, true), (130596864, true), (130646016, true), (130695168, true), (130719744, true), (130744320, true), (130768896, true), (130793472, true), (130818048, true)] 130818048 = true := by decide
private theorem h355_c8 : checkCells p355 130818048 [(130842624, true), (130867200, false), (130891776, false), (130940928, false), (131006464, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_355 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3567616 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3620864 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((106496 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((192512 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h355_hdr h355_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h355_hdr h355_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h355_hdr h355_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h355_hdr h355_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h355_hdr h355_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h355_hdr h355_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc6 := checkCells_cons_sound h355_hdr h355_c6 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc7 := checkCells_cons_sound h355_hdr h355_c7 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc8 := checkCells_cons_sound h355_hdr h355_c8 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h355_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (intervalNeg_trans hc5 (intervalNeg_trans hc6 (intervalNeg_trans hc7 (hc8)))))))))

private def p446 : LeafParams :=
  ⟨240123904, 4259840, 4472832, 212992, 425984, 192512, 385024, 358116, 546565, 21055, [(104857600, 112721920, 188853), (112721920, 119275520, 251914), (119275520, 124518400, 376873), (124518400, 127795200, 535029), (127795200, 129761280, 789892), (129761280, 130547712, 1003853), (130547712, 130940928, 1003853), (130940928, 131072000, 1003853)]⟩
private theorem h446_hdr : checkLeafHeader p446 = true := by decide
private theorem h446_c0 : checkCells p446 (-131072000) [((-126842880), true), ((-122613760), false), ((-114155520), false), ((-97239040), false), ((-63406080), false), (4259840, false), (4472832, false), (54665216, false), (79761408, false), (92309504, false), (98583552, false), (101720576, false)] 101720576 = true := by decide
private theorem h446_c1 : checkCells p446 101720576 [(103289088, true), (104073344, false), (104465472, false), (104857600, false), (108789760, false), (110755840, false), (112721920, false), (114360320, false), (115998720, false), (117637120, true), (118456320, false), (118865920, false)] 118865920 = true := by decide
private theorem h446_c2 : checkCells p446 118865920 [(119275520, true), (119930880, false), (120586240, false), (121896960, false), (123207680, false), (123863040, false), (124190720, true), (124518400, true), (125337600, true), (126156800, false), (126976000, false), (127385600, false)] 127385600 = true := by decide
private theorem h446_c3 : checkCells p446 127385600 [(127590400, true), (127795200, false), (128286720, false), (128778240, false), (129269760, false), (129515520, true), (129638400, true), (129761280, true), (129859584, false), (129957888, false), (130154496, false), (130351104, false)] 130351104 = true := by decide
private theorem h446_c4 : checkCells p446 130351104 [(130449408, false), (130547712, true), (130596864, false), (130646016, false), (130744320, false), (130842624, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_446 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((4259840 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((4472832 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((212992 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((425984 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((192512 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((385024 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h446_hdr h446_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h446_hdr h446_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h446_hdr h446_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h446_hdr h446_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h446_hdr h446_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h446_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (hc4)))))

private def p449 : LeafParams :=
  ⟨240123904, 4259840, 4685824, 0, 212992, 385024, 577536, 366054, 535046, 18359, [(104857600, 112721920, 236958), (112721920, 119275520, 252093), (119275520, 124518400, 383448), (124518400, 127795200, 564539), (127795200, 129761280, 867989), (129761280, 130547712, 1124677), (130547712, 130940928, 1124677), (130940928, 131072000, 1124677)]⟩
private theorem h449_hdr : checkLeafHeader p449 = true := by decide
private theorem h449_c0 : checkCells p449 (-131072000) [((-126842880), true), ((-122613760), false), ((-114155520), false), ((-97239040), false), ((-63406080), false), (4259840, false), (4685824, false), (54771712, false), (79814656, false), (92336128, false), (98596864, false), (100162048, false)] 100162048 = true := by decide
private theorem h449_c1 : checkCells p449 100162048 [(101727232, false), (103292416, false), (104075008, false), (104270656, false), (104466304, true), (104857600, false), (108789760, false), (112721920, false), (115998720, false), (117637120, false), (118456320, false), (118865920, true)] 118865920 = true := by decide
private theorem h449_c2 : checkCells p449 118865920 [(119275520, true), (119930880, false), (120586240, false), (121896960, false), (123207680, false), (123863040, false), (124190720, true), (124518400, true), (125337600, true), (126156800, false), (126976000, false), (127385600, true)] 127385600 = true := by decide
private theorem h449_c3 : checkCells p449 127385600 [(127590400, false), (127795200, false), (128286720, false), (128778240, false), (129024000, false), (129269760, true), (129392640, true), (129515520, true), (129576960, true), (129607680, true), (129638400, true), (129699840, true)] 129699840 = true := by decide
private theorem h449_c4 : checkCells p449 129699840 [(129761280, true), (129859584, true), (129957888, false), (130154496, false), (130351104, true), (130449408, false), (130498560, false), (130547712, true), (130596864, true), (130646016, false), (130744320, false), (130940928, false)] 130940928 = true := by decide
private theorem h449_c5 : checkCells p449 130940928 [(131072000, false)] 131072000 = true := by decide
theorem s2_leaf_449 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((4259840 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((4685824 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((212992 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((385024 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((577536 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h449_hdr h449_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h449_hdr h449_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h449_hdr h449_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h449_hdr h449_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h449_hdr h449_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h449_hdr h449_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h449_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p481 : LeafParams :=
  ⟨240123904, 5005312, 5111808, 0, 212992, 0, 385024, 386414, 507287, 18628, [(91750400, 104857600, 56254), (104857600, 112721920, 212256), (112721920, 119275520, 281110), (119275520, 124518400, 406680), (124518400, 127795200, 576160), (127795200, 129761280, 882465), (129761280, 130547712, 1134582), (130547712, 130940928, 1134582), (130940928, 131072000, 1134582)]⟩
private theorem h481_hdr : checkLeafHeader p481 = true := by decide
private theorem h481_c0 : checkCells p481 (-131072000) [((-126819584), true), ((-122567168), false), ((-114062336), false), ((-97052672), false), ((-63033344), false), (5005312, false), (5111808, false), (48431104, false), (70090752, false), (91750400, false), (98304000, false), (101580800, false)] 101580800 = true := by decide
private theorem h481_c1 : checkCells p481 101580800 [(102400000, true), (103219200, true), (104038400, true), (104448000, true), (104857600, true), (106823680, false), (108789760, false), (110755840, false), (111738880, false), (112721920, false), (114360320, true), (115998720, false)] 115998720 = true := by decide
private theorem h481_c2 : checkCells p481 115998720 [(117637120, true), (118456320, true), (118865920, true), (119070720, true), (119275520, true), (119930880, true), (120586240, false), (121896960, false), (123207680, true), (123863040, false), (124026880, false), (124190720, true)] 124190720 = true := by decide
private theorem h481_c3 : checkCells p481 124190720 [(124518400, true), (124928000, true), (125337600, false), (126156800, false), (126976000, false), (127385600, false), (127590400, true), (127795200, true), (128286720, true), (128778240, false), (129269760, false), (129392640, true)] 129392640 = true := by decide
private theorem h481_c4 : checkCells p481 129392640 [(129515520, true), (129576960, true), (129638400, true), (129699840, true), (129761280, true), (129859584, true), (129957888, false), (130154496, true), (130351104, true), (130449408, true), (130498560, true), (130547712, true)] 130547712 = true := by decide
private theorem h481_c5 : checkCells p481 130547712 [(130572288, true), (130596864, true), (130646016, true), (130695168, true), (130744320, false), (130842624, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_481 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((5005312 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((5111808 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((212992 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((385024 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h481_hdr h481_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h481_hdr h481_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h481_hdr h481_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h481_hdr h481_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h481_hdr h481_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h481_hdr h481_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h481_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p501 : LeafParams :=
  ⟨240123904, 3407872, 3833856, 425984, 851968, 1540096, 2310144, 353223, 545938, 32393, [(104857600, 112721920, 150210), (112721920, 119275520, 250900), (119275520, 124518400, 387585), (124518400, 127795200, 563143), (127795200, 129761280, 692262), (129761280, 130547712, 692262), (130547712, 130940928, 692262), (130940928, 131072000, 692262)]⟩
private theorem h501_hdr : checkLeafHeader p501 = true := by decide
private theorem h501_c0 : checkCells p501 (-131072000) [((-122667008), true), ((-114262016), false), ((-97452032), false), ((-63832064), false), (3407872, false), (3833856, false), (54345728, false), (79601664, false), (92229632, false), (98543616, false), (101700608, false), (104857600, true)] 104857600 = true := by decide
private theorem h501_c1 : checkCells p501 104857600 [(108789760, false), (110755840, true), (112721920, true), (115998720, true), (117637120, true), (119275520, true), (121896960, true), (123207680, true), (124518400, true), (125337600, false), (126156800, true), (126976000, true)] 126976000 = true := by decide
private theorem h501_c2 : checkCells p501 126976000 [(127385600, true), (127795200, true), (128286720, true), (128778240, false), (129269760, true), (129515520, true), (129761280, true), (129957888, true), (130154496, true), (130351104, false), (130547712, false), (130744320, false)] 130744320 = true := by decide
private theorem h501_c3 : checkCells p501 130744320 [(130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_501 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3407872 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3833856 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((425984 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((851968 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((1540096 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((2310144 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h501_hdr h501_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h501_hdr h501_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h501_hdr h501_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h501_hdr h501_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h501_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (hc3))))

private def p526 : LeafParams :=
  ⟨240123904, 5537792, 5963776, 0, 425984, 385024, 770048, 409855, 471767, 27323, [(91750400, 104857600, 80018), (104857600, 112721920, 283217), (112721920, 119275520, 283217), (119275520, 124518400, 414467), (124518400, 127795200, 597693), (127795200, 129761280, 815126), (129761280, 130547712, 815126), (130547712, 130940928, 815126), (130940928, 131072000, 815126)]⟩
private theorem h526_hdr : checkLeafHeader p526 = true := by decide
private theorem h526_c0 : checkCells p526 (-131072000) [((-122533888), true), ((-113995776), false), ((-96919552), false), ((-62767104), false), (5537792, false), (5963776, false), (48857088, false), (70303744, false), (81027072, false), (91750400, false), (98304000, false), (101580800, true)] 101580800 = true := by decide
private theorem h526_c1 : checkCells p526 101580800 [(103219200, false), (104038400, false), (104857600, true), (108789760, false), (112721920, false), (115998720, false), (117637120, false), (118456320, false), (119275520, true), (120586240, true), (121896960, false), (123207680, false)] 123207680 = true := by decide
private theorem h526_c2 : checkCells p526 123207680 [(123863040, true), (124518400, true), (125337600, false), (126156800, false), (126976000, false), (127385600, false), (127795200, true), (128286720, true), (128778240, false), (129269760, false), (129515520, false), (129761280, true)] 129761280 = true := by decide
private theorem h526_c3 : checkCells p526 129761280 [(129957888, true), (130154496, false), (130351104, false), (130547712, false), (130744320, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_526 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((5537792 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((5963776 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((425984 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((385024 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((770048 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h526_hdr h526_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h526_hdr h526_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h526_hdr h526_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h526_hdr h526_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h526_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (hc3))))

private def p555 : LeafParams :=
  ⟨240123904, 5111808, 6815744, 3407872, 5111808, 0, 1540096, 403238, 471737, 0, [(91750400, 104857600, 91170), (104857600, 112721920, 187285), (112721920, 119275520, 187285), (119275520, 124518400, 187285), (124518400, 127795200, 575422), (127795200, 129761280, 2937191), (129761280, 130547712, 2937191), (130547712, 130940928, 2937191), (130940928, 131072000, 2937191)]⟩
private theorem h555_hdr : checkLeafHeader p555 = true := by decide
private theorem h555_c0 : checkCells p555 (-131072000) [((-114049024), true), ((-97026048), false), ((-62980096), false), (5111808, false), (6815744, false), (49283072, false), (70516736, false), (91750400, false), (98304000, false), (104857600, true), (108789760, false), (112721920, false)] 112721920 = true := by decide
private theorem h555_c1 : checkCells p555 112721920 [(115998720, false), (119275520, false), (121896960, false), (124518400, false), (126156800, false), (126976000, false), (127795200, false), (129761280, false), (130547712, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_555 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((5111808 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((6815744 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((3407872 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((5111808 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((1540096 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h555_hdr h555_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h555_hdr h555_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h555_hdr hbR (intervalNeg_trans hc0 (hc1))

private def p577 : LeafParams :=
  ⟨240123904, 8519680, 10223616, 0, 851968, 0, 1540096, 407377, 478455, 38191, [(91750400, 104857600, 66548), (104857600, 112721920, 188469), (112721920, 119275520, 280852), (119275520, 124518400, 402904), (124518400, 127795200, 539250), (127795200, 129761280, 574954), (129761280, 130547712, 574954), (130547712, 130940928, 574954), (130940928, 131072000, 574954)]⟩
private theorem h577_hdr : checkLeafHeader p577 = true := by decide
private theorem h577_c0 : checkCells p577 (-131072000) [((-113623040), true), ((-96174080), false), ((-61276160), false), ((-26378240), false), (8519680, false), (10223616, false), (50987008, false), (71368704, false), (91750400, false), (98304000, false), (101580800, false), (104857600, true)] 104857600 = true := by decide
private theorem h577_c1 : checkCells p577 104857600 [(108789760, true), (110755840, false), (112721920, true), (115998720, true), (117637120, false), (119275520, true), (121896960, true), (123207680, true), (124518400, true), (125337600, true), (126156800, false), (126976000, true)] 126976000 = true := by decide
private theorem h577_c2 : checkCells p577 126976000 [(127795200, true), (128286720, true), (128778240, true), (129269760, true), (129761280, true), (130154496, false), (130547712, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_577 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((8519680 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((10223616 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((851968 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((1540096 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h577_hdr h577_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h577_hdr h577_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h577_hdr h577_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h577_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (hc2)))

private def p604 : LeafParams :=
  ⟨240123904, 13631488, 27262976, 13631488, 27262976, 0, 6160384, 411190, 431227, 0, [(112721920, 119275520, 399657), (119275520, 124518400, 1528891), (124518400, 127795200, 1528891), (127795200, 129761280, 1528891), (129761280, 130547712, 1528891), (130547712, 130940928, 1528891), (130940928, 131072000, 1528891)]⟩
private theorem h604_hdr : checkLeafHeader p604 = true := by decide
private theorem h604_c0 : checkCells p604 (-131072000) [((-58720256), true), ((-22544384), false), (13631488, false), (27262976, false), (69992448, false), (112721920, false), (119275520, false), (124518400, false), (127795200, false), (129761280, false), (130547712, false), (130940928, false)] 130940928 = true := by decide
private theorem h604_c1 : checkCells p604 130940928 [(131072000, false)] 131072000 = true := by decide
theorem s2_leaf_604 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((13631488 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((27262976 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((13631488 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((27262976 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((6160384 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h604_hdr h604_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h604_hdr h604_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h604_hdr hbR (intervalNeg_trans hc0 (hc1))

end Erdos1038.Stage2Cert09
