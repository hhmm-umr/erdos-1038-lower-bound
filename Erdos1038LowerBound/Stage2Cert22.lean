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
# Stage 2 Pure-Kernel Leaf Certificates — Shard 22

Verifies 26 Stage-2 leaves (1398 adaptive `t`-cells) using pure-kernel `by decide`.
-/

@[expose] public section

open scoped Real
open Polynomial Erdos1038.Canonical Erdos1038.CellEval

namespace Erdos1038.Stage2Cert22

private def p4 : LeafParams :=
  ⟨240123904, 0, 851968, 851968, 1703936, 0, 770048, 207160, 740617, 717, [(119275520, 124518400, 127165), (124518400, 127795200, 127165), (127795200, 129761280, 699999), (129761280, 130547712, 3274043), (130547712, 130940928, 3274043), (130940928, 131072000, 3274043)]⟩
private theorem h4_hdr : checkLeafHeader p4 = true := by decide
private theorem h4_c0 : checkCells p4 (-131072000) [((-122880000), true), ((-114688000), false), ((-98304000), false), ((-65536000), false), (0, false), (851968, false), (60063744, false), (89669632, false), (104472576, false), (111874048, false), (115574784, false), (117425152, false)] 117425152 = true := by decide
private theorem h4_c1 : checkCells p4 117425152 [(119275520, true), (121896960, true), (123207680, true), (124518400, true), (126156800, true), (126976000, false), (127795200, false), (128778240, false), (128901120, false), (128962560, false), (129024000, true), (129269760, false)] 129269760 = true := by decide
private theorem h4_c2 : checkCells p4 129269760 [(129761280, false), (130547712, false), (130940928, false), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_4 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((851968 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((851968 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((1703936 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((770048 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h4_hdr h4_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h4_hdr h4_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h4_hdr h4_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h4_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (hc2)))

private def p24 : LeafParams :=
  ⟨240123904, 1064960, 1277952, 851968, 1703936, 770048, 1540096, 223338, 718635, 33506, [(119275520, 124518400, 189411), (124518400, 127795200, 310865), (127795200, 129761280, 366893), (129761280, 130547712, 366893), (130547712, 130940928, 366893), (130940928, 131072000, 366893)]⟩
private theorem h24_hdr : checkLeafHeader p24 = true := by decide
private theorem h24_c0 : checkCells p24 (-131072000) [((-126942720), true), ((-122813440), false), ((-114554880), false), ((-98037760), false), ((-65003520), false), (1064960, false), (1277952, false), (60276736, false), (89776128, false), (104525824, false), (111900672, false), (115588096, false)] 115588096 = true := by decide
private theorem h24_c1 : checkCells p24 115588096 [(117431808, false), (119275520, true), (121896960, false), (122552320, false), (123207680, true), (123863040, true), (124190720, true), (124518400, true), (125337600, true), (126156800, false), (126976000, true), (127385600, true)] 127385600 = true := by decide
private theorem h24_c2 : checkCells p24 127385600 [(127590400, true), (127795200, true), (127918080, true), (128040960, true), (128286720, true), (128778240, true), (129024000, true), (129269760, true), (129515520, true), (129638400, true), (129761280, true), (129859584, true)] 129859584 = true := by decide
private theorem h24_c3 : checkCells p24 129859584 [(129957888, true), (130056192, true), (130154496, true), (130351104, true), (130547712, false), (130744320, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_24 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((1064960 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((1277952 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((851968 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((1703936 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((770048 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((1540096 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h24_hdr h24_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h24_hdr h24_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h24_hdr h24_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h24_hdr h24_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h24_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (hc3))))

private def p33 : LeafParams :=
  ⟨240123904, 851968, 1703936, 851968, 1703936, 1540096, 2310144, 284207, 635132, 39047, [(112721920, 119275520, 167658), (119275520, 124518400, 294588), (124518400, 127795200, 412504), (127795200, 129761280, 445397), (129761280, 130547712, 445397), (130547712, 130940928, 445397), (130940928, 131072000, 445397)]⟩
private theorem h33_hdr : checkLeafHeader p33 = true := by decide
private theorem h33_c0 : checkCells p33 (-131072000) [((-129010688), true), ((-126949376), false), ((-122826752), false), ((-114581504), false), ((-98091008), false), ((-65110016), false), (851968, false), (1703936, false), (57212928, false), (84967424, false), (98844672, false), (105783296, false)] 105783296 = true := by decide
private theorem h33_c1 : checkCells p33 105783296 [(109252608, false), (110119936, false), (110987264, true), (111854592, true), (112288256, true), (112721920, true), (115998720, false), (116817920, false), (117227520, true), (117637120, true), (118456320, true), (119275520, true)] 119275520 = true := by decide
private theorem h33_c2 : checkCells p33 119275520 [(120586240, false), (121896960, false), (122224640, true), (122552320, true), (122880000, true), (123207680, true), (123535360, true), (123863040, true), (124190720, true), (124518400, true), (125337600, true), (126156800, true)] 126156800 = true := by decide
private theorem h33_c3 : checkCells p33 126156800 [(126976000, true), (127385600, true), (127590400, true), (127795200, true), (127918080, true), (128040960, true), (128286720, true), (128532480, true), (128778240, true), (128901120, true), (129024000, true), (129085440, true)] 129085440 = true := by decide
private theorem h33_c4 : checkCells p33 129085440 [(129146880, true), (129208320, true), (129269760, true), (129331200, true), (129361920, true), (129392640, true), (129423360, true), (129454080, true), (129484800, true), (129515520, true), (129546240, true), (129576960, true)] 129576960 = true := by decide
private theorem h33_c5 : checkCells p33 129576960 [(129607680, true), (129638400, true), (129669120, true), (129699840, true), (129730560, true), (129761280, true), (129785856, true), (129810432, true), (129859584, true), (129908736, true), (129957888, true), (130007040, true)] 130007040 = true := by decide
private theorem h33_c6 : checkCells p33 130007040 [(130056192, true), (130154496, true), (130252800, true), (130351104, true), (130449408, true), (130547712, false), (130646016, false), (130744320, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_33 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((851968 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((1703936 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((851968 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((1703936 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((1540096 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((2310144 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h33_hdr h33_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h33_hdr h33_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h33_hdr h33_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h33_hdr h33_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h33_hdr h33_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h33_hdr h33_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc6 := checkCells_cons_sound h33_hdr h33_c6 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h33_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (intervalNeg_trans hc5 (hc6)))))))

private def p47 : LeafParams :=
  ⟨240123904, 1703936, 1916928, 0, 212992, 0, 385024, 275862, 656052, 15775, [(112721920, 119275520, 166361), (119275520, 124518400, 301007), (124518400, 127795200, 459905), (127795200, 129761280, 729969), (129761280, 130547712, 950609), (130547712, 130940928, 950609), (130940928, 131072000, 950609)]⟩
private theorem h47_hdr : checkLeafHeader p47 = true := by decide
private theorem h47_c0 : checkCells p47 (-131072000) [((-126922752), true), ((-122773504), false), ((-114475008), false), ((-97878016), false), ((-64684032), false), (1703936, false), (1916928, false), (57319424, false), (85020672, false), (98871296, false), (105796608, false), (109259264, false)] 109259264 = true := by decide
private theorem h47_c1 : checkCells p47 109259264 [(110990592, false), (111856256, false), (112289088, false), (112721920, true), (115998720, true), (117637120, true), (118456320, false), (118865920, false), (119070720, true), (119275520, true), (120586240, true), (121896960, false)] 121896960 = true := by decide
private theorem h47_c2 : checkCells p47 121896960 [(123207680, true), (123863040, false), (124026880, false), (124190720, true), (124354560, true), (124518400, true), (124928000, false), (125337600, false), (126156800, false), (126976000, false), (127385600, false), (127590400, true)] 127590400 = true := by decide
private theorem h47_c3 : checkCells p47 127590400 [(127795200, true), (128286720, true), (128778240, false), (129269760, false), (129392640, true), (129515520, true), (129576960, true), (129638400, true), (129699840, true), (129761280, true), (129859584, true), (129957888, false)] 129957888 = true := by decide
private theorem h47_c4 : checkCells p47 129957888 [(130154496, true), (130351104, true), (130449408, true), (130498560, true), (130523136, true), (130547712, true), (130572288, true), (130596864, true), (130646016, true), (130695168, false), (130744320, false), (130842624, false)] 130842624 = true := by decide
private theorem h47_c5 : checkCells p47 130842624 [(130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_47 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((1703936 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((1916928 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((212992 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((385024 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h47_hdr h47_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h47_hdr h47_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h47_hdr h47_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h47_hdr h47_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h47_hdr h47_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h47_hdr h47_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h47_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p69 : LeafParams :=
  ⟨240123904, 2129920, 2342912, 0, 212992, 385024, 770048, 280176, 650155, 16198, [(112721920, 119275520, 167721), (119275520, 124518400, 295710), (124518400, 127795200, 475542), (127795200, 129761280, 771310), (129761280, 130547712, 979877), (130547712, 130940928, 979877), (130940928, 131072000, 979877)]⟩
private theorem h69_hdr : checkLeafHeader p69 = true := by decide
private theorem h69_c0 : checkCells p69 (-131072000) [((-128990720), true), ((-126909440), false), ((-122746880), false), ((-114421760), false), ((-97771520), false), ((-64471040), false), (2129920, false), (2342912, false), (57532416, false), (85127168, false), (98924544, false), (105823232, false)] 105823232 = true := by decide
private theorem h69_c1 : checkCells p69 105823232 [(109272576, false), (110997248, false), (111859584, false), (112290752, true), (112721920, true), (115998720, false), (117637120, false), (118456320, false), (118661120, true), (118865920, true), (119275520, true), (120586240, true)] 120586240 = true := by decide
private theorem h69_c2 : checkCells p69 120586240 [(121896960, false), (123207680, false), (123535360, false), (123699200, false), (123863040, true), (124190720, true), (124518400, true), (125337600, false), (126156800, false), (126976000, false), (127180800, true), (127385600, true)] 127385600 = true := by decide
private theorem h69_c3 : checkCells p69 127385600 [(127590400, true), (127795200, false), (128286720, false), (128778240, false), (129269760, true), (129392640, true), (129515520, true), (129576960, true), (129638400, true), (129699840, true), (129761280, true), (129810432, true)] 129810432 = true := by decide
private theorem h69_c4 : checkCells p69 129810432 [(129859584, false), (129957888, false), (130154496, true), (130351104, true), (130400256, true), (130449408, true), (130473984, true), (130498560, true), (130523136, true), (130535424, true), (130547712, true), (130560000, true)] 130560000 = true := by decide
private theorem h69_c5 : checkCells p69 130560000 [(130572288, true), (130596864, true), (130621440, true), (130646016, true), (130670592, true), (130695168, false), (130744320, false), (130842624, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_69 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((2129920 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((2342912 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((212992 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((385024 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((770048 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h69_hdr h69_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h69_hdr h69_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h69_hdr h69_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h69_hdr h69_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h69_hdr h69_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h69_hdr h69_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h69_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p78 : LeafParams :=
  ⟨240123904, 2129920, 2342912, 425984, 638976, 385024, 770048, 281284, 647548, 22633, [(112721920, 119275520, 164500), (119275520, 124518400, 291827), (124518400, 127795200, 450505), (127795200, 129761280, 650838), (129761280, 130547712, 761179), (130547712, 130940928, 761179), (130940928, 131072000, 761179)]⟩
private theorem h78_hdr : checkLeafHeader p78 = true := by decide
private theorem h78_c0 : checkCells p78 (-131072000) [((-126909440), true), ((-122746880), false), ((-114421760), false), ((-97771520), false), ((-64471040), false), (2129920, false), (2342912, false), (57532416, false), (85127168, false), (98924544, false), (105823232, false), (109272576, false)] 109272576 = true := by decide
private theorem h78_c1 : checkCells p78 109272576 [(110997248, false), (112721920, true), (115998720, false), (117637120, false), (118456320, false), (118865920, true), (119275520, true), (120586240, false), (121896960, false), (123207680, false), (123863040, true), (124190720, true)] 124190720 = true := by decide
private theorem h78_c2 : checkCells p78 124190720 [(124518400, false), (125337600, false), (126156800, false), (126976000, false), (127385600, true), (127795200, true), (128286720, false), (128778240, false), (129269760, true), (129515520, true), (129638400, true), (129761280, true)] 129761280 = true := by decide
private theorem h78_c3 : checkCells p78 129761280 [(129859584, true), (129957888, false), (130154496, true), (130351104, true), (130449408, true), (130547712, true), (130596864, true), (130646016, false), (130744320, true), (130842624, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_78 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((2129920 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((2342912 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((425984 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((638976 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((385024 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((770048 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h78_hdr h78_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h78_hdr h78_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h78_hdr h78_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h78_hdr h78_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h78_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (hc3))))

private def p100 : LeafParams :=
  ⟨240123904, 2129920, 2555904, 851968, 1277952, 1155072, 1540096, 343639, 557412, 36202, [(104857600, 112721920, 147187), (112721920, 119275520, 242386), (119275520, 124518400, 357569), (124518400, 127795200, 498093), (127795200, 129761280, 601658), (129761280, 130547712, 601658), (130547712, 130940928, 601658), (130940928, 131072000, 601658)]⟩
private theorem h100_hdr : checkLeafHeader p100 = true := by decide
private theorem h100_c0 : checkCells p100 (-131072000) [((-122746880), true), ((-114421760), false), ((-97771520), false), ((-64471040), false), (2129920, false), (2555904, false), (53706752, false), (79282176, false), (92069888, false), (98463744, false), (101660672, false), (104857600, true)] 104857600 = true := by decide
private theorem h100_c1 : checkCells p100 104857600 [(108789760, false), (110755840, false), (111738880, true), (112721920, true), (114360320, false), (115998720, false), (117637120, false), (118456320, true), (119275520, true), (120586240, false), (121896960, false), (123207680, true)] 123207680 = true := by decide
private theorem h100_c2 : checkCells p100 123207680 [(123863040, true), (124518400, true), (125337600, false), (126156800, false), (126976000, true), (127385600, true), (127795200, true), (128286720, true), (128778240, false), (129269760, false), (129515520, false), (129761280, true)] 129761280 = true := by decide
private theorem h100_c3 : checkCells p100 129761280 [(129957888, true), (130154496, false), (130351104, false), (130547712, false), (130744320, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_100 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((2129920 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((2555904 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((851968 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((1277952 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((1155072 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((1540096 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h100_hdr h100_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h100_hdr h100_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h100_hdr h100_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h100_hdr h100_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h100_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (hc3))))

private def p131 : LeafParams :=
  ⟨240123904, 2768896, 2981888, 0, 212992, 577536, 770048, 343250, 564166, 18110, [(104857600, 112721920, 151580), (112721920, 119275520, 252388), (119275520, 124518400, 367744), (124518400, 127795200, 554984), (127795200, 129761280, 875744), (129761280, 130547712, 1103954), (130547712, 130940928, 1103954), (130940928, 131072000, 1103954)]⟩
private theorem h131_hdr : checkLeafHeader p131 = true := by decide
private theorem h131_c0 : checkCells p131 (-131072000) [((-126889472), true), ((-122706944), false), ((-114341888), false), ((-97611776), false), ((-64151552), false), (2768896, false), (2981888, false), (53919744, false), (79388672, false), (92123136, false), (98490368, false), (101673984, false)] 101673984 = true := by decide
private theorem h131_c1 : checkCells p131 101673984 [(103265792, false), (104061696, false), (104459648, true), (104857600, true), (108789760, false), (110755840, false), (111738880, false), (111984640, true), (112230400, true), (112721920, true), (114360320, true), (115998720, false)] 115998720 = true := by decide
private theorem h131_c2 : checkCells p131 115998720 [(117637120, false), (118456320, false), (118865920, true), (119275520, true), (119930880, false), (120586240, false), (121896960, false), (123207680, false), (123535360, false), (123699200, false), (123863040, true), (124190720, true)] 124190720 = true := by decide
private theorem h131_c3 : checkCells p131 124190720 [(124518400, false), (125337600, false), (126156800, false), (126976000, false), (127180800, true), (127385600, true), (127590400, false), (127795200, false), (128286720, false), (128778240, false), (129269760, true), (129515520, true)] 129515520 = true := by decide
private theorem h131_c4 : checkCells p131 129515520 [(129638400, true), (129699840, true), (129761280, true), (129810432, true), (129859584, false), (129957888, false), (130154496, true), (130351104, true), (130400256, true), (130449408, true), (130498560, true), (130523136, true)] 130523136 = true := by decide
private theorem h131_c5 : checkCells p131 130523136 [(130547712, true), (130560000, true), (130572288, false), (130596864, false), (130646016, false), (130744320, false), (130842624, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_131 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((2768896 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((2981888 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((212992 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((577536 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((770048 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h131_hdr h131_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h131_hdr h131_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h131_hdr h131_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h131_hdr h131_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h131_hdr h131_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h131_hdr h131_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h131_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p154 : LeafParams :=
  ⟨240123904, 3101696, 3115008, 0, 106496, 0, 48128, 343406, 567175, 50, [(104857600, 112721920, 155972), (112721920, 119275520, 259565), (119275520, 124518400, 385207), (124518400, 127795200, 566383), (127795200, 129761280, 822886), (129761280, 130547712, 1329477), (130547712, 130940928, 1499827), (130940928, 131072000, 12645180)]⟩
private theorem h154_hdr : checkLeafHeader p154 = true := by decide
private theorem h154_c0 : checkCells p154 (-131072000) [((-126879072), false), ((-122686144), false), ((-114300288), false), ((-97528576), false), ((-63985152), false), (3101696, false), (3115008, false), (53986304, false), (79421952, false), (92139776, false), (98498688, false), (101678144, false)] 101678144 = true := by decide
private theorem h154_c1 : checkCells p154 101678144 [(103267872, false), (104062736, false), (104460168, false), (104857600, false), (108789760, false), (110755840, false), (111738880, false), (112230400, false), (112721920, false), (114360320, false), (115998720, false), (116817920, false)] 116817920 = true := by decide
private theorem h154_c2 : checkCells p154 116817920 [(117637120, false), (118456320, false), (118865920, false), (119275520, false), (119930880, false), (120586240, false), (121896960, false), (122552320, false), (123207680, false), (123535360, false), (123863040, false), (124190720, false)] 124190720 = true := by decide
private theorem h154_c3 : checkCells p154 124190720 [(124518400, false), (124928000, false), (125337600, false), (126156800, false), (126566400, false), (126976000, false), (127385600, false), (127590400, false), (127795200, true), (128040960, false), (128286720, false), (128778240, false)] 128778240 = true := by decide
private theorem h154_c4 : checkCells p154 128778240 [(129024000, false), (129269760, true), (129392640, true), (129515520, true), (129638400, true), (129699840, false), (129761280, false), (129957888, false), (130154496, false), (130351104, false), (130547712, false), (130744320, false)] 130744320 = true := by decide
private theorem h154_c5 : checkCells p154 130744320 [(130842624, false), (130891776, false), (130916352, true), (130940928, false), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_154 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3101696 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3115008 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((106496 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((48128 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h154_hdr h154_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h154_hdr h154_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h154_hdr h154_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h154_hdr h154_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h154_hdr h154_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h154_hdr h154_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h154_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p160 : LeafParams :=
  ⟨240123904, 3141632, 3154944, 0, 106496, 0, 48128, 343582, 567008, 50, [(104857600, 112721920, 155887), (112721920, 119275520, 259416), (119275520, 124518400, 385400), (124518400, 127795200, 566270), (127795200, 129761280, 822839), (129761280, 130547712, 1329444), (130547712, 130940928, 1499792), (130940928, 131072000, 12644846)]⟩
private theorem h160_hdr : checkLeafHeader p160 = true := by decide
private theorem h160_c0 : checkCells p160 (-131072000) [((-126877824), false), ((-122683648), false), ((-114295296), false), ((-97518592), false), ((-63965184), false), (3141632, false), (3154944, false), (54006272, false), (79431936, false), (92144768, false), (98501184, false), (101679392, false)] 101679392 = true := by decide
private theorem h160_c1 : checkCells p160 101679392 [(103268496, false), (104063048, false), (104460324, false), (104857600, false), (108789760, false), (110755840, false), (111738880, false), (112230400, false), (112721920, false), (114360320, false), (115998720, false), (116817920, false)] 116817920 = true := by decide
private theorem h160_c2 : checkCells p160 116817920 [(117637120, false), (118456320, false), (118865920, false), (119275520, false), (119930880, false), (120586240, false), (121896960, false), (122552320, false), (123207680, false), (123863040, true), (124190720, false), (124518400, false)] 124518400 = true := by decide
private theorem h160_c3 : checkCells p160 124518400 [(124928000, false), (125337600, false), (126156800, false), (126566400, false), (126976000, false), (127385600, false), (127590400, false), (127795200, true), (128040960, false), (128286720, false), (128778240, false), (129024000, false)] 129024000 = true := by decide
private theorem h160_c4 : checkCells p160 129024000 [(129269760, true), (129392640, false), (129515520, true), (129638400, true), (129699840, false), (129761280, false), (129957888, false), (130154496, false), (130351104, false), (130547712, false), (130744320, false), (130842624, false)] 130842624 = true := by decide
private theorem h160_c5 : checkCells p160 130842624 [(130891776, false), (130916352, false), (130940928, false), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_160 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3141632 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3154944 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((106496 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((48128 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h160_hdr h160_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h160_hdr h160_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h160_hdr h160_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h160_hdr h160_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h160_hdr h160_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h160_hdr h160_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h160_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p167 : LeafParams :=
  ⟨240123904, 3181568, 3194880, 0, 106496, 48128, 96256, 344034, 566129, 12314, [(104857600, 112721920, 155424), (112721920, 119275520, 256245), (119275520, 124518400, 386318), (124518400, 127795200, 544310), (127795200, 129761280, 842724), (129761280, 130547712, 1274194), (130547712, 130940928, 1509526), (130940928, 131072000, 1509526)]⟩
private theorem h167_hdr : checkLeafHeader p167 = true := by decide
private theorem h167_c0 : checkCells p167 (-131072000) [((-126876576), false), ((-122681152), false), ((-114290304), false), ((-97508608), false), ((-63945216), false), (3181568, false), (3194880, false), (54026240, false), (79441920, false), (92149760, false), (98503680, false), (101680640, false)] 101680640 = true := by decide
private theorem h167_c1 : checkCells p167 101680640 [(103269120, false), (104063360, false), (104460480, false), (104857600, false), (108789760, false), (110755840, true), (111738880, true), (112230400, false), (112721920, true), (113541120, false), (114360320, false), (115998720, false)] 115998720 = true := by decide
private theorem h167_c2 : checkCells p167 115998720 [(116817920, false), (117637120, false), (118456320, true), (118865920, false), (119275520, false), (119930880, false), (120586240, false), (121896960, false), (122552320, false), (123207680, false), (123863040, true), (124190720, false)] 124190720 = true := by decide
private theorem h167_c3 : checkCells p167 124190720 [(124354560, false), (124518400, false), (124928000, false), (125337600, false), (126156800, false), (126566400, false), (126976000, false), (127385600, true), (127590400, false), (127692800, false), (127795200, false), (128040960, false)] 128040960 = true := by decide
private theorem h167_c4 : checkCells p167 128040960 [(128286720, false), (128778240, false), (129269760, false), (129515520, false), (129638400, false), (129699840, false), (129761280, false), (129957888, false), (130154496, false), (130351104, false), (130449408, false), (130498560, false)] 130498560 = true := by decide
private theorem h167_c5 : checkCells p167 130498560 [(130547712, true), (130596864, true), (130646016, false), (130744320, false), (130842624, false), (130940928, false), (131006464, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_167 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3181568 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3194880 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((106496 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((48128 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((96256 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h167_hdr h167_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h167_hdr h167_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h167_hdr h167_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h167_hdr h167_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h167_hdr h167_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h167_hdr h167_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h167_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p176 : LeafParams :=
  ⟨240123904, 2981888, 3088384, 0, 106496, 192512, 385024, 343791, 565290, 12725, [(104857600, 112721920, 154560), (112721920, 119275520, 253794), (119275520, 124518400, 380850), (124518400, 127795200, 538109), (127795200, 129761280, 876090), (129761280, 130547712, 1353576), (130547712, 130940928, 1570345), (130940928, 131072000, 1570345)]⟩
private theorem h176_hdr : checkLeafHeader p176 = true := by decide
private theorem h176_c0 : checkCells p176 (-131072000) [((-128977408), true), ((-126882816), false), ((-122693632), false), ((-114315264), false), ((-97558528), false), ((-64045056), false), (2981888, false), (3088384, false), (53972992, false), (79415296, false), (92136448, false), (98497024, false)] 98497024 = true := by decide
private theorem h176_c1 : checkCells p176 98497024 [(101677312, false), (103267456, false), (104062528, false), (104460064, false), (104658832, true), (104857600, false), (108789760, false), (110755840, true), (111738880, true), (112230400, false), (112291840, false), (112353280, true)] 112353280 = true := by decide
private theorem h176_c2 : checkCells p176 112353280 [(112476160, true), (112721920, true), (113541120, true), (114360320, false), (115998720, false), (116817920, false), (117637120, true), (118456320, true), (118865920, false), (118968320, true), (119070720, true), (119275520, true)] 119275520 = true := by decide
private theorem h176_c3 : checkCells p176 119275520 [(119930880, true), (120586240, false), (121896960, false), (123207680, true), (123863040, false), (124026880, false), (124108800, false), (124190720, true), (124354560, true), (124518400, true), (124928000, true), (125337600, false)] 125337600 = true := by decide
private theorem h176_c4 : checkCells p176 125337600 [(126156800, false), (126976000, false), (127385600, false), (127436800, true), (127488000, true), (127590400, true), (127795200, true), (128286720, false), (128778240, false), (129269760, false), (129392640, true), (129454080, true)] 129454080 = true := by decide
private theorem h176_c5 : checkCells p176 129454080 [(129515520, true), (129638400, true), (129761280, true), (129957888, false), (130154496, false), (130351104, true), (130449408, true), (130498560, true), (130523136, true), (130535424, true), (130547712, true), (130560000, true)] 130560000 = true := by decide
private theorem h176_c6 : checkCells p176 130560000 [(130572288, true), (130596864, true), (130646016, true), (130695168, true), (130719744, true), (130744320, true), (130756608, true), (130768896, true), (130781184, true), (130793472, true), (130805760, true), (130818048, true)] 130818048 = true := by decide
private theorem h176_c7 : checkCells p176 130818048 [(130830336, true), (130842624, true), (130867200, false), (130891776, false), (130940928, false), (131006464, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_176 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((2981888 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3088384 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((106496 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((192512 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((385024 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h176_hdr h176_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h176_hdr h176_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h176_hdr h176_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h176_hdr h176_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h176_hdr h176_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h176_hdr h176_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc6 := checkCells_cons_sound h176_hdr h176_c6 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc7 := checkCells_cons_sound h176_hdr h176_c7 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h176_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (intervalNeg_trans hc5 (intervalNeg_trans hc6 (hc7))))))))

private def p236 : LeafParams :=
  ⟨240123904, 2768896, 2981888, 425984, 638976, 192512, 385024, 343820, 563431, 498, [(104857600, 112721920, 154046), (112721920, 119275520, 243373), (119275520, 124518400, 374655), (124518400, 127795200, 407350), (127795200, 129761280, 407350), (129761280, 130547712, 3955838), (130547712, 130940928, 3955838), (130940928, 131072000, 3955838)]⟩
private theorem h236_hdr : checkLeafHeader p236 = true := by decide
private theorem h236_c0 : checkCells p236 (-131072000) [((-126889472), true), ((-122706944), false), ((-114341888), false), ((-97611776), false), ((-64151552), false), (2768896, false), (2981888, false), (53919744, false), (79388672, false), (92123136, false), (98490368, false), (101673984, false)] 101673984 = true := by decide
private theorem h236_c1 : checkCells p236 101673984 [(103265792, false), (104061696, false), (104459648, false), (104857600, true), (108789760, false), (110755840, false), (111738880, false), (112230400, false), (112476160, true), (112721920, false), (113541120, false), (114360320, false)] 114360320 = true := by decide
private theorem h236_c2 : checkCells p236 114360320 [(115998720, false), (116817920, false), (117637120, false), (118456320, false), (118865920, false), (119070720, true), (119275520, false), (119930880, false), (120586240, false), (121896960, false), (123207680, false), (123863040, false)] 123863040 = true := by decide
private theorem h236_c3 : checkCells p236 123863040 [(124190720, true), (124354560, true), (124436480, true), (124518400, true), (124620800, true), (124723200, false), (124928000, false), (125337600, true), (125747200, true), (126156800, true), (126566400, false), (126976000, false)] 126976000 = true := by decide
private theorem h236_c4 : checkCells p236 126976000 [(127795200, false), (128778240, false), (129269760, false), (129331200, false), (129361920, false), (129392640, false), (129515520, false), (129761280, false), (130547712, false), (130940928, false), (131006464, false), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_236 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((2768896 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((2981888 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((425984 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((638976 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((192512 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((385024 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h236_hdr h236_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h236_hdr h236_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h236_hdr h236_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h236_hdr h236_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h236_hdr h236_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h236_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (hc4)))))

private def p249 : LeafParams :=
  ⟨240123904, 2981888, 3407872, 638976, 851968, 385024, 770048, 345869, 559226, 28869, [(104857600, 112721920, 149134), (112721920, 119275520, 245583), (119275520, 124518400, 358441), (124518400, 127795200, 510050), (127795200, 129761280, 684699), (129761280, 130547712, 744959), (130547712, 130940928, 744959), (130940928, 131072000, 744959)]⟩
private theorem h249_hdr : checkLeafHeader p249 = true := by decide
private theorem h249_c0 : checkCells p249 (-131072000) [((-128977408), true), ((-126882816), false), ((-122693632), false), ((-114315264), false), ((-97558528), false), ((-64045056), false), (2981888, false), (3407872, false), (54132736, false), (79495168, false), (92176384, false), (98516992, false)] 98516992 = true := by decide
private theorem h249_c1 : checkCells p249 98516992 [(101687296, false), (103272448, false), (104065024, false), (104461312, true), (104857600, true), (108789760, false), (110755840, false), (111738880, false), (111984640, true), (112230400, true), (112721920, true), (113541120, true)] 113541120 = true := by decide
private theorem h249_c2 : checkCells p249 113541120 [(114360320, false), (115998720, false), (117637120, false), (118456320, false), (118865920, true), (119275520, true), (119930880, true), (120586240, false), (121896960, false), (123207680, false), (123535360, false), (123699200, false)] 123699200 = true := by decide
private theorem h249_c3 : checkCells p249 123699200 [(123863040, true), (124190720, true), (124518400, true), (125337600, true), (126156800, false), (126976000, false), (127180800, true), (127385600, true), (127590400, true), (127795200, true), (128040960, true), (128286720, false)] 128286720 = true := by decide
private theorem h249_c4 : checkCells p249 128286720 [(128778240, false), (129269760, true), (129515520, true), (129638400, true), (129699840, true), (129730560, true), (129761280, true), (129785856, true), (129810432, true), (129859584, true), (129957888, true), (130056192, true)] 130056192 = true := by decide
private theorem h249_c5 : checkCells p249 130056192 [(130154496, true), (130252800, true), (130351104, true), (130449408, true), (130498560, true), (130547712, true), (130596864, true), (130646016, true), (130744320, true), (130842624, true), (130940928, true), (131006464, false)] 131006464 = true := by decide
private theorem h249_c6 : checkCells p249 131006464 [(131072000, true)] 131072000 = true := by decide
theorem s2_leaf_249 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((2981888 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3407872 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((638976 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((851968 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((385024 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((770048 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h249_hdr h249_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h249_hdr h249_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h249_hdr h249_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h249_hdr h249_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h249_hdr h249_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h249_hdr h249_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc6 := checkCells_cons_sound h249_hdr h249_c6 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h249_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (intervalNeg_trans hc5 (hc6)))))))

private def p294 : LeafParams :=
  ⟨240123904, 2129920, 2555904, 1703936, 2555904, 770048, 1540096, 346657, 550213, 2020, [(104857600, 112721920, 137648), (112721920, 119275520, 153142), (119275520, 124518400, 153142), (124518400, 127795200, 533400), (127795200, 129761280, 2629321), (129761280, 130547712, 2629321), (130547712, 130940928, 2629321), (130940928, 131072000, 2629321)]⟩
private theorem h294_hdr : checkLeafHeader p294 = true := by decide
private theorem h294_c0 : checkCells p294 (-131072000) [((-128990720), true), ((-126909440), false), ((-122746880), false), ((-114421760), false), ((-97771520), false), ((-64471040), false), (2129920, false), (2555904, false), (53706752, false), (79282176, false), (92069888, false), (98463744, false)] 98463744 = true := by decide
private theorem h294_c1 : checkCells p294 98463744 [(101660672, false), (103259136, false), (103658752, true), (104058368, true), (104457984, true), (104857600, true), (108789760, true), (110755840, true), (111738880, true), (112230400, true), (112476160, true), (112599040, true)] 112599040 = true := by decide
private theorem h294_c2 : checkCells p294 112599040 [(112660480, true), (112721920, true), (112824320, true), (112926720, true), (113131520, true), (113541120, true), (113950720, true), (114360320, true), (114769920, true), (115179520, true), (115998720, true), (116817920, true)] 116817920 = true := by decide
private theorem h294_c3 : checkCells p294 116817920 [(117637120, true), (119275520, true), (121896960, false), (123207680, false), (124518400, false), (126156800, false), (126208000, false), (126233600, false), (126246400, false), (126252800, false), (126259200, true), (126361600, true)] 126361600 = true := by decide
private theorem h294_c4 : checkCells p294 126361600 [(126566400, false), (126976000, false), (127795200, false), (129761280, false), (130547712, false), (130940928, false), (131006464, false), (131039232, false), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_294 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((2129920 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((2555904 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((1703936 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((2555904 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((770048 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((1540096 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h294_hdr h294_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h294_hdr h294_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h294_hdr h294_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h294_hdr h294_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h294_hdr h294_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h294_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (hc4)))))

private def p304 : LeafParams :=
  ⟨240123904, 2555904, 2981888, 1703936, 2555904, 1540096, 3080192, 353204, 538236, 52370, [(104857600, 112721920, 147724), (112721920, 119275520, 245639), (119275520, 124518400, 345346), (124518400, 127795200, 424625), (127795200, 129761280, 424625), (129761280, 130547712, 424625), (130547712, 130940928, 424625), (130940928, 131072000, 424625)]⟩
private theorem h304_hdr : checkLeafHeader p304 = true := by decide
private theorem h304_c0 : checkCells p304 (-131072000) [((-126896128), true), ((-122720256), false), ((-114368512), false), ((-97665024), false), ((-64258048), false), (2555904, false), (2981888, false), (53919744, false), (79388672, false), (92123136, false), (98490368, false), (101673984, false)] 101673984 = true := by decide
private theorem h304_c1 : checkCells p304 101673984 [(104857600, true), (108789760, true), (109772800, true), (110755840, true), (111738880, true), (112721920, true), (115998720, true), (116817920, true), (117637120, true), (118456320, true), (119275520, true), (120586240, true)] 120586240 = true := by decide
private theorem h304_c2 : checkCells p304 120586240 [(121241600, false), (121896960, true), (122552320, true), (123207680, true), (123863040, true), (124190720, true), (124518400, true), (124928000, true), (125337600, true), (126156800, true), (126976000, true), (127385600, true)] 127385600 = true := by decide
private theorem h304_c3 : checkCells p304 127385600 [(127795200, true), (128040960, true), (128286720, true), (128532480, true), (128778240, true), (129024000, true), (129269760, true), (129515520, true), (129638400, true), (129761280, true), (129859584, true), (129957888, true)] 129957888 = true := by decide
private theorem h304_c4 : checkCells p304 129957888 [(130154496, true), (130351104, true), (130547712, true), (130744320, true), (130940928, true), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_304 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((2555904 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((2981888 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((1703936 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((2555904 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((1540096 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((3080192 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h304_hdr h304_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h304_hdr h304_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h304_hdr h304_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h304_hdr h304_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h304_hdr h304_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h304_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (hc4)))))

private def p307 : LeafParams :=
  ⟨240123904, 0, 851968, 0, 1703936, 3080192, 4620288, 216085, 721781, 41511, [(119275520, 124518400, 211828), (124518400, 127795200, 242989), (127795200, 129761280, 242989), (129761280, 130547712, 242989), (130547712, 130940928, 242989), (130940928, 131072000, 242989)]⟩
private theorem h307_hdr : checkLeafHeader p307 = true := by decide
private theorem h307_c0 : checkCells p307 (-131072000) [((-126976000), true), ((-122880000), false), ((-114688000), false), ((-98304000), false), ((-65536000), false), (0, false), (851968, false), (60063744, false), (89669632, false), (104472576, false), (111874048, false), (115574784, false)] 115574784 = true := by decide
private theorem h307_c1 : checkCells p307 115574784 [(117425152, true), (118350336, true), (119275520, true), (120586240, true), (121896960, false), (123207680, true), (124518400, true), (125337600, true), (126156800, true), (126566400, true), (126976000, true), (127385600, true)] 127385600 = true := by decide
private theorem h307_c2 : checkCells p307 127385600 [(127590400, true), (127795200, true), (127918080, true), (128040960, true), (128286720, true), (128532480, true), (128778240, true), (129269760, false), (129761280, false), (130547712, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_307 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((851968 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((1703936 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((3080192 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((4620288 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h307_hdr h307_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h307_hdr h307_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h307_hdr h307_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h307_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (hc2)))

private def p366 : LeafParams :=
  ⟨240123904, 3727360, 3833856, 0, 106496, 0, 192512, 347285, 562535, 12458, [(104857600, 112721920, 154708), (112721920, 119275520, 254512), (119275520, 124518400, 386637), (124518400, 127795200, 538008), (127795200, 129761280, 859327), (129761280, 130547712, 1293372), (130547712, 130940928, 1537069), (130940928, 131072000, 1537069)]⟩
private theorem h366_hdr : checkLeafHeader p366 = true := by decide
private theorem h366_c0 : checkCells p366 (-131072000) [((-128965760), true), ((-126859520), false), ((-122647040), false), ((-114222080), false), ((-97372160), false), ((-63672320), false), (3727360, false), (3833856, false), (54345728, false), (79601664, false), (92229632, false), (98543616, false)] 98543616 = true := by decide
private theorem h366_c1 : checkCells p366 98543616 [(101700608, false), (103279104, false), (103673728, false), (104068352, false), (104462976, false), (104857600, true), (108789760, false), (109772800, false), (110755840, true), (111247360, true), (111738880, true), (112230400, true)] 112230400 = true := by decide
private theorem h366_c2 : checkCells p366 112230400 [(112476160, true), (112721920, true), (113541120, true), (114360320, false), (115998720, false), (116817920, false), (117227520, true), (117637120, true), (118046720, true), (118456320, true), (118865920, true), (119070720, false)] 119070720 = true := by decide
private theorem h366_c3 : checkCells p366 119070720 [(119275520, true), (119930880, true), (120586240, false), (121896960, false), (122552320, false), (123207680, true), (123535360, true), (123863040, true), (124190720, true), (124272640, false), (124354560, true), (124518400, true)] 124518400 = true := by decide
private theorem h366_c4 : checkCells p366 124518400 [(124723200, false), (124928000, false), (125337600, false), (126156800, false), (126566400, false), (126976000, true), (127385600, true), (127590400, false), (127692800, true), (127795200, false), (128040960, false), (128286720, false)] 128286720 = true := by decide
private theorem h366_c5 : checkCells p366 128286720 [(128778240, false), (129269760, false), (129515520, false), (129576960, true), (129638400, true), (129699840, true), (129761280, false), (129957888, true), (130154496, false), (130351104, false), (130400256, true), (130449408, true)] 130449408 = true := by decide
private theorem h366_c6 : checkCells p366 130449408 [(130473984, true), (130486272, true), (130498560, true), (130510848, true), (130523136, true), (130535424, true), (130547712, true), (130560000, true), (130572288, true), (130596864, true), (130646016, true), (130695168, true)] 130695168 = true := by decide
private theorem h366_c7 : checkCells p366 130695168 [(130744320, true), (130768896, true), (130793472, true), (130818048, true), (130842624, true), (130867200, false), (130891776, false), (130940928, false), (131006464, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_366 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3727360 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3833856 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((106496 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((192512 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h366_hdr h366_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h366_hdr h366_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h366_hdr h366_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h366_hdr h366_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h366_hdr h366_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h366_hdr h366_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc6 := checkCells_cons_sound h366_hdr h366_c6 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc7 := checkCells_cons_sound h366_hdr h366_c7 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h366_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (intervalNeg_trans hc5 (intervalNeg_trans hc6 (hc7))))))))

private def p409 : LeafParams :=
  ⟨240123904, 3833856, 4259840, 638976, 851968, 385024, 770048, 350432, 554469, 28921, [(104857600, 112721920, 149542), (112721920, 119275520, 246171), (119275520, 124518400, 359207), (124518400, 127795200, 511057), (127795200, 129761280, 685987), (129761280, 130547712, 746335), (130547712, 130940928, 746335), (130940928, 131072000, 746335)]⟩
private theorem h409_hdr : checkLeafHeader p409 = true := by decide
private theorem h409_c0 : checkCells p409 (-131072000) [((-126856192), true), ((-122640384), false), ((-114208768), false), ((-97345536), false), ((-63619072), false), (3833856, false), (4259840, false), (54558720, false), (79708160, false), (92282880, false), (98570240, false), (101713920, false)] 101713920 = true := by decide
private theorem h409_c1 : checkCells p409 101713920 [(103285760, false), (104857600, true), (108789760, false), (110755840, false), (111738880, false), (112721920, true), (114360320, true), (115998720, false), (117637120, false), (118456320, false), (119275520, true), (120586240, true)] 120586240 = true := by decide
private theorem h409_c2 : checkCells p409 120586240 [(121896960, false), (123207680, false), (123863040, true), (124518400, true), (125337600, true), (126156800, false), (126976000, false), (127385600, true), (127795200, true), (128286720, true), (128778240, false), (129269760, true)] 129269760 = true := by decide
private theorem h409_c3 : checkCells p409 129269760 [(129515520, true), (129638400, true), (129761280, true), (129859584, true), (129957888, true), (130154496, true), (130351104, true), (130547712, true), (130646016, true), (130744320, false), (130940928, true), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_409 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3833856 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((4259840 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((638976 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((851968 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((385024 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((770048 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h409_hdr h409_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h409_hdr h409_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h409_hdr h409_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h409_hdr h409_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h409_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (hc3))))

private def p485 : LeafParams :=
  ⟨240123904, 4259840, 4472832, 425984, 851968, 0, 385024, 357399, 547277, 624, [(104857600, 112721920, 181853), (112721920, 119275520, 244566), (119275520, 124518400, 379918), (124518400, 127795200, 413374), (127795200, 129761280, 413374), (129761280, 130547712, 3982873), (130547712, 130940928, 3982873), (130940928, 131072000, 3982873)]⟩
private theorem h485_hdr : checkLeafHeader p485 = true := by decide
private theorem h485_c0 : checkCells p485 (-131072000) [((-126842880), true), ((-122613760), false), ((-114155520), false), ((-97239040), false), ((-63406080), false), (4259840, false), (4472832, false), (54665216, false), (79761408, false), (92309504, false), (98583552, false), (101720576, false)] 101720576 = true := by decide
private theorem h485_c1 : checkCells p485 101720576 [(102504832, false), (103289088, false), (104073344, false), (104465472, false), (104857600, true), (108789760, false), (110755840, false), (112721920, true), (114360320, false), (115998720, false), (117637120, true), (118456320, true)] 118456320 = true := by decide
private theorem h485_c2 : checkCells p485 118456320 [(118865920, false), (119275520, true), (119930880, false), (120586240, false), (121896960, false), (123207680, false), (123863040, true), (124190720, true), (124354560, true), (124518400, true), (124723200, true), (124928000, true)] 124928000 = true := by decide
private theorem h485_c3 : checkCells p485 124928000 [(125337600, true), (125747200, true), (126156800, true), (126976000, true), (127795200, false), (128778240, false), (129269760, false), (129331200, false), (129361920, false), (129392640, false), (129515520, false), (129761280, false)] 129761280 = true := by decide
private theorem h485_c4 : checkCells p485 129761280 [(130547712, false), (130940928, false), (131006464, false), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_485 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((4259840 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((4472832 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((425984 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((851968 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((385024 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h485_hdr h485_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h485_hdr h485_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h485_hdr h485_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h485_hdr h485_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h485_hdr h485_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h485_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (hc4)))))

private def p491 : LeafParams :=
  ⟨240123904, 4259840, 4685824, 0, 425984, 1155072, 1540096, 354045, 549401, 26017, [(104857600, 112721920, 150738), (112721920, 119275520, 248454), (119275520, 124518400, 379662), (124518400, 127795200, 579023), (127795200, 129761280, 776301), (129761280, 130547712, 776301), (130547712, 130940928, 776301), (130940928, 131072000, 776301)]⟩
private theorem h491_hdr : checkLeafHeader p491 = true := by decide
private theorem h491_c0 : checkCells p491 (-131072000) [((-122613760), true), ((-114155520), false), ((-97239040), false), ((-63406080), false), (4259840, false), (4685824, false), (54771712, false), (79814656, false), (92336128, false), (98596864, false), (101727232, false), (104857600, true)] 104857600 = true := by decide
private theorem h491_c1 : checkCells p491 104857600 [(108789760, false), (110755840, false), (112721920, true), (114360320, false), (115998720, false), (117637120, false), (118456320, true), (119275520, false), (120586240, false), (121896960, false), (123207680, true), (123863040, true)] 123863040 = true := by decide
private theorem h491_c2 : checkCells p491 123863040 [(124518400, false), (126156800, true), (126976000, true), (127385600, true), (127795200, true), (128286720, true), (128778240, false), (129269760, false), (129515520, false), (129761280, true), (129957888, true), (130154496, false)] 130154496 = true := by decide
private theorem h491_c3 : checkCells p491 130154496 [(130351104, false), (130547712, false), (130744320, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_491 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((4259840 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((4685824 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((425984 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((1155072 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((1540096 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h491_hdr h491_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h491_hdr h491_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h491_hdr h491_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h491_hdr h491_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h491_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (hc3))))

private def p512 : LeafParams :=
  ⟨240123904, 3407872, 4259840, 2555904, 3407872, 0, 1540096, 379536, 504618, 0, [(91750400, 104857600, 53481), (104857600, 112721920, 166456), (112721920, 119275520, 170795), (119275520, 124518400, 170795), (124518400, 127795200, 557343), (127795200, 129761280, 2848237), (129761280, 130547712, 2848237), (130547712, 130940928, 2848237), (130940928, 131072000, 2848237)]⟩
private theorem h512_hdr : checkLeafHeader p512 = true := by decide
private theorem h512_c0 : checkCells p512 (-131072000) [((-122667008), true), ((-114262016), false), ((-97452032), false), ((-63832064), false), (3407872, false), (4259840, false), (48005120, false), (69877760, false), (91750400, false), (98304000, false), (101580800, false), (103219200, false)] 103219200 = true := by decide
private theorem h512_c1 : checkCells p512 103219200 [(104857600, true), (108789760, true), (110755840, true), (111738880, true), (112721920, true), (113541120, true), (114360320, true), (115998720, true), (117637120, true), (119275520, false), (121896960, false), (124518400, false)] 124518400 = true := by decide
private theorem h512_c2 : checkCells p512 124518400 [(126156800, false), (126208000, false), (126259200, true), (126361600, true), (126566400, false), (126976000, false), (127795200, false), (129761280, false), (130547712, false), (130940928, false), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_512 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3407872 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((4259840 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((2555904 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((3407872 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((1540096 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h512_hdr h512_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h512_hdr h512_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h512_hdr h512_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h512_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (hc2)))

private def p515 : LeafParams :=
  ⟨240123904, 4259840, 5111808, 2555904, 3407872, 0, 1540096, 377479, 509330, 0, [(91750400, 104857600, 40804), (104857600, 112721920, 160028), (112721920, 119275520, 166213), (119275520, 124518400, 166213), (124518400, 127795200, 553253), (127795200, 129761280, 2828720), (129761280, 130547712, 2828720), (130547712, 130940928, 2828720), (130940928, 131072000, 2828720)]⟩
private theorem h515_hdr : checkLeafHeader p515 = true := by decide
private theorem h515_c0 : checkCells p515 (-131072000) [((-122613760), true), ((-114155520), false), ((-97239040), false), ((-63406080), false), (4259840, false), (5111808, false), (48431104, false), (70090752, false), (91750400, false), (98304000, false), (101580800, false), (104857600, true)] 104857600 = true := by decide
private theorem h515_c1 : checkCells p515 104857600 [(108789760, true), (110755840, false), (112721920, true), (114360320, true), (115998720, true), (119275520, true), (121896960, false), (124518400, false), (126156800, false), (126566400, true), (126976000, false), (127795200, false)] 127795200 = true := by decide
private theorem h515_c2 : checkCells p515 127795200 [(129761280, false), (130547712, false), (130940928, false), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_515 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((4259840 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((5111808 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((2555904 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((3407872 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((1540096 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h515_hdr h515_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h515_hdr h515_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h515_hdr h515_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h515_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (hc2)))

private def p529 : LeafParams :=
  ⟨240123904, 5537792, 5963776, 425984, 851968, 0, 770048, 409578, 471325, 31999, [(91750400, 104857600, 77079), (104857600, 112721920, 277720), (112721920, 119275520, 277720), (119275520, 124518400, 403123), (124518400, 127795200, 560450), (127795200, 129761280, 731813), (129761280, 130547712, 772826), (130547712, 130940928, 772826), (130940928, 131072000, 772826)]⟩
private theorem h529_hdr : checkLeafHeader p529 = true := by decide
private theorem h529_c0 : checkCells p529 (-131072000) [((-122533888), true), ((-113995776), false), ((-96919552), false), ((-62767104), false), (5537792, false), (5963776, false), (48857088, false), (70303744, false), (81027072, false), (91750400, false), (98304000, false), (101580800, true)] 101580800 = true := by decide
private theorem h529_c1 : checkCells p529 101580800 [(103219200, true), (104038400, false), (104857600, true), (108789760, false), (112721920, true), (115998720, true), (117637120, true), (118456320, false), (118865920, true), (119275520, true), (120586240, true), (121896960, false)] 121896960 = true := by decide
private theorem h529_c2 : checkCells p529 121896960 [(123207680, false), (123863040, true), (124190720, true), (124518400, true), (125337600, true), (126156800, false), (126976000, false), (127385600, true), (127795200, true), (128286720, true), (128778240, false), (129269760, true)] 129269760 = true := by decide
private theorem h529_c3 : checkCells p529 129269760 [(129515520, true), (129638400, true), (129761280, true), (129859584, true), (129957888, true), (130154496, true), (130351104, true), (130449408, true), (130547712, true), (130646016, true), (130744320, true), (130842624, false)] 130842624 = true := by decide
private theorem h529_c4 : checkCells p529 130842624 [(130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_529 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((5537792 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((5963776 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((425984 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((851968 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((770048 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h529_hdr h529_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h529_hdr h529_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h529_hdr h529_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h529_hdr h529_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h529_hdr h529_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h529_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (hc4)))))

private def p565 : LeafParams :=
  ⟨240123904, 0, 3407872, 10223616, 13631488, 3080192, 6160384, 397392, 429135, 0, [(112721920, 119275520, 567026), (119275520, 124518400, 1612464), (124518400, 127795200, 1612464), (127795200, 129761280, 1612464), (129761280, 130547712, 1612464), (130547712, 130940928, 1612464), (130940928, 131072000, 1612464)]⟩
private theorem h565_hdr : checkLeafHeader p565 = true := by decide
private theorem h565_c0 : checkCells p565 (-131072000) [((-98304000), true), ((-65536000), false), (0, false), (3407872, false), (58064896, false), (85393408, false), (99057664, false), (105889792, false), (112721920, false), (112926720, false), (113131520, false), (113541120, false)] 113541120 = true := by decide
private theorem h565_c1 : checkCells p565 113541120 [(114360320, false), (115998720, false), (119275520, false), (124518400, false), (127795200, false), (129761280, false), (130547712, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_565 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3407872 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((10223616 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((13631488 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((3080192 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((6160384 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h565_hdr h565_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h565_hdr h565_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h565_hdr hbR (intervalNeg_trans hc0 (hc1))

private def p617 : LeafParams :=
  ⟨240123904, 40894464, 54525952, 54525952, 61341696, 0, 6160384, 682623, 79550, 0, [(73400320, 91750400, 141112), (91750400, 104857600, 141112), (104857600, 112721920, 141112), (112721920, 119275520, 1396383), (119275520, 124518400, 1396383), (124518400, 127795200, 1396383), (127795200, 129761280, 1396383), (129761280, 130547712, 1396383), (130547712, 130940928, 1396383), (130940928, 131072000, 1396383)]⟩
private theorem h617_hdr : checkLeafHeader p617 = true := by decide
private theorem h617_c0 : checkCells p617 (-131072000) [((-45088768), false), ((-2097152), false), (40894464, false), (54525952, false), (73400320, false), (91750400, false), (104857600, false), (112721920, true), (119275520, false), (124518400, false), (127795200, false), (129761280, false)] 129761280 = true := by decide
private theorem h617_c1 : checkCells p617 129761280 [(130547712, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_617 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((40894464 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((54525952 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((54525952 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((61341696 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((6160384 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h617_hdr h617_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h617_hdr h617_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h617_hdr hbR (intervalNeg_trans hc0 (hc1))

end Erdos1038.Stage2Cert22
