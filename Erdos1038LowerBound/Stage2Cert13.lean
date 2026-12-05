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
# Stage 2 Pure-Kernel Leaf Certificates — Shard 13

Verifies 27 Stage-2 leaves (1400 adaptive `t`-cells) using pure-kernel `by decide`.
-/

@[expose] public section

open scoped Real
open Polynomial Erdos1038.Canonical Erdos1038.CellEval

namespace Erdos1038.Stage2Cert13

private def p13 : LeafParams :=
  ⟨240123904, 1277952, 1703936, 425984, 851968, 385024, 770048, 277048, 650924, 26493, [(112721920, 119275520, 162068), (119275520, 124518400, 287577), (124518400, 127795200, 433837), (127795200, 129761280, 587460), (129761280, 130547712, 627092), (130547712, 130940928, 627092), (130940928, 131072000, 627092)]⟩
private theorem h13_hdr : checkLeafHeader p13 = true := by decide
private theorem h13_c0 : checkCells p13 (-131072000) [((-126936064), true), ((-122800128), false), ((-114528256), false), ((-97984512), false), ((-64897024), false), (1277952, false), (1703936, false), (57212928, false), (84967424, false), (98844672, false), (105783296, false), (109252608, false)] 109252608 = true := by decide
private theorem h13_c1 : checkCells p13 109252608 [(110987264, false), (112721920, true), (115998720, false), (117637120, false), (118456320, false), (118865920, true), (119275520, true), (120586240, true), (121896960, false), (123207680, false), (123535360, false), (123863040, true)] 123863040 = true := by decide
private theorem h13_c2 : checkCells p13 123863040 [(124190720, true), (124518400, true), (125337600, true), (126156800, false), (126976000, false), (127385600, true), (127590400, true), (127795200, true), (128040960, true), (128286720, false), (128778240, false), (129269760, true)] 129269760 = true := by decide
private theorem h13_c3 : checkCells p13 129269760 [(129515520, true), (129638400, true), (129761280, true), (129810432, true), (129859584, true), (129957888, true), (130056192, true), (130154496, true), (130252800, true), (130351104, true), (130449408, true), (130547712, true)] 130547712 = true := by decide
private theorem h13_c4 : checkCells p13 130547712 [(130596864, false), (130646016, false), (130744320, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_13 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((1277952 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((1703936 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((425984 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((851968 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((385024 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((770048 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h13_hdr h13_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h13_hdr h13_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h13_hdr h13_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h13_hdr h13_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h13_hdr h13_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h13_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (hc4)))))

private def p17 : LeafParams :=
  ⟨240123904, 1277952, 1703936, 0, 425984, 1155072, 1540096, 279258, 647228, 23297, [(112721920, 119275520, 166233), (119275520, 124518400, 307695), (124518400, 127795200, 499388), (127795200, 129761280, 684488), (129761280, 130547712, 684488), (130547712, 130940928, 684488), (130940928, 131072000, 684488)]⟩
private theorem h17_hdr : checkLeafHeader p17 = true := by decide
private theorem h17_c0 : checkCells p17 (-131072000) [((-122800128), true), ((-114528256), false), ((-97984512), false), ((-64897024), false), (1277952, false), (1703936, false), (57212928, false), (84967424, false), (98844672, false), (105783296, false), (109252608, false), (110987264, false)] 110987264 = true := by decide
private theorem h17_c1 : checkCells p17 110987264 [(112721920, true), (115998720, false), (117637120, false), (118456320, true), (119275520, false), (121896960, true), (123207680, true), (123863040, false), (124518400, false), (126156800, false), (126976000, true), (127385600, true)] 127385600 = true := by decide
private theorem h17_c2 : checkCells p17 127385600 [(127795200, true), (128286720, false), (128778240, false), (129269760, false), (129515520, false), (129761280, true), (129957888, true), (130154496, false), (130351104, false), (130547712, false), (130744320, false), (130940928, false)] 130940928 = true := by decide
private theorem h17_c3 : checkCells p17 130940928 [(131072000, false)] 131072000 = true := by decide
theorem s2_leaf_17 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((1277952 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((1703936 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((425984 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((1155072 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((1540096 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h17_hdr h17_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h17_hdr h17_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h17_hdr h17_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h17_hdr h17_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h17_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (hc3))))

private def p36 : LeafParams :=
  ⟨240123904, 0, 851968, 1703936, 2555904, 770048, 1540096, 241210, 690997, 1398, [(124518400, 127795200, 452736), (127795200, 129761280, 2203071), (129761280, 130547712, 2203071), (130547712, 130940928, 2203071), (130940928, 131072000, 2203071)]⟩
private theorem h36_hdr : checkLeafHeader p36 = true := by decide
private theorem h36_c0 : checkCells p36 (-131072000) [((-122880000), true), ((-114688000), false), ((-98304000), false), ((-65536000), false), (0, false), (851968, false), (62685184, false), (93601792, false), (109060096, false), (112924672, false), (116789248, false), (120653824, false)] 120653824 = true := by decide
private theorem h36_c1 : checkCells p36 120653824 [(122586112, false), (123069184, true), (123552256, false), (124518400, false), (126156800, false), (126208000, false), (126259200, true), (126361600, false), (126566400, false), (126976000, false), (127795200, false), (129761280, false)] 129761280 = true := by decide
private theorem h36_c2 : checkCells p36 129761280 [(130547712, false), (130940928, false), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_36 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((851968 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((1703936 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((2555904 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((770048 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((1540096 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h36_hdr h36_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h36_hdr h36_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h36_hdr h36_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h36_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (hc2)))

private def p53 : LeafParams :=
  ⟨240123904, 1916928, 2129920, 0, 212992, 385024, 770048, 278738, 651619, 16194, [(112721920, 119275520, 167637), (119275520, 124518400, 295655), (124518400, 127795200, 475412), (127795200, 129761280, 770205), (129761280, 130547712, 980271), (130547712, 130940928, 980271), (130940928, 131072000, 980271)]⟩
private theorem h53_hdr : checkLeafHeader p53 = true := by decide
private theorem h53_c0 : checkCells p53 (-131072000) [((-126916096), true), ((-122760192), false), ((-114448384), false), ((-97824768), false), ((-64577536), false), (1916928, false), (2129920, false), (57425920, false), (85073920, false), (98897920, false), (105809920, false), (109265920, false)] 109265920 = true := by decide
private theorem h53_c1 : checkCells p53 109265920 [(110993920, false), (112721920, true), (115998720, false), (117637120, false), (118456320, false), (118865920, true), (119275520, true), (120586240, true), (121896960, false), (123207680, false), (123535360, false), (123863040, true)] 123863040 = true := by decide
private theorem h53_c2 : checkCells p53 123863040 [(124190720, true), (124518400, false), (125337600, false), (126156800, false), (126976000, false), (127385600, true), (127795200, true), (128286720, false), (128778240, false), (129269760, true), (129515520, true), (129638400, true)] 129638400 = true := by decide
private theorem h53_c3 : checkCells p53 129638400 [(129699840, true), (129761280, true), (129859584, true), (129957888, false), (130154496, false), (130351104, true), (130449408, true), (130498560, true), (130547712, true), (130572288, true), (130596864, false), (130646016, false)] 130646016 = true := by decide
private theorem h53_c4 : checkCells p53 130646016 [(130744320, false), (130842624, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_53 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((1916928 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((2129920 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((212992 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((385024 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((770048 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h53_hdr h53_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h53_hdr h53_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h53_hdr h53_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h53_hdr h53_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h53_hdr h53_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h53_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (hc4)))))

private def p96 : LeafParams :=
  ⟨240123904, 2129920, 2555904, 1277952, 1703936, 0, 770048, 284842, 641281, 0, [(112721920, 119275520, 167476), (119275520, 124518400, 214513), (124518400, 127795200, 214513), (127795200, 129761280, 825244), (129761280, 130547712, 3918093), (130547712, 130940928, 3918093), (130940928, 131072000, 3918093)]⟩
private theorem h96_hdr : checkLeafHeader p96 = true := by decide
private theorem h96_c0 : checkCells p96 (-131072000) [((-128990720), true), ((-126909440), false), ((-122746880), false), ((-114421760), false), ((-97771520), false), ((-64471040), false), (2129920, false), (2555904, false), (57638912, false), (85180416, false), (98951168, false), (105836544, false)] 105836544 = true := by decide
private theorem h96_c1 : checkCells p96 105836544 [(109279232, false), (111000576, false), (111861248, false), (112291584, true), (112721920, true), (115998720, false), (117637120, false), (118456320, true), (118661120, true), (118865920, true), (119070720, true), (119173120, true)] 119173120 = true := by decide
private theorem h96_c2 : checkCells p96 119173120 [(119275520, true), (119439360, true), (119603200, true), (119930880, true), (120586240, true), (120913920, true), (121241600, true), (121405440, true), (121569280, true), (121733120, true), (121815040, true), (121896960, true)] 121896960 = true := by decide
private theorem h96_c3 : checkCells p96 121896960 [(122060800, true), (122224640, true), (122388480, true), (122552320, true), (122880000, true), (123207680, true), (123863040, true), (124518400, false), (125337600, false), (126156800, false), (126976000, false), (127795200, false)] 127795200 = true := by decide
private theorem h96_c4 : checkCells p96 127795200 [(128778240, false), (128901120, false), (128962560, false), (128977920, false), (128985600, false), (128989440, false), (128993280, true), (129024000, true), (129269760, true), (129761280, false), (130547712, false), (130940928, false)] 130940928 = true := by decide
private theorem h96_c5 : checkCells p96 130940928 [(131006464, false), (131039232, false), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_96 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((2129920 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((2555904 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((1277952 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((1703936 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((770048 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h96_hdr h96_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h96_hdr h96_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h96_hdr h96_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h96_hdr h96_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h96_hdr h96_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h96_hdr h96_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h96_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p141 : LeafParams :=
  ⟨240123904, 3035136, 3048448, 0, 106496, 0, 48128, 343108, 567459, 50, [(104857600, 112721920, 156105), (112721920, 119275520, 259806), (119275520, 124518400, 384890), (124518400, 127795200, 566563), (127795200, 129761280, 822958), (129761280, 130547712, 1329524), (130547712, 130940928, 1499875), (130940928, 131072000, 12645658)]⟩
private theorem h141_hdr : checkLeafHeader p141 = true := by decide
private theorem h141_c0 : checkCells p141 (-131072000) [((-126881152), false), ((-122690304), false), ((-114308608), false), ((-97545216), false), ((-64018432), false), (3035136, false), (3048448, false), (53953024, false), (79405312, false), (92131456, false), (98494528, false), (101676064, false)] 101676064 = true := by decide
private theorem h141_c1 : checkCells p141 101676064 [(103266832, false), (103664524, false), (104062216, false), (104459908, false), (104857600, false), (108789760, false), (110755840, false), (111738880, false), (112230400, false), (112721920, false), (114360320, false), (115998720, false)] 115998720 = true := by decide
private theorem h141_c2 : checkCells p141 115998720 [(116817920, false), (117637120, false), (118456320, false), (118865920, false), (119275520, false), (119930880, false), (120586240, false), (121896960, false), (122552320, false), (123207680, false), (123535360, false), (123863040, false)] 123863040 = true := by decide
private theorem h141_c3 : checkCells p141 123863040 [(124190720, false), (124518400, true), (124928000, false), (125337600, false), (126156800, false), (126566400, false), (126976000, false), (127385600, true), (127590400, false), (127692800, false), (127795200, false), (128040960, false)] 128040960 = true := by decide
private theorem h141_c4 : checkCells p141 128040960 [(128286720, false), (128778240, false), (129024000, false), (129269760, true), (129392640, true), (129515520, true), (129638400, true), (129699840, false), (129761280, false), (129957888, false), (130154496, false), (130351104, false)] 130351104 = true := by decide
private theorem h141_c5 : checkCells p141 130351104 [(130547712, false), (130744320, false), (130842624, false), (130891776, false), (130916352, true), (130940928, false), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_141 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3035136 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3048448 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((106496 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((48128 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h141_hdr h141_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h141_hdr h141_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h141_hdr h141_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h141_hdr h141_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h141_hdr h141_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h141_hdr h141_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h141_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p159 : LeafParams :=
  ⟨240123904, 3128320, 3141632, 0, 106496, 48128, 96256, 343803, 566347, 12315, [(104857600, 112721920, 155556), (112721920, 119275520, 256370), (119275520, 124518400, 386217), (124518400, 127795200, 544396), (127795200, 129761280, 842763), (129761280, 130547712, 1274233), (130547712, 130940928, 1509565), (130940928, 131072000, 1509565)]⟩
private theorem h159_hdr : checkLeafHeader p159 = true := by decide
private theorem h159_c0 : checkCells p159 (-131072000) [((-126878240), false), ((-122684480), false), ((-114296960), false), ((-97521920), false), ((-63971840), false), (3128320, false), (3141632, false), (53999616, false), (79428608, false), (92143104, false), (98500352, false), (101678976, false)] 101678976 = true := by decide
private theorem h159_c1 : checkCells p159 101678976 [(103268288, false), (104062944, false), (104460272, false), (104857600, false), (108789760, false), (110755840, true), (111738880, true), (112230400, false), (112721920, true), (113541120, false), (114360320, false), (115998720, false)] 115998720 = true := by decide
private theorem h159_c2 : checkCells p159 115998720 [(116817920, false), (117637120, false), (118456320, true), (118865920, false), (119275520, false), (119930880, false), (120586240, false), (121896960, false), (122552320, false), (123207680, false), (123535360, false), (123863040, false)] 123863040 = true := by decide
private theorem h159_c3 : checkCells p159 123863040 [(124190720, false), (124354560, false), (124518400, false), (124928000, false), (125337600, false), (126156800, false), (126566400, false), (126976000, false), (127385600, true), (127590400, false), (127692800, false), (127795200, false)] 127795200 = true := by decide
private theorem h159_c4 : checkCells p159 127795200 [(128040960, false), (128286720, false), (128778240, false), (129269760, false), (129515520, false), (129638400, false), (129699840, false), (129761280, false), (129957888, false), (130154496, false), (130351104, false), (130449408, false)] 130449408 = true := by decide
private theorem h159_c5 : checkCells p159 130449408 [(130498560, false), (130547712, true), (130596864, true), (130646016, false), (130744320, false), (130842624, false), (130940928, false), (131006464, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_159 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3128320 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3141632 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((106496 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((48128 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((96256 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h159_hdr h159_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h159_hdr h159_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h159_hdr h159_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h159_hdr h159_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h159_hdr h159_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h159_hdr h159_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h159_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p168 : LeafParams :=
  ⟨240123904, 3088384, 3194880, 0, 106496, 96256, 192512, 344087, 565655, 12455, [(104857600, 112721920, 155765), (112721920, 119275520, 254842), (119275520, 124518400, 386753), (124518400, 127795200, 538007), (127795200, 129761280, 859210), (129761280, 130547712, 1293137), (130547712, 130940928, 1536769), (130940928, 131072000, 1536769)]⟩
private theorem h168_hdr : checkLeafHeader p168 = true := by decide
private theorem h168_c0 : checkCells p168 (-131072000) [((-126879488), true), ((-122686976), false), ((-114301952), false), ((-97531904), false), ((-63991808), false), (3088384, false), (3194880, false), (54026240, false), (79441920, false), (92149760, false), (98503680, false), (101680640, false)] 101680640 = true := by decide
private theorem h168_c1 : checkCells p168 101680640 [(103269120, true), (103666240, false), (104063360, false), (104460480, false), (104659040, false), (104857600, false), (108789760, false), (109772800, false), (110755840, false), (111247360, false), (111738880, true), (112230400, true)] 112230400 = true := by decide
private theorem h168_c2 : checkCells p168 112230400 [(112476160, false), (112721920, true), (113541120, false), (114360320, false), (115998720, false), (116817920, false), (117637120, true), (118456320, true), (118865920, true), (119070720, false), (119275520, false), (119930880, false)] 119930880 = true := by decide
private theorem h168_c3 : checkCells p168 119930880 [(120586240, false), (121896960, false), (122552320, false), (123207680, false), (123863040, true), (124190720, false), (124272640, false), (124354560, true), (124518400, true), (124928000, true), (125337600, false), (126156800, false)] 126156800 = true := by decide
private theorem h168_c4 : checkCells p168 126156800 [(126566400, false), (126976000, false), (127385600, false), (127590400, false), (127692800, true), (127795200, false), (128286720, true), (128778240, false), (129269760, false), (129515520, false), (129638400, true), (129761280, true)] 129761280 = true := by decide
private theorem h168_c5 : checkCells p168 129761280 [(129957888, false), (130154496, false), (130351104, false), (130449408, true), (130498560, true), (130523136, true), (130547712, true), (130572288, true), (130596864, false), (130646016, false), (130695168, false), (130744320, false)] 130744320 = true := by decide
private theorem h168_c6 : checkCells p168 130744320 [(130793472, false), (130842624, false), (130891776, false), (130940928, false), (131006464, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_168 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3088384 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3194880 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((106496 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((96256 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((192512 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h168_hdr h168_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h168_hdr h168_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h168_hdr h168_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h168_hdr h168_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h168_hdr h168_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h168_hdr h168_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc6 := checkCells_cons_sound h168_hdr h168_c6 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h168_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (intervalNeg_trans hc5 (hc6)))))))

private def p175 : LeafParams :=
  ⟨240123904, 3168256, 3194880, 106496, 212992, 0, 192512, 344200, 565415, 14619, [(104857600, 112721920, 153601), (112721920, 119275520, 253157), (119275520, 124518400, 382482), (124518400, 127795200, 532341), (127795200, 129761280, 832243), (129761280, 130547712, 1187652), (130547712, 130940928, 1418665), (130940928, 131072000, 1418665)]⟩
private theorem h175_hdr : checkLeafHeader p175 = true := by decide
private theorem h175_c0 : checkCells p175 (-131072000) [((-128974496), true), ((-126876992), false), ((-122681984), false), ((-114291968), false), ((-97511936), false), ((-63951872), false), (3168256, false), (3194880, false), (54026240, false), (79441920, false), (92149760, false), (98503680, false)] 98503680 = true := by decide
private theorem h175_c1 : checkCells p175 98503680 [(101680640, false), (103269120, false), (104063360, true), (104460480, false), (104857600, true), (108789760, false), (109772800, false), (110755840, true), (111247360, true), (111738880, true), (112230400, true), (112476160, true)] 112476160 = true := by decide
private theorem h175_c2 : checkCells p175 112476160 [(112721920, true), (113541120, true), (114360320, false), (115998720, false), (116817920, false), (117637120, true), (118046720, true), (118456320, true), (118865920, true), (119070720, false), (119275520, true), (119930880, true)] 119930880 = true := by decide
private theorem h175_c3 : checkCells p175 119930880 [(120586240, false), (121896960, false), (122552320, false), (123207680, true), (123863040, true), (124190720, true), (124272640, false), (124354560, true), (124518400, true), (124723200, false), (124928000, false), (125337600, false)] 125337600 = true := by decide
private theorem h175_c4 : checkCells p175 125337600 [(126156800, false), (126566400, false), (126976000, false), (127385600, true), (127590400, false), (127692800, true), (127795200, false), (128040960, false), (128286720, false), (128778240, false), (129269760, false), (129515520, false)] 129515520 = true := by decide
private theorem h175_c5 : checkCells p175 129515520 [(129576960, true), (129638400, true), (129699840, true), (129761280, true), (129957888, true), (130154496, false), (130351104, false), (130400256, true), (130449408, true), (130461696, true), (130467840, true), (130473984, true)] 130473984 = true := by decide
private theorem h175_c6 : checkCells p175 130473984 [(130480128, true), (130483200, true), (130486272, true), (130492416, true), (130498560, true), (130504704, true), (130510848, true), (130523136, true), (130535424, true), (130547712, true), (130560000, true), (130572288, true)] 130572288 = true := by decide
private theorem h175_c7 : checkCells p175 130572288 [(130596864, true), (130646016, true), (130695168, true), (130744320, true), (130793472, true), (130818048, true), (130842624, true), (130867200, true), (130891776, true), (130916352, true), (130940928, false), (130957312, false)] 130957312 = true := by decide
private theorem h175_c8 : checkCells p175 130957312 [(130973696, false), (131006464, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_175 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3168256 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3194880 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((106496 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((212992 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((192512 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h175_hdr h175_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h175_hdr h175_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h175_hdr h175_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h175_hdr h175_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h175_hdr h175_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h175_hdr h175_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc6 := checkCells_cons_sound h175_hdr h175_c6 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc7 := checkCells_cons_sound h175_hdr h175_c7 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc8 := checkCells_cons_sound h175_hdr h175_c8 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h175_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (intervalNeg_trans hc5 (intervalNeg_trans hc6 (intervalNeg_trans hc7 (hc8)))))))))

private def p196 : LeafParams :=
  ⟨240123904, 3328000, 3341312, 0, 106496, 48128, 96256, 344644, 565566, 12313, [(104857600, 112721920, 154993), (112721920, 119275520, 255896), (119275520, 124518400, 386508), (124518400, 127795200, 544071), (127795200, 129761280, 842584), (129761280, 130547712, 1274039), (130547712, 130940928, 1509362), (130940928, 131072000, 1509362)]⟩
private theorem h196_hdr : checkLeafHeader p196 = true := by decide
private theorem h196_c0 : checkCells p196 (-131072000) [((-126872000), false), ((-122672000), false), ((-114272000), false), ((-97472000), false), ((-63872000), false), (3328000, false), (3341312, false), (54099456, false), (79478528, false), (92168064, false), (98512832, false), (101685216, false)] 101685216 = true := by decide
private theorem h196_c1 : checkCells p196 101685216 [(103271408, false), (104064504, false), (104461052, false), (104857600, false), (108789760, false), (110755840, true), (111738880, false), (112230400, false), (112721920, false), (113541120, false), (114360320, false), (115998720, false)] 115998720 = true := by decide
private theorem h196_c2 : checkCells p196 115998720 [(116817920, false), (117637120, false), (118456320, true), (118865920, false), (119275520, false), (119930880, false), (120586240, false), (121896960, false), (122552320, false), (123207680, false), (123863040, true), (124190720, false)] 124190720 = true := by decide
private theorem h196_c3 : checkCells p196 124190720 [(124354560, false), (124518400, false), (124928000, false), (125337600, false), (126156800, false), (126566400, false), (126976000, false), (127385600, false), (127590400, false), (127692800, false), (127795200, false), (128286720, true)] 128286720 = true := by decide
private theorem h196_c4 : checkCells p196 128286720 [(128778240, false), (129269760, false), (129515520, false), (129638400, false), (129761280, true), (129957888, false), (130154496, false), (130351104, false), (130449408, false), (130498560, false), (130547712, true), (130596864, false)] 130596864 = true := by decide
private theorem h196_c5 : checkCells p196 130596864 [(130646016, false), (130744320, false), (130842624, false), (130940928, false), (131006464, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_196 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3328000 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3341312 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((106496 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((48128 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((96256 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h196_hdr h196_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h196_hdr h196_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h196_hdr h196_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h196_hdr h196_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h196_hdr h196_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h196_hdr h196_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h196_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p227 : LeafParams :=
  ⟨240123904, 3194880, 3407872, 0, 212992, 481280, 577536, 345109, 562926, 17907, [(104857600, 112721920, 151968), (112721920, 119275520, 253418), (119275520, 124518400, 371348), (124518400, 127795200, 546550), (127795200, 129761280, 858372), (129761280, 130547712, 1087598), (130547712, 130940928, 1087598), (130940928, 131072000, 1087598)]⟩
private theorem h227_hdr : checkLeafHeader p227 = true := by decide
private theorem h227_c0 : checkCells p227 (-131072000) [((-126876160), true), ((-122680320), false), ((-114288640), false), ((-97505280), false), ((-63938560), false), (3194880, false), (3407872, false), (54132736, false), (79495168, false), (92176384, false), (98516992, false), (101687296, false)] 101687296 = true := by decide
private theorem h227_c1 : checkCells p227 101687296 [(103272448, false), (104065024, false), (104857600, true), (108789760, false), (110755840, false), (111738880, false), (112230400, true), (112721920, true), (114360320, true), (115998720, false), (117637120, false), (118456320, false)] 118456320 = true := by decide
private theorem h227_c2 : checkCells p227 118456320 [(118865920, true), (119275520, true), (119930880, false), (120586240, false), (121896960, false), (123207680, false), (123863040, false), (124190720, true), (124518400, false), (125337600, true), (126156800, false), (126976000, false)] 126976000 = true := by decide
private theorem h227_c3 : checkCells p227 126976000 [(127180800, false), (127385600, true), (127590400, false), (127795200, false), (128286720, false), (128778240, false), (129269760, true), (129515520, true), (129638400, true), (129761280, true), (129859584, true), (129957888, false)] 129957888 = true := by decide
private theorem h227_c4 : checkCells p227 129957888 [(130154496, false), (130351104, true), (130449408, false), (130498560, false), (130547712, false), (130596864, false), (130646016, false), (130744320, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_227 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3194880 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3407872 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((212992 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((481280 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((577536 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h227_hdr h227_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h227_hdr h227_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h227_hdr h227_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h227_hdr h227_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h227_hdr h227_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h227_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (hc4)))))

private def p247 : LeafParams :=
  ⟨240123904, 2981888, 3194880, 425984, 638976, 385024, 770048, 345383, 560562, 25282, [(104857600, 112721920, 150086), (112721920, 119275520, 248084), (119275520, 124518400, 362752), (124518400, 127795200, 526331), (127795200, 129761280, 741056), (129761280, 130547712, 858046), (130547712, 130940928, 858046), (130940928, 131072000, 858046)]⟩
private theorem h247_hdr : checkLeafHeader p247 = true := by decide
private theorem h247_c0 : checkCells p247 (-131072000) [((-128977408), true), ((-126882816), false), ((-122693632), false), ((-114315264), false), ((-97558528), false), ((-64045056), false), (2981888, false), (3194880, false), (54026240, false), (79441920, false), (92149760, false), (98503680, false)] 98503680 = true := by decide
private theorem h247_c1 : checkCells p247 98503680 [(101680640, false), (103269120, false), (104063360, false), (104460480, true), (104857600, true), (108789760, false), (110755840, false), (111738880, false), (111984640, true), (112230400, true), (112721920, true), (113541120, true)] 113541120 = true := by decide
private theorem h247_c2 : checkCells p247 113541120 [(114360320, false), (115998720, false), (117637120, false), (118456320, false), (118865920, true), (119275520, true), (119930880, true), (120586240, false), (121896960, false), (123207680, false), (123535360, false), (123699200, false)] 123699200 = true := by decide
private theorem h247_c3 : checkCells p247 123699200 [(123863040, true), (124190720, true), (124518400, true), (125337600, true), (126156800, false), (126976000, false), (127180800, true), (127385600, true), (127590400, true), (127795200, true), (128286720, true), (128778240, false)] 128778240 = true := by decide
private theorem h247_c4 : checkCells p247 128778240 [(129024000, true), (129269760, true), (129392640, true), (129515520, true), (129546240, true), (129576960, true), (129592320, true), (129607680, true), (129615360, true), (129623040, true), (129630720, true), (129638400, true)] 129638400 = true := by decide
private theorem h247_c5 : checkCells p247 129638400 [(129653760, true), (129669120, true), (129684480, true), (129699840, true), (129730560, true), (129761280, true), (129785856, true), (129810432, true), (129859584, true), (129957888, true), (130056192, true), (130154496, true)] 130154496 = true := by decide
private theorem h247_c6 : checkCells p247 130154496 [(130252800, true), (130351104, true), (130400256, true), (130449408, true), (130498560, true), (130547712, true), (130572288, true), (130596864, true), (130646016, true), (130695168, true), (130744320, true), (130793472, true)] 130793472 = true := by decide
private theorem h247_c7 : checkCells p247 130793472 [(130842624, true), (130891776, false), (130940928, false), (131006464, false), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_247 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((2981888 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3194880 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((425984 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((638976 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((385024 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((770048 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h247_hdr h247_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h247_hdr h247_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h247_hdr h247_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h247_hdr h247_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h247_hdr h247_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h247_hdr h247_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc6 := checkCells_cons_sound h247_hdr h247_c6 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc7 := checkCells_cons_sound h247_hdr h247_c7 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h247_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (intervalNeg_trans hc5 (intervalNeg_trans hc6 (hc7))))))))

private def p250 : LeafParams :=
  ⟨240123904, 2555904, 2768896, 0, 212992, 770048, 1155072, 284673, 643984, 19166, [(112721920, 119275520, 166183), (119275520, 124518400, 300945), (124518400, 127795200, 506002), (127795200, 129761280, 767214), (129761280, 130547712, 767214), (130547712, 130940928, 767214), (130940928, 131072000, 767214)]⟩
private theorem h250_hdr : checkLeafHeader p250 = true := by decide
private theorem h250_c0 : checkCells p250 (-131072000) [((-128984064), true), ((-126896128), false), ((-122720256), false), ((-114368512), false), ((-97665024), false), ((-64258048), false), (2555904, false), (2768896, false), (57745408, false), (85233664, false), (98977792, false), (105849856, false)] 105849856 = true := by decide
private theorem h250_c1 : checkCells p250 105849856 [(109285888, false), (111003904, false), (111433408, false), (111862912, true), (112292416, true), (112721920, true), (115998720, false), (117637120, false), (118046720, false), (118456320, true), (118865920, true), (119275520, false)] 119275520 = true := by decide
private theorem h250_c2 : checkCells p250 119275520 [(120586240, false), (121896960, false), (123207680, false), (123371520, true), (123535360, true), (123863040, true), (124518400, true), (126156800, true), (126566400, false), (126771200, true), (126976000, true), (127180800, true)] 127180800 = true := by decide
private theorem h250_c3 : checkCells p250 127180800 [(127385600, true), (127590400, true), (127795200, false), (128286720, false), (128778240, false), (129269760, false), (129515520, false), (129638400, false), (129761280, true), (129859584, true), (129957888, true), (130056192, true)] 130056192 = true := by decide
private theorem h250_c4 : checkCells p250 130056192 [(130105344, true), (130154496, true), (130179072, true), (130203648, true), (130228224, true), (130252800, true), (130301952, true), (130351104, true), (130400256, true), (130449408, true), (130547712, false), (130646016, false)] 130646016 = true := by decide
private theorem h250_c5 : checkCells p250 130646016 [(130744320, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_250 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((2555904 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((2768896 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((212992 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((770048 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((1155072 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h250_hdr h250_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h250_hdr h250_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h250_hdr h250_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h250_hdr h250_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h250_hdr h250_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h250_hdr h250_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h250_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p277 : LeafParams :=
  ⟨240123904, 2129920, 2555904, 0, 425984, 1540096, 2310144, 289659, 633329, 26595, [(112721920, 119275520, 176525), (119275520, 124518400, 333341), (124518400, 127795200, 513795), (127795200, 129761280, 616493), (129761280, 130547712, 616493), (130547712, 130940928, 616493), (130940928, 131072000, 616493)]⟩
private theorem h277_hdr : checkLeafHeader p277 = true := by decide
private theorem h277_c0 : checkCells p277 (-131072000) [((-128990720), true), ((-126909440), false), ((-122746880), false), ((-114421760), false), ((-97771520), false), ((-64471040), false), (2129920, false), (2555904, false), (57638912, false), (85180416, false), (98951168, false), (105836544, false)] 105836544 = true := by decide
private theorem h277_c1 : checkCells p277 105836544 [(109279232, false), (110139904, false), (111000576, true), (111861248, true), (112721920, true), (115998720, false), (116817920, false), (117227520, true), (117637120, true), (118456320, true), (119275520, true), (121896960, true)] 121896960 = true := by decide
private theorem h277_c2 : checkCells p277 121896960 [(122060800, false), (122224640, true), (122552320, true), (123207680, true), (123863040, true), (124518400, true), (125337600, false), (126156800, true), (126566400, true), (126976000, true), (127180800, true), (127385600, true)] 127385600 = true := by decide
private theorem h277_c3 : checkCells p277 127385600 [(127488000, true), (127590400, true), (127692800, true), (127795200, true), (127918080, true), (128040960, true), (128286720, true), (128778240, true), (129024000, true), (129146880, true), (129208320, true), (129269760, true)] 129269760 = true := by decide
private theorem h277_c4 : checkCells p277 129269760 [(129300480, true), (129331200, true), (129361920, true), (129392640, true), (129423360, true), (129454080, true), (129484800, true), (129515520, true), (129546240, true), (129576960, true), (129607680, true), (129638400, true)] 129638400 = true := by decide
private theorem h277_c5 : checkCells p277 129638400 [(129699840, true), (129761280, true), (129810432, true), (129859584, true), (129957888, true), (130056192, true), (130154496, false), (130351104, false), (130547712, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_277 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((2129920 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((2555904 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((425984 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((1540096 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((2310144 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h277_hdr h277_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h277_hdr h277_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h277_hdr h277_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h277_hdr h277_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h277_hdr h277_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h277_hdr h277_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h277_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p287 : LeafParams :=
  ⟨240123904, 2555904, 3407872, 425984, 851968, 1540096, 2310144, 348072, 551658, 32283, [(104857600, 112721920, 147417), (112721920, 119275520, 249075), (119275520, 124518400, 385670), (124518400, 127795200, 560847), (127795200, 129761280, 689617), (129761280, 130547712, 689617), (130547712, 130940928, 689617), (130940928, 131072000, 689617)]⟩
private theorem h287_hdr : checkLeafHeader p287 = true := by decide
private theorem h287_c0 : checkCells p287 (-131072000) [((-126896128), true), ((-122720256), false), ((-114368512), false), ((-97665024), false), ((-64258048), false), (2555904, false), (3407872, false), (54132736, false), (79495168, false), (92176384, false), (98516992, false), (101687296, false)] 101687296 = true := by decide
private theorem h287_c1 : checkCells p287 101687296 [(103272448, true), (104065024, true), (104857600, true), (108789760, true), (109772800, false), (110755840, true), (111738880, true), (112721920, true), (114360320, false), (115998720, false), (116817920, false), (117637120, true)] 117637120 = true := by decide
private theorem h287_c2 : checkCells p287 117637120 [(118456320, true), (119275520, true), (121896960, true), (122552320, true), (123207680, true), (123863040, true), (124518400, true), (125337600, false), (125747200, true), (126156800, true), (126566400, true), (126976000, true)] 126976000 = true := by decide
private theorem h287_c3 : checkCells p287 126976000 [(127385600, true), (127590400, true), (127795200, true), (128040960, true), (128286720, false), (128778240, true), (129269760, true), (129515520, true), (129638400, true), (129761280, true), (129810432, true), (129859584, true)] 129859584 = true := by decide
private theorem h287_c4 : checkCells p287 129859584 [(129957888, true), (130056192, true), (130154496, true), (130252800, true), (130351104, true), (130449408, true), (130547712, true), (130646016, false), (130744320, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_287 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((2555904 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3407872 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((425984 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((851968 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((1540096 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((2310144 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h287_hdr h287_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h287_hdr h287_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h287_hdr h287_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h287_hdr h287_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h287_hdr h287_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h287_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (hc4)))))

private def p296 : LeafParams :=
  ⟨240123904, 1703936, 2555904, 2555904, 3407872, 770048, 1540096, 343838, 552760, 0, [(104857600, 112721920, 137051), (112721920, 119275520, 149022), (119275520, 124518400, 149022), (124518400, 127795200, 534008), (127795200, 129761280, 2736690), (129761280, 130547712, 2736690), (130547712, 130940928, 2736690), (130940928, 131072000, 2736690)]⟩
private theorem h296_hdr : checkLeafHeader p296 = true := by decide
private theorem h296_c0 : checkCells p296 (-131072000) [((-122773504), true), ((-114475008), false), ((-97878016), false), ((-64684032), false), (1703936, false), (2555904, false), (53706752, false), (79282176, false), (92069888, false), (98463744, false), (101660672, false), (104857600, false)] 104857600 = true := by decide
private theorem h296_c1 : checkCells p296 104857600 [(108789760, false), (110755840, false), (112721920, false), (114360320, false), (115998720, false), (119275520, true), (121896960, false), (124518400, false), (126156800, false), (126566400, true), (126976000, false), (127795200, false)] 127795200 = true := by decide
private theorem h296_c2 : checkCells p296 127795200 [(129761280, false), (130547712, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_296 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((1703936 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((2555904 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((2555904 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((3407872 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((770048 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((1540096 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h296_hdr h296_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h296_hdr h296_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h296_hdr h296_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h296_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (hc2)))

private def p367 : LeafParams :=
  ⟨240123904, 3727360, 3833856, 106496, 212992, 0, 192512, 347698, 561655, 14645, [(104857600, 112721920, 154857), (112721920, 119275520, 254072), (119275520, 124518400, 383453), (124518400, 127795200, 533484), (127795200, 129761280, 833850), (129761280, 130547712, 1189848), (130547712, 130940928, 1421249), (130940928, 131072000, 1421249)]⟩
private theorem h367_hdr : checkLeafHeader p367 = true := by decide
private theorem h367_c0 : checkCells p367 (-131072000) [((-126859520), true), ((-122647040), false), ((-114222080), false), ((-97372160), false), ((-63672320), false), (3727360, false), (3833856, false), (54345728, false), (79601664, false), (92229632, false), (98543616, false), (101700608, false)] 101700608 = true := by decide
private theorem h367_c1 : checkCells p367 101700608 [(103279104, false), (104068352, true), (104462976, false), (104857600, true), (108789760, false), (109772800, false), (110755840, false), (111738880, true), (112230400, true), (112476160, false), (112721920, true), (113541120, true)] 113541120 = true := by decide
private theorem h367_c2 : checkCells p367 113541120 [(114360320, false), (115998720, false), (116817920, false), (117637120, true), (118456320, true), (118865920, true), (119070720, false), (119275520, false), (119930880, false), (120586240, false), (121896960, false), (122552320, false)] 122552320 = true := by decide
private theorem h367_c3 : checkCells p367 122552320 [(123207680, false), (123863040, true), (124190720, true), (124354560, true), (124518400, true), (124928000, true), (125337600, false), (126156800, false), (126976000, true), (127385600, false), (127590400, false), (127692800, true)] 127692800 = true := by decide
private theorem h367_c4 : checkCells p367 127692800 [(127795200, false), (128286720, true), (128778240, false), (129269760, false), (129515520, false), (129638400, true), (129761280, true), (129957888, true), (130154496, false), (130351104, false), (130449408, true), (130498560, true)] 130498560 = true := by decide
private theorem h367_c5 : checkCells p367 130498560 [(130523136, true), (130547712, true), (130572288, true), (130596864, false), (130646016, false), (130744320, true), (130793472, false), (130842624, false), (130891776, false), (130916352, false), (130940928, false), (130973696, false)] 130973696 = true := by decide
private theorem h367_c6 : checkCells p367 130973696 [(131006464, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_367 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3727360 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3833856 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((106496 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((212992 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((192512 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h367_hdr h367_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h367_hdr h367_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h367_hdr h367_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h367_hdr h367_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h367_hdr h367_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h367_hdr h367_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc6 := checkCells_cons_sound h367_hdr h367_c6 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h367_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (intervalNeg_trans hc5 (hc6)))))))

private def p381 : LeafParams :=
  ⟨240123904, 3620864, 3833856, 425984, 638976, 0, 192512, 347428, 561487, 0, [(104857600, 112721920, 154636), (112721920, 119275520, 259081), (119275520, 124518400, 367146), (124518400, 127795200, 561265), (127795200, 129761280, 608666), (129761280, 130547712, 840007), (130547712, 130940928, 6491178), (130940928, 131072000, 6491178)]⟩
private theorem h381_hdr : checkLeafHeader p381 = true := by decide
private theorem h381_c0 : checkCells p381 (-131072000) [((-122653696), true), ((-114235392), false), ((-97398784), false), ((-63725568), false), (3620864, false), (3833856, false), (54345728, false), (79601664, false), (92229632, false), (98543616, false), (101700608, false), (103279104, false)] 103279104 = true := by decide
private theorem h381_c1 : checkCells p381 103279104 [(104857600, true), (108789760, false), (110755840, false), (111738880, false), (112721920, false), (114360320, false), (115998720, false), (117637120, false), (118456320, false), (119275520, true), (119930880, false), (120586240, false)] 120586240 = true := by decide
private theorem h381_c2 : checkCells p381 120586240 [(121896960, false), (123207680, true), (123863040, false), (124190720, false), (124518400, false), (125337600, false), (126156800, false), (126976000, false), (127385600, false), (127590400, false), (127795200, false), (128040960, false)] 128040960 = true := by decide
private theorem h381_c3 : checkCells p381 128040960 [(128286720, false), (128778240, false), (129269760, false), (129761280, false), (130154496, false), (130351104, false), (130449408, false), (130547712, false), (130940928, false), (131006464, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_381 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3620864 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3833856 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((425984 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((638976 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((192512 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h381_hdr h381_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h381_hdr h381_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h381_hdr h381_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h381_hdr h381_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h381_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (hc3))))

private def p383 : LeafParams :=
  ⟨240123904, 3620864, 3833856, 638976, 851968, 0, 385024, 348592, 558453, 0, [(104857600, 112721920, 154413), (112721920, 119275520, 243801), (119275520, 124518400, 374990), (124518400, 127795200, 404986), (127795200, 129761280, 404986), (129761280, 130547712, 4030091), (130547712, 130940928, 4030091), (130940928, 131072000, 4030091)]⟩
private theorem h383_hdr : checkLeafHeader p383 = true := by decide
private theorem h383_c0 : checkCells p383 (-131072000) [((-122653696), true), ((-114235392), false), ((-97398784), false), ((-63725568), false), (3620864, false), (3833856, false), (54345728, false), (79601664, false), (92229632, false), (98543616, false), (101700608, false), (103279104, false)] 103279104 = true := by decide
private theorem h383_c1 : checkCells p383 103279104 [(104857600, true), (108789760, false), (110755840, false), (111738880, false), (112721920, true), (114360320, true), (115998720, false), (117637120, true), (118456320, false), (118865920, false), (119275520, true), (120586240, true)] 120586240 = true := by decide
private theorem h383_c2 : checkCells p383 120586240 [(121896960, false), (123207680, false), (123863040, false), (124190720, false), (124518400, true), (124723200, true), (124928000, false), (125337600, false), (126156800, true), (126976000, true), (127795200, false), (128778240, false)] 128778240 = true := by decide
private theorem h383_c3 : checkCells p383 128778240 [(129269760, false), (129331200, false), (129392640, true), (129515520, false), (129761280, false), (130547712, false), (130940928, false), (131006464, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_383 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3620864 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3833856 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((638976 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((851968 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((385024 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h383_hdr h383_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h383_hdr h383_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h383_hdr h383_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h383_hdr h383_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h383_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (hc3))))

private def p427 : LeafParams :=
  ⟨240123904, 3833856, 4259840, 851968, 1277952, 770048, 1540096, 353467, 547254, 36305, [(104857600, 112721920, 147883), (112721920, 119275520, 243366), (119275520, 124518400, 358829), (124518400, 127795200, 499687), (127795200, 129761280, 603481), (129761280, 130547712, 603481), (130547712, 130940928, 603481), (130940928, 131072000, 603481)]⟩
private theorem h427_hdr : checkLeafHeader p427 = true := by decide
private theorem h427_c0 : checkCells p427 (-131072000) [((-126856192), true), ((-122640384), false), ((-114208768), false), ((-97345536), false), ((-63619072), false), (3833856, false), (4259840, false), (54558720, false), (79708160, false), (92282880, false), (98570240, false), (101713920, false)] 101713920 = true := by decide
private theorem h427_c1 : checkCells p427 101713920 [(103285760, false), (104857600, true), (108789760, true), (110755840, false), (111738880, true), (112721920, true), (114360320, true), (115998720, false), (117637120, false), (118456320, true), (119275520, true), (120586240, true)] 120586240 = true := by decide
private theorem h427_c2 : checkCells p427 120586240 [(121896960, false), (123207680, true), (123863040, true), (124518400, true), (125337600, true), (126156800, false), (126976000, true), (127385600, true), (127590400, true), (127795200, true), (128040960, true), (128286720, true)] 128286720 = true := by decide
private theorem h427_c3 : checkCells p427 128286720 [(128778240, true), (129269760, true), (129515520, true), (129761280, true), (129859584, true), (129957888, true), (130154496, true), (130351104, true), (130547712, true), (130646016, true), (130744320, true), (130940928, true)] 130940928 = true := by decide
private theorem h427_c4 : checkCells p427 130940928 [(131072000, true)] 131072000 = true := by decide
theorem s2_leaf_427 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3833856 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((4259840 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((851968 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((1277952 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((770048 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((1540096 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h427_hdr h427_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h427_hdr h427_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h427_hdr h427_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h427_hdr h427_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h427_hdr h427_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h427_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (hc4)))))

private def p454 : LeafParams :=
  ⟨240123904, 4712448, 4739072, 0, 212992, 0, 96256, 351901, 558097, 102, [(104857600, 112721920, 153675), (112721920, 119275520, 259717), (119275520, 124518400, 378635), (124518400, 127795200, 551898), (127795200, 129761280, 799638), (129761280, 130547712, 800198), (130547712, 130940928, 3284088), (130940928, 131072000, 12102164)]⟩
private theorem h454_hdr : checkLeafHeader p454 = true := by decide
private theorem h454_c0 : checkCells p454 (-131072000) [((-122585472), false), ((-114098944), false), ((-97125888), false), ((-63179776), false), (4712448, false), (4739072, false), (54798336, false), (79827968, false), (92342784, false), (98600192, false), (101728896, false), (103293248, false)] 103293248 = true := by decide
private theorem h454_c1 : checkCells p454 103293248 [(104857600, false), (108789760, false), (110755840, false), (111738880, false), (112721920, false), (114360320, false), (115998720, false), (117637120, false), (118456320, false), (119275520, true), (119930880, false), (120586240, false)] 120586240 = true := by decide
private theorem h454_c2 : checkCells p454 120586240 [(121896960, false), (122552320, false), (123207680, false), (123863040, true), (124190720, false), (124518400, true), (124928000, false), (125337600, false), (126156800, false), (126976000, false), (127385600, false), (127590400, false)] 127590400 = true := by decide
private theorem h454_c3 : checkCells p454 127590400 [(127795200, false), (128286720, true), (128778240, false), (129269760, false), (129515520, false), (129638400, false), (129761280, false), (129957888, true), (130154496, false), (130351104, false), (130547712, false), (130744320, false)] 130744320 = true := by decide
private theorem h454_c4 : checkCells p454 130744320 [(130940928, false), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_454 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((4712448 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((4739072 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((212992 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((96256 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h454_hdr h454_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h454_hdr h454_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h454_hdr h454_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h454_hdr h454_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h454_hdr h454_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h454_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (hc4)))))

private def p494 : LeafParams :=
  ⟨240123904, 4259840, 4685824, 851968, 1277952, 0, 385024, 385532, 505769, 0, [(91750400, 104857600, 45238), (104857600, 112721920, 246410), (112721920, 119275520, 266085), (119275520, 124518400, 405733), (124518400, 127795200, 434768), (127795200, 129761280, 434768), (129761280, 130547712, 4246617), (130547712, 130940928, 4246617), (130940928, 131072000, 4246617)]⟩
private theorem h494_hdr : checkLeafHeader p494 = true := by decide
private theorem h494_c0 : checkCells p494 (-131072000) [((-122613760), true), ((-114155520), false), ((-97239040), false), ((-63406080), false), (4259840, false), (4685824, false), (48218112, false), (69984256, false), (91750400, false), (98304000, false), (99942400, false), (101580800, false)] 101580800 = true := by decide
private theorem h494_c1 : checkCells p494 101580800 [(103219200, false), (104038400, false), (104857600, true), (108789760, false), (112721920, false), (115998720, false), (117637120, false), (118456320, false), (119275520, false), (120586240, false), (121896960, false), (123207680, false)] 123207680 = true := by decide
private theorem h494_c2 : checkCells p494 123207680 [(123863040, false), (124518400, true), (125337600, true), (126156800, false), (126976000, false), (127795200, false), (128778240, false), (129269760, false), (129331200, false), (129392640, false), (129515520, false), (129761280, false)] 129761280 = true := by decide
private theorem h494_c3 : checkCells p494 129761280 [(130547712, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_494 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((4259840 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((4685824 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((851968 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((1277952 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((385024 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h494_hdr h494_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h494_hdr h494_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h494_hdr h494_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h494_hdr h494_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h494_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (hc3))))

private def p549 : LeafParams :=
  ⟨240123904, 3407872, 5111808, 1703936, 3407872, 3080192, 6160384, 368055, 510261, 64101, [(91750400, 104857600, 1709), (104857600, 112721920, 189402), (112721920, 119275520, 281105), (119275520, 124518400, 355478), (124518400, 127795200, 355478), (127795200, 129761280, 355478), (129761280, 130547712, 355478), (130547712, 130940928, 355478), (130940928, 131072000, 355478)]⟩
private theorem h549_hdr : checkLeafHeader p549 = true := by decide
private theorem h549_c0 : checkCells p549 (-131072000) [((-122667008), true), ((-114262016), false), ((-97452032), false), ((-63832064), false), (3407872, false), (5111808, false), (48431104, false), (70090752, false), (91750400, false), (98304000, false), (99942400, true), (101580800, true)] 101580800 = true := by decide
private theorem h549_c1 : checkCells p549 101580800 [(103219200, true), (104857600, true), (105840640, true), (106332160, false), (106823680, true), (108789760, true), (112721920, true), (112926720, false), (113131520, true), (113541120, true), (114360320, true), (115998720, true)] 115998720 = true := by decide
private theorem h549_c2 : checkCells p549 115998720 [(117637120, true), (119275520, true), (121896960, true), (123207680, true), (124518400, true), (125337600, true), (126156800, true), (126976000, true), (127795200, true), (128040960, true), (128286720, true), (128778240, true)] 128778240 = true := by decide
private theorem h549_c3 : checkCells p549 128778240 [(129269760, true), (129761280, true), (130154496, true), (130547712, true), (130744320, true), (130940928, true), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_549 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3407872 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((5111808 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((1703936 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((3407872 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((3080192 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((6160384 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h549_hdr h549_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h549_hdr h549_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h549_hdr h549_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h549_hdr h549_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h549_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (hc3))))

private def p567 : LeafParams :=
  ⟨240123904, 3407872, 6815744, 6815744, 10223616, 3080192, 6160384, 394648, 442888, 9526, [(112721920, 119275520, 489379), (119275520, 124518400, 1427430), (124518400, 127795200, 1427430), (127795200, 129761280, 1427430), (129761280, 130547712, 1427430), (130547712, 130940928, 1427430), (130940928, 131072000, 1427430)]⟩
private theorem h567_hdr : checkLeafHeader p567 = true := by decide
private theorem h567_c0 : checkCells p567 (-131072000) [((-114262016), true), ((-97452032), true), ((-63832064), false), (3407872, false), (6815744, false), (59768832, false), (86245376, false), (99483648, false), (106102784, false), (112721920, false), (112926720, false), (113029120, false)] 113029120 = true := by decide
private theorem h567_c1 : checkCells p567 113029120 [(113131520, true), (113541120, true), (114360320, false), (115998720, false), (119275520, false), (124518400, false), (127795200, false), (129761280, false), (130547712, false), (130940928, false), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_567 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3407872 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((6815744 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((6815744 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((10223616 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((3080192 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((6160384 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h567_hdr h567_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h567_hdr h567_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h567_hdr hbR (intervalNeg_trans hc0 (hc1))

private def p580 : LeafParams :=
  ⟨240123904, 8519680, 10223616, 1703936, 3407872, 0, 3080192, 401921, 476684, 63700, [(91750400, 104857600, 33745), (104857600, 112721920, 168975), (112721920, 119275520, 253051), (119275520, 124518400, 327942), (124518400, 127795200, 368246), (127795200, 129761280, 368246), (129761280, 130547712, 368246), (130547712, 130940928, 368246), (130940928, 131072000, 368246)]⟩
private theorem h580_hdr : checkLeafHeader p580 = true := by decide
private theorem h580_c0 : checkCells p580 (-131072000) [((-113623040), true), ((-96174080), true), ((-61276160), false), ((-26378240), false), (8519680, false), (10223616, false), (50987008, false), (71368704, false), (91750400, false), (98304000, false), (101580800, false), (104857600, true)] 104857600 = true := by decide
private theorem h580_c1 : checkCells p580 104857600 [(108789760, true), (110755840, true), (112721920, true), (115998720, true), (117637120, true), (119275520, true), (120586240, true), (121896960, true), (123207680, true), (123863040, true), (124518400, true), (124928000, true)] 124928000 = true := by decide
private theorem h580_c2 : checkCells p580 124928000 [(125337600, true), (126156800, true), (126976000, true), (127795200, true), (128286720, true), (128778240, true), (129269760, true), (129761280, true), (130154496, true), (130547712, true), (130940928, true), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_580 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((8519680 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((10223616 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((1703936 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((3407872 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((3080192 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h580_hdr h580_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h580_hdr h580_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h580_hdr h580_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h580_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (hc2)))

private def p615 : LeafParams :=
  ⟨240123904, 20447232, 27262976, 81788928, 88604672, 0, 6160384, 152510, 847490, 0, []⟩
private theorem h615_hdr : checkLeafHeader p615 = true := by decide
private theorem h615_c0 : checkCells p615 (-131072000) [((-55312384), false), (20447232, false), (27262976, false), (79167488, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_615 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((20447232 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((27262976 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((81788928 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((88604672 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((6160384 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h615_hdr h615_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h615_hdr hbR (hc0)

private def p621 : LeafParams :=
  ⟨240123904, 54525952, 81788928, 0, 27262976, 0, 6160384, 506656, 394043, 24121, [(112721920, 119275520, 537003), (119275520, 124518400, 537003), (124518400, 127795200, 537003), (127795200, 129761280, 537003), (129761280, 130547712, 537003), (130547712, 130940928, 537003), (130940928, 131072000, 537003)]⟩
private theorem h621_hdr : checkLeafHeader p621 = true := by decide
private theorem h621_c0 : checkCells p621 (-131072000) [(54525952, true), (81788928, false), (112721920, false), (119275520, false), (124518400, false), (127795200, false), (129761280, true), (130547712, true), (130940928, true), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_621 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((54525952 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((81788928 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((27262976 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((6160384 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h621_hdr h621_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h621_hdr hbR (hc0)

end Erdos1038.Stage2Cert13
