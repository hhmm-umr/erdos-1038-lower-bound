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
# Stage 2 Pure-Kernel Leaf Certificates — Shard 16

Verifies 27 Stage-2 leaves (1398 adaptive `t`-cells) using pure-kernel `by decide`.
-/

@[expose] public section

open scoped Real
open Polynomial Erdos1038.Canonical Erdos1038.CellEval

namespace Erdos1038.Stage2Cert16

private def p19 : LeafParams :=
  ⟨240123904, 851968, 1277952, 851968, 1703936, 0, 770048, 212978, 734710, 739, [(119275520, 124518400, 127502), (124518400, 127795200, 127502), (127795200, 129761280, 701052), (129761280, 130547712, 3276963), (130547712, 130940928, 3276963), (130940928, 131072000, 3276963)]⟩
private theorem h19_hdr : checkLeafHeader p19 = true := by decide
private theorem h19_c0 : checkCells p19 (-131072000) [((-126949376), true), ((-122826752), false), ((-114581504), false), ((-98091008), false), ((-65110016), false), (851968, false), (1277952, false), (60276736, false), (89776128, false), (104525824, false), (111900672, false), (115588096, false)] 115588096 = true := by decide
private theorem h19_c1 : checkCells p19 115588096 [(117431808, false), (118353664, false), (119275520, true), (120586240, false), (121896960, true), (123207680, true), (123863040, true), (124518400, true), (125337600, false), (126156800, false), (126976000, false), (127795200, false)] 127795200 = true := by decide
private theorem h19_c2 : checkCells p19 127795200 [(128778240, false), (128901120, false), (128962560, false), (128977920, false), (128993280, true), (129024000, true), (129269760, false), (129761280, false), (130547712, false), (130940928, false), (131006464, false), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_19 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((851968 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((1277952 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((851968 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((1703936 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((770048 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h19_hdr h19_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h19_hdr h19_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h19_hdr h19_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h19_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (hc2)))

private def p22 : LeafParams :=
  ⟨240123904, 1277952, 1703936, 1277952, 1703936, 0, 770048, 279191, 647040, 0, [(112721920, 119275520, 167167), (119275520, 124518400, 214141), (124518400, 127795200, 214141), (127795200, 129761280, 824133), (129761280, 130547712, 3912980), (130547712, 130940928, 3912980), (130940928, 131072000, 3912980)]⟩
private theorem h22_hdr : checkLeafHeader p22 = true := by decide
private theorem h22_c0 : checkCells p22 (-131072000) [((-122800128), true), ((-114528256), false), ((-97984512), false), ((-64897024), false), (1277952, false), (1703936, false), (57212928, false), (84967424, false), (98844672, false), (105783296, false), (109252608, false), (110987264, false)] 110987264 = true := by decide
private theorem h22_c1 : checkCells p22 110987264 [(112721920, true), (115998720, false), (117637120, false), (118456320, false), (119275520, true), (119930880, true), (120586240, false), (121896960, true), (123207680, true), (124518400, true), (126156800, true), (126976000, false)] 126976000 = true := by decide
private theorem h22_c2 : checkCells p22 126976000 [(127795200, false), (128778240, false), (128901120, false), (128962560, false), (129024000, true), (129269760, false), (129761280, false), (130547712, false), (130940928, false), (131006464, false), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_22 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((1277952 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((1703936 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((1277952 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((1703936 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((770048 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h22_hdr h22_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h22_hdr h22_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h22_hdr h22_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h22_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (hc2)))

private def p37 : LeafParams :=
  ⟨240123904, 0, 851968, 2555904, 3407872, 0, 1540096, 242219, 689610, 0, [(124518400, 127795200, 450337), (127795200, 129761280, 2276514), (129761280, 130547712, 2276514), (130547712, 130940928, 2276514), (130940928, 131072000, 2276514)]⟩
private theorem h37_hdr : checkLeafHeader p37 = true := by decide
private theorem h37_c0 : checkCells p37 (-131072000) [((-122880000), true), ((-114688000), false), ((-98304000), false), ((-65536000), false), (0, false), (851968, false), (62685184, false), (93601792, false), (109060096, false), (112924672, false), (116789248, false), (120653824, false)] 120653824 = true := by decide
private theorem h37_c1 : checkCells p37 120653824 [(122586112, false), (123552256, true), (124518400, false), (126156800, false), (126208000, false), (126259200, true), (126361600, false), (126566400, false), (126976000, false), (127795200, false), (129761280, false), (130547712, false)] 130547712 = true := by decide
private theorem h37_c2 : checkCells p37 130547712 [(130940928, false), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_37 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((851968 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((2555904 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((3407872 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((1540096 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h37_hdr h37_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h37_hdr h37_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h37_hdr h37_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h37_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (hc2)))

private def p44 : LeafParams :=
  ⟨240123904, 851968, 1703936, 1703936, 2555904, 1540096, 2310144, 286040, 630090, 46752, [(112721920, 119275520, 161183), (119275520, 124518400, 273274), (124518400, 127795200, 362555), (127795200, 129761280, 362555), (129761280, 130547712, 362555), (130547712, 130940928, 362555), (130940928, 131072000, 362555)]⟩
private theorem h44_hdr : checkLeafHeader p44 = true := by decide
private theorem h44_c0 : checkCells p44 (-131072000) [((-126949376), true), ((-122826752), false), ((-114581504), false), ((-98091008), false), ((-65110016), false), (851968, false), (1703936, false), (57212928, false), (84967424, false), (98844672, false), (105783296, false), (109252608, false)] 109252608 = true := by decide
private theorem h44_c1 : checkCells p44 109252608 [(110987264, true), (112721920, true), (115998720, false), (117637120, true), (118456320, true), (119275520, true), (120586240, true), (121896960, false), (123207680, true), (123863040, true), (124518400, true), (125337600, true)] 125337600 = true := by decide
private theorem h44_c2 : checkCells p44 125337600 [(126156800, false), (126976000, true), (127385600, true), (127795200, true), (128040960, true), (128286720, true), (128778240, true), (129024000, true), (129269760, true), (129515520, true), (129761280, true), (129957888, true)] 129957888 = true := by decide
private theorem h44_c3 : checkCells p44 129957888 [(130154496, true), (130351104, true), (130547712, true), (130744320, true), (130940928, false), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_44 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((851968 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((1703936 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((1703936 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((2555904 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((1540096 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((2310144 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h44_hdr h44_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h44_hdr h44_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h44_hdr h44_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h44_hdr h44_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h44_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (hc3))))

private def p45 : LeafParams :=
  ⟨240123904, 851968, 1703936, 1703936, 2555904, 2310144, 3080192, 287755, 626220, 47481, [(112721920, 119275520, 171331), (119275520, 124518400, 285788), (124518400, 127795200, 370917), (127795200, 129761280, 370917), (129761280, 130547712, 370917), (130547712, 130940928, 370917), (130940928, 131072000, 370917)]⟩
private theorem h45_hdr : checkLeafHeader p45 = true := by decide
private theorem h45_c0 : checkCells p45 (-131072000) [((-122826752), true), ((-114581504), false), ((-98091008), false), ((-65110016), false), (851968, false), (1703936, false), (57212928, false), (84967424, false), (98844672, false), (105783296, false), (109252608, false), (112721920, true)] 112721920 = true := by decide
private theorem h45_c1 : checkCells p45 112721920 [(115998720, false), (117637120, true), (119275520, true), (120586240, false), (121896960, true), (123207680, true), (124518400, true), (125337600, false), (126156800, false), (126976000, false), (127795200, true), (128286720, false)] 128286720 = true := by decide
private theorem h45_c2 : checkCells p45 128286720 [(128778240, false), (129761280, true), (130154496, false), (130547712, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_45 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((851968 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((1703936 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((1703936 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((2555904 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((2310144 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((3080192 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h45_hdr h45_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h45_hdr h45_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h45_hdr h45_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h45_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (hc2)))

private def p95 : LeafParams :=
  ⟨240123904, 2129920, 2555904, 1064960, 1277952, 385024, 770048, 284379, 641755, 907, [(112721920, 119275520, 167945), (119275520, 124518400, 216869), (124518400, 127795200, 216869), (127795200, 129761280, 819781), (129761280, 130547712, 3816862), (130547712, 130940928, 3816862), (130940928, 131072000, 3816862)]⟩
private theorem h95_hdr : checkLeafHeader p95 = true := by decide
private theorem h95_c0 : checkCells p95 (-131072000) [((-126909440), true), ((-122746880), false), ((-114421760), false), ((-97771520), false), ((-64471040), false), (2129920, false), (2555904, false), (57638912, false), (85180416, false), (98951168, false), (105836544, false), (109279232, false)] 109279232 = true := by decide
private theorem h95_c1 : checkCells p95 109279232 [(111000576, false), (112721920, true), (115998720, false), (117637120, false), (118456320, false), (118865920, false), (119275520, true), (119930880, true), (120586240, false), (121896960, true), (123207680, true), (123863040, false)] 123863040 = true := by decide
private theorem h95_c2 : checkCells p95 123863040 [(124518400, false), (125337600, false), (126156800, false), (126976000, false), (127795200, false), (128778240, false), (128901120, false), (128962560, false), (128977920, false), (128993280, true), (129024000, false), (129269760, false)] 129269760 = true := by decide
private theorem h95_c3 : checkCells p95 129269760 [(129761280, false), (130547712, false), (130940928, false), (131006464, false), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_95 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((2129920 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((2555904 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((1064960 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((1277952 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((385024 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((770048 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h95_hdr h95_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h95_hdr h95_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h95_hdr h95_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h95_hdr h95_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h95_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (hc3))))

private def p136 : LeafParams :=
  ⟨240123904, 2981888, 3008512, 0, 106496, 0, 96256, 304838, 619918, 11471, [(104857600, 112721920, 57335), (112721920, 119275520, 201650), (119275520, 124518400, 338846), (124518400, 127795200, 493601), (127795200, 129761280, 776921), (129761280, 130547712, 1181826), (130547712, 130940928, 1402881), (130940928, 131072000, 1402881)]⟩
private theorem h136_hdr : checkLeafHeader p136 = true := by decide
private theorem h136_c0 : checkCells p136 (-131072000) [((-128977408), false), ((-126882816), false), ((-122693632), false), ((-114315264), false), ((-97558528), false), ((-64045056), false), (2981888, false), (3008512, false), (53933056, false), (79395328, false), (92126464, false), (104857600, false)] 104857600 = true := by decide
private theorem h136_c1 : checkCells p136 104857600 [(108789760, false), (110755840, false), (111247360, false), (111493120, true), (111738880, true), (111984640, true), (112230400, true), (112476160, true), (112721920, true), (114360320, false), (115998720, false), (116817920, false)] 116817920 = true := by decide
private theorem h136_c2 : checkCells p136 116817920 [(117637120, true), (118046720, true), (118456320, true), (118865920, true), (119070720, false), (119275520, false), (119930880, false), (120586240, false), (121896960, false), (122552320, false), (123207680, true), (123535360, true)] 123535360 = true := by decide
private theorem h136_c3 : checkCells p136 123535360 [(123863040, true), (124190720, true), (124354560, false), (124518400, true), (124928000, true), (125337600, false), (126156800, false), (126566400, false), (126976000, true), (127180800, true), (127385600, true), (127590400, true)] 127590400 = true := by decide
private theorem h136_c4 : checkCells p136 127590400 [(127692800, false), (127795200, false), (128040960, false), (128286720, false), (128778240, false), (129269760, false), (129515520, false), (129638400, false), (129699840, true), (129761280, true), (129859584, false), (129957888, false)] 129957888 = true := by decide
private theorem h136_c5 : checkCells p136 129957888 [(130154496, false), (130351104, false), (130449408, false), (130498560, true), (130523136, true), (130547712, true), (130572288, true), (130596864, false), (130646016, false), (130695168, false), (130744320, false), (130793472, false)] 130793472 = true := by decide
private theorem h136_c6 : checkCells p136 130793472 [(130842624, false), (130891776, false), (130940928, false), (131006464, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_136 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((2981888 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3008512 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((106496 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((96256 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h136_hdr h136_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h136_hdr h136_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h136_hdr h136_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h136_hdr h136_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h136_hdr h136_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h136_hdr h136_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc6 := checkCells_cons_sound h136_hdr h136_c6 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h136_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (intervalNeg_trans hc5 (hc6)))))))

private def p171 : LeafParams :=
  ⟨240123904, 3115008, 3141632, 106496, 212992, 0, 96256, 344134, 565779, 149, [(104857600, 112721920, 155692), (112721920, 119275520, 260135), (119275520, 124518400, 378501), (124518400, 127795200, 551255), (127795200, 129761280, 798614), (129761280, 130547712, 799166), (130547712, 130940928, 3258785), (130940928, 131072000, 12116857)]⟩
private theorem h171_hdr : checkLeafHeader p171 = true := by decide
private theorem h171_c0 : checkCells p171 (-131072000) [((-126878656), false), ((-122685312), false), ((-114298624), false), ((-97525248), false), ((-63978496), false), (3115008, false), (3141632, false), (53999616, false), (79428608, false), (92143104, false), (98500352, false), (101678976, false)] 101678976 = true := by decide
private theorem h171_c1 : checkCells p171 101678976 [(102473632, false), (103268288, false), (103665616, false), (104062944, false), (104460272, false), (104857600, false), (108789760, false), (110755840, false), (111738880, false), (112230400, false), (112721920, false), (114360320, true)] 114360320 = true := by decide
private theorem h171_c2 : checkCells p171 114360320 [(115998720, false), (116817920, false), (117637120, false), (118456320, false), (118865920, false), (119275520, false), (119930880, false), (120586240, false), (121896960, false), (122552320, false), (122880000, false), (123207680, false)] 123207680 = true := by decide
private theorem h171_c3 : checkCells p171 123207680 [(123371520, true), (123535360, true), (123699200, true), (123863040, true), (124026880, true), (124190720, true), (124354560, false), (124518400, false), (124928000, false), (125337600, false), (126156800, false), (126566400, false)] 126566400 = true := by decide
private theorem h171_c4 : checkCells p171 126566400 [(126976000, false), (127385600, false), (127590400, false), (127692800, false), (127795200, false), (128040960, false), (128286720, false), (128778240, false), (129269760, true), (129515520, false), (129638400, false), (129761280, true)] 129761280 = true := by decide
private theorem h171_c5 : checkCells p171 129761280 [(129859584, false), (129957888, false), (130154496, false), (130351104, false), (130547712, true), (130744320, false), (130940928, false), (131006464, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_171 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3115008 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3141632 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((106496 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((212992 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((96256 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h171_hdr h171_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h171_hdr h171_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h171_hdr h171_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h171_hdr h171_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h171_hdr h171_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h171_hdr h171_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h171_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p185 : LeafParams :=
  ⟨240123904, 3261440, 3274752, 0, 106496, 48128, 96256, 344372, 565816, 12314, [(104857600, 112721920, 155202), (112721920, 119275520, 256055), (119275520, 124518400, 386440), (124518400, 127795200, 544180), (127795200, 129761280, 842653), (129761280, 130547712, 1274119), (130547712, 130940928, 1509447), (130940928, 131072000, 1509447)]⟩
private theorem h185_hdr : checkLeafHeader p185 = true := by decide
private theorem h185_c0 : checkCells p185 (-131072000) [((-126874080), false), ((-122676160), false), ((-114280320), false), ((-97488640), false), ((-63905280), false), (3261440, false), (3274752, false), (54066176, false), (79461888, false), (92159744, false), (98508672, false), (101683136, false)] 101683136 = true := by decide
private theorem h185_c1 : checkCells p185 101683136 [(103270368, false), (104063984, false), (104460792, false), (104857600, false), (108789760, false), (110755840, true), (111738880, true), (112230400, false), (112721920, false), (113541120, false), (114360320, false), (115998720, false)] 115998720 = true := by decide
private theorem h185_c2 : checkCells p185 115998720 [(116817920, false), (117637120, false), (118456320, true), (118865920, false), (119275520, false), (119930880, false), (120586240, false), (121896960, false), (122552320, false), (123207680, false), (123863040, true), (124190720, false)] 124190720 = true := by decide
private theorem h185_c3 : checkCells p185 124190720 [(124354560, false), (124518400, false), (124928000, false), (125337600, false), (126156800, false), (126566400, false), (126976000, false), (127385600, true), (127590400, false), (127692800, false), (127795200, false), (128286720, true)] 128286720 = true := by decide
private theorem h185_c4 : checkCells p185 128286720 [(128778240, false), (129269760, false), (129515520, false), (129638400, false), (129699840, false), (129761280, false), (129957888, false), (130154496, false), (130351104, false), (130449408, false), (130498560, false), (130547712, true)] 130547712 = true := by decide
private theorem h185_c5 : checkCells p185 130547712 [(130596864, false), (130646016, false), (130744320, false), (130842624, false), (130940928, false), (131006464, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_185 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3261440 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3274752 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((106496 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((48128 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((96256 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h185_hdr h185_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h185_hdr h185_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h185_hdr h185_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h185_hdr h185_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h185_hdr h185_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h185_hdr h185_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h185_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p191 : LeafParams :=
  ⟨240123904, 3301376, 3314688, 0, 106496, 0, 48128, 344275, 566355, 50, [(104857600, 112721920, 155529), (112721920, 119275520, 258773), (119275520, 124518400, 386219), (124518400, 127795200, 565780), (127795200, 129761280, 822626), (129761280, 130547712, 1329281), (130547712, 130940928, 1499619), (130940928, 131072000, 12643254)]⟩
private theorem h191_hdr : checkLeafHeader p191 = true := by decide
private theorem h191_c0 : checkCells p191 (-131072000) [((-126872832), false), ((-122673664), false), ((-114275328), false), ((-97478656), false), ((-63885312), false), (3301376, false), (3314688, false), (54086144, false), (79471872, false), (92164736, false), (98511168, false), (101684384, false)] 101684384 = true := by decide
private theorem h191_c1 : checkCells p191 101684384 [(103270992, false), (104064296, false), (104857600, true), (108789760, false), (110755840, false), (111738880, false), (112230400, false), (112721920, false), (114360320, false), (115998720, false), (116817920, false), (117637120, false)] 117637120 = true := by decide
private theorem h191_c2 : checkCells p191 117637120 [(118456320, false), (118865920, false), (119275520, false), (119930880, false), (120586240, false), (121896960, false), (122552320, false), (123207680, false), (123863040, false), (124190720, false), (124518400, false), (124928000, false)] 124928000 = true := by decide
private theorem h191_c3 : checkCells p191 124928000 [(125337600, false), (126156800, false), (126566400, false), (126976000, false), (127385600, false), (127590400, false), (127795200, true), (128040960, false), (128286720, false), (128778240, false), (129024000, false), (129269760, false)] 129269760 = true := by decide
private theorem h191_c4 : checkCells p191 129269760 [(129392640, false), (129515520, false), (129638400, false), (129699840, false), (129761280, false), (129957888, false), (130154496, false), (130351104, false), (130547712, false), (130744320, false), (130842624, false), (130891776, false)] 130891776 = true := by decide
private theorem h191_c5 : checkCells p191 130891776 [(130916352, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_191 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3301376 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3314688 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((106496 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((48128 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h191_hdr h191_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h191_hdr h191_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h191_hdr h191_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h191_hdr h191_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h191_hdr h191_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h191_hdr h191_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h191_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p221 : LeafParams :=
  ⟨240123904, 3194880, 3407872, 212992, 425984, 192512, 385024, 345532, 562416, 20788, [(104857600, 112721920, 152125), (112721920, 119275520, 250755), (119275520, 124518400, 370702), (124518400, 127795200, 526240), (127795200, 129761280, 781340), (129761280, 130547712, 989481), (130547712, 130940928, 989481), (130940928, 131072000, 989481)]⟩
private theorem h221_hdr : checkLeafHeader p221 = true := by decide
private theorem h221_c0 : checkCells p221 (-131072000) [((-128974080), true), ((-126876160), false), ((-122680320), false), ((-114288640), false), ((-97505280), false), ((-63938560), false), (3194880, false), (3407872, false), (54132736, false), (79495168, false), (92176384, false), (98516992, false)] 98516992 = true := by decide
private theorem h221_c1 : checkCells p221 98516992 [(101687296, false), (103272448, false), (104065024, false), (104461312, false), (104659456, true), (104857600, true), (108789760, true), (110755840, true), (111738880, true), (112230400, true), (112291840, false), (112353280, true)] 112353280 = true := by decide
private theorem h221_c2 : checkCells p221 112353280 [(112476160, true), (112721920, true), (113541120, true), (114360320, false), (115998720, false), (116817920, false), (117637120, true), (118456320, true), (118865920, true), (118968320, true), (119070720, true), (119275520, true)] 119275520 = true := by decide
private theorem h221_c3 : checkCells p221 119275520 [(119930880, true), (120586240, false), (121896960, false), (123207680, true), (123863040, false), (124026880, false), (124108800, false), (124190720, true), (124354560, true), (124518400, true), (124928000, true), (125337600, false)] 125337600 = true := by decide
private theorem h221_c4 : checkCells p221 125337600 [(126156800, false), (126976000, false), (127385600, false), (127436800, true), (127488000, true), (127590400, true), (127795200, true), (128286720, true), (128778240, false), (129269760, false), (129392640, true), (129515520, true)] 129515520 = true := by decide
private theorem h221_c5 : checkCells p221 129515520 [(129546240, true), (129576960, true), (129607680, true), (129638400, true), (129669120, true), (129699840, true), (129730560, true), (129761280, true), (129810432, true), (129859584, false), (129957888, false), (130154496, true)] 130154496 = true := by decide
private theorem h221_c6 : checkCells p221 130154496 [(130351104, true), (130449408, true), (130498560, true), (130523136, true), (130547712, true), (130560000, true), (130572288, true), (130596864, true), (130621440, true), (130633728, true), (130646016, true), (130658304, true)] 130658304 = true := by decide
private theorem h221_c7 : checkCells p221 130658304 [(130670592, true), (130682880, true), (130695168, true), (130707456, true), (130719744, true), (130732032, true), (130744320, true), (130768896, true), (130793472, true), (130842624, false), (130891776, false), (130940928, false)] 130940928 = true := by decide
private theorem h221_c8 : checkCells p221 130940928 [(131006464, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_221 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3194880 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3407872 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((212992 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((425984 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((192512 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((385024 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h221_hdr h221_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h221_hdr h221_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h221_hdr h221_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h221_hdr h221_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h221_hdr h221_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h221_hdr h221_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc6 := checkCells_cons_sound h221_hdr h221_c6 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc7 := checkCells_cons_sound h221_hdr h221_c7 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc8 := checkCells_cons_sound h221_hdr h221_c8 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h221_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (intervalNeg_trans hc5 (intervalNeg_trans hc6 (intervalNeg_trans hc7 (hc8)))))))))

private def p235 : LeafParams :=
  ⟨240123904, 2768896, 2981888, 425984, 638976, 0, 192512, 342741, 566357, 0, [(104857600, 112721920, 154230), (112721920, 119275520, 258487), (119275520, 124518400, 366386), (124518400, 127795200, 560208), (127795200, 129761280, 607537), (129761280, 130547712, 838521), (130547712, 130940928, 6479920), (130940928, 131072000, 6479920)]⟩
private theorem h235_hdr : checkLeafHeader p235 = true := by decide
private theorem h235_c0 : checkCells p235 (-131072000) [((-122706944), true), ((-114341888), false), ((-97611776), false), ((-64151552), false), (2768896, false), (2981888, false), (53919744, false), (79388672, false), (92123136, false), (98490368, false), (101673984, false), (103265792, false)] 103265792 = true := by decide
private theorem h235_c1 : checkCells p235 103265792 [(104061696, false), (104459648, false), (104857600, false), (108789760, false), (110755840, false), (111738880, false), (112230400, false), (112721920, false), (114360320, false), (115998720, false), (117637120, false), (118456320, false)] 118456320 = true := by decide
private theorem h235_c2 : checkCells p235 118456320 [(118865920, false), (119275520, false), (119930880, false), (120586240, false), (121896960, false), (122552320, false), (123207680, false), (123863040, false), (124190720, false), (124518400, true), (125337600, true), (126156800, false)] 126156800 = true := by decide
private theorem h235_c3 : checkCells p235 126156800 [(126976000, false), (127385600, false), (127590400, false), (127795200, false), (128040960, true), (128286720, false), (128778240, false), (129269760, false), (129761280, false), (130154496, false), (130351104, false), (130449408, true)] 130449408 = true := by decide
private theorem h235_c4 : checkCells p235 130449408 [(130547712, false), (130940928, false), (131006464, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_235 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((2768896 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((2981888 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((425984 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((638976 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((192512 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h235_hdr h235_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h235_hdr h235_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h235_hdr h235_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h235_hdr h235_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h235_hdr h235_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h235_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (hc4)))))

private def p239 : LeafParams :=
  ⟨240123904, 2768896, 2981888, 425984, 638976, 385024, 770048, 344217, 561771, 25262, [(104857600, 112721920, 149985), (112721920, 119275520, 247968), (119275520, 124518400, 362318), (124518400, 127795200, 525929), (127795200, 129761280, 744103), (129761280, 130547712, 854935), (130547712, 130940928, 854935), (130940928, 131072000, 854935)]⟩
private theorem h239_hdr : checkLeafHeader p239 = true := by decide
private theorem h239_c0 : checkCells p239 (-131072000) [((-128980736), true), ((-126889472), false), ((-122706944), false), ((-114341888), false), ((-97611776), false), ((-64151552), false), (2768896, false), (2981888, false), (53919744, false), (79388672, false), (92123136, false), (98490368, false)] 98490368 = true := by decide
private theorem h239_c1 : checkCells p239 98490368 [(101673984, false), (103265792, false), (104061696, false), (104459648, true), (104857600, true), (108789760, true), (110755840, false), (111738880, false), (111861760, false), (111984640, true), (112230400, true), (112721920, true)] 112721920 = true := by decide
private theorem h239_c2 : checkCells p239 112721920 [(113541120, true), (114360320, false), (115998720, false), (117637120, false), (118456320, false), (118661120, true), (118865920, true), (119275520, true), (119930880, true), (120586240, false), (121896960, false), (123207680, false)] 123207680 = true := by decide
private theorem h239_c3 : checkCells p239 123207680 [(123535360, false), (123699200, false), (123863040, true), (124190720, true), (124518400, true), (125337600, true), (126156800, false), (126976000, false), (127180800, true), (127385600, true), (127590400, true), (127795200, true)] 127795200 = true := by decide
private theorem h239_c4 : checkCells p239 127795200 [(128286720, true), (128778240, false), (129024000, true), (129269760, true), (129392640, true), (129515520, true), (129576960, true), (129607680, true), (129638400, true), (129669120, true), (129699840, true), (129730560, true)] 129730560 = true := by decide
private theorem h239_c5 : checkCells p239 129730560 [(129761280, true), (129785856, true), (129810432, true), (129859584, true), (129957888, true), (130056192, true), (130154496, true), (130252800, true), (130301952, true), (130351104, true), (130400256, true), (130449408, true)] 130449408 = true := by decide
private theorem h239_c6 : checkCells p239 130449408 [(130473984, true), (130498560, true), (130523136, true), (130547712, true), (130560000, true), (130572288, true), (130596864, true), (130621440, true), (130646016, true), (130695168, true), (130744320, true), (130793472, true)] 130793472 = true := by decide
private theorem h239_c7 : checkCells p239 130793472 [(130842624, true), (130891776, true), (130940928, false), (130973696, false), (131006464, false), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_239 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((2768896 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((2981888 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((425984 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((638976 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((385024 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((770048 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h239_hdr h239_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h239_hdr h239_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h239_hdr h239_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h239_hdr h239_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h239_hdr h239_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h239_hdr h239_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc6 := checkCells_cons_sound h239_hdr h239_c6 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc7 := checkCells_cons_sound h239_hdr h239_c7 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h239_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (intervalNeg_trans hc5 (intervalNeg_trans hc6 (hc7))))))))

private def p282 : LeafParams :=
  ⟨240123904, 2129920, 2555904, 851968, 1703936, 1540096, 2310144, 326980, 578093, 41702, [(104857600, 112721920, 91511), (112721920, 119275520, 216969), (119275520, 124518400, 336425), (124518400, 127795200, 456300), (127795200, 129761280, 480872), (129761280, 130547712, 480872), (130547712, 130940928, 480872), (130940928, 131072000, 480872)]⟩
private theorem h282_hdr : checkLeafHeader p282 = true := by decide
private theorem h282_c0 : checkCells p282 (-131072000) [((-126909440), true), ((-122746880), false), ((-114421760), false), ((-97771520), false), ((-64471040), false), (2129920, false), (2555904, false), (53706752, false), (79282176, false), (92069888, false), (104857600, true), (108789760, false)] 108789760 = true := by decide
private theorem h282_c1 : checkCells p282 108789760 [(109772800, false), (110264320, false), (110755840, true), (111247360, true), (111738880, true), (112230400, true), (112721920, true), (115998720, true), (116817920, false), (117227520, true), (117637120, true), (118456320, true)] 118456320 = true := by decide
private theorem h282_c2 : checkCells p282 118456320 [(119275520, true), (120586240, true), (121896960, false), (122224640, true), (122552320, true), (122880000, true), (123207680, true), (123535360, true), (123863040, true), (124190720, true), (124518400, true), (125337600, true)] 125337600 = true := by decide
private theorem h282_c3 : checkCells p282 125337600 [(126156800, true), (126976000, true), (127385600, true), (127590400, true), (127795200, true), (128040960, true), (128286720, true), (128532480, true), (128778240, true), (128901120, true), (129024000, true), (129146880, true)] 129146880 = true := by decide
private theorem h282_c4 : checkCells p282 129146880 [(129208320, true), (129269760, true), (129331200, true), (129392640, true), (129454080, true), (129515520, true), (129576960, true), (129638400, true), (129669120, true), (129699840, true), (129730560, true), (129761280, true)] 129761280 = true := by decide
private theorem h282_c5 : checkCells p282 129761280 [(129785856, true), (129810432, true), (129859584, true), (129908736, true), (129957888, true), (130056192, true), (130154496, true), (130252800, true), (130351104, true), (130449408, true), (130547712, true), (130646016, true)] 130646016 = true := by decide
private theorem h282_c6 : checkCells p282 130646016 [(130744320, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_282 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((2129920 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((2555904 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((851968 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((1703936 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((1540096 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((2310144 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h282_hdr h282_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h282_hdr h282_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h282_hdr h282_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h282_hdr h282_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h282_hdr h282_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h282_hdr h282_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc6 := checkCells_cons_sound h282_hdr h282_c6 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h282_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (intervalNeg_trans hc5 (hc6)))))))

private def p360 : LeafParams :=
  ⟨240123904, 3514368, 3620864, 106496, 212992, 192512, 385024, 346789, 561870, 14946, [(104857600, 112721920, 154121), (112721920, 119275520, 253383), (119275520, 124518400, 378422), (124518400, 127795200, 536521), (127795200, 129761280, 844983), (129761280, 130547712, 1237890), (130547712, 130940928, 1456599), (130940928, 131072000, 1456599)]⟩
private theorem h360_hdr : checkLeafHeader p360 = true := by decide
private theorem h360_c0 : checkCells p360 (-131072000) [((-126866176), true), ((-122660352), false), ((-114248704), false), ((-97425408), false), ((-63778816), false), (3514368, false), (3620864, false), (54239232, false), (79548416, false), (92203008, false), (98530304, false), (101693952, false)] 101693952 = true := by decide
private theorem h360_c1 : checkCells p360 101693952 [(103275776, false), (104066688, false), (104462144, false), (104857600, true), (108789760, false), (110755840, false), (111738880, false), (112230400, false), (112721920, true), (113541120, false), (114360320, false), (115998720, false)] 115998720 = true := by decide
private theorem h360_c2 : checkCells p360 115998720 [(117637120, true), (118456320, false), (118865920, false), (119275520, true), (119930880, false), (120586240, false), (121896960, false), (123207680, false), (123863040, false), (124190720, true), (124518400, true), (124928000, false)] 124928000 = true := by decide
private theorem h360_c3 : checkCells p360 124928000 [(125337600, false), (126156800, false), (126976000, false), (127385600, false), (127590400, true), (127795200, false), (128286720, false), (128778240, false), (129269760, false), (129515520, true), (129638400, false), (129761280, false)] 129761280 = true := by decide
private theorem h360_c4 : checkCells p360 129761280 [(129957888, false), (130154496, false), (130351104, true), (130449408, true), (130498560, true), (130547712, true), (130596864, true), (130646016, false), (130744320, false), (130842624, false), (130891776, false), (130940928, false)] 130940928 = true := by decide
private theorem h360_c5 : checkCells p360 130940928 [(130973696, false), (131006464, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_360 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3514368 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3620864 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((106496 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((212992 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((192512 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((385024 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h360_hdr h360_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h360_hdr h360_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h360_hdr h360_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h360_hdr h360_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h360_hdr h360_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h360_hdr h360_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h360_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p371 : LeafParams :=
  ⟨240123904, 3620864, 3833856, 212992, 425984, 192512, 385024, 347845, 560014, 20809, [(104857600, 112721920, 152299), (112721920, 119275520, 251080), (119275520, 124518400, 371011), (124518400, 127795200, 527455), (127795200, 129761280, 779764), (129761280, 130547712, 991618), (130547712, 130940928, 991618), (130940928, 131072000, 991618)]⟩
private theorem h371_hdr : checkLeafHeader p371 = true := by decide
private theorem h371_c0 : checkCells p371 (-131072000) [((-126862848), true), ((-122653696), false), ((-114235392), false), ((-97398784), false), ((-63725568), false), (3620864, false), (3833856, false), (54345728, false), (79601664, false), (92229632, false), (98543616, false), (101700608, false)] 101700608 = true := by decide
private theorem h371_c1 : checkCells p371 101700608 [(103279104, false), (104068352, false), (104462976, false), (104857600, true), (108789760, false), (110755840, true), (111738880, true), (112230400, false), (112476160, true), (112721920, true), (113541120, true), (114360320, false)] 114360320 = true := by decide
private theorem h371_c2 : checkCells p371 114360320 [(115998720, false), (117637120, true), (118456320, true), (118865920, false), (119070720, true), (119275520, true), (119930880, true), (120586240, false), (121896960, false), (123207680, true), (123863040, false), (124026880, false)] 124026880 = true := by decide
private theorem h371_c3 : checkCells p371 124026880 [(124190720, true), (124354560, true), (124518400, true), (124928000, false), (125337600, false), (126156800, false), (126976000, false), (127385600, false), (127590400, true), (127795200, true), (128286720, true), (128778240, false)] 128778240 = true := by decide
private theorem h371_c4 : checkCells p371 128778240 [(129269760, false), (129392640, true), (129515520, true), (129638400, true), (129699840, true), (129761280, true), (129859584, true), (129957888, false), (130154496, false), (130351104, true), (130449408, true), (130498560, true)] 130498560 = true := by decide
private theorem h371_c5 : checkCells p371 130498560 [(130547712, true), (130572288, true), (130596864, true), (130646016, true), (130695168, true), (130744320, false), (130793472, false), (130842624, false), (130940928, false), (131006464, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_371 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3620864 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3833856 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((212992 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((425984 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((192512 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((385024 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h371_hdr h371_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h371_hdr h371_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h371_hdr h371_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h371_hdr h371_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h371_hdr h371_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h371_hdr h371_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h371_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p379 : LeafParams :=
  ⟨240123904, 3407872, 3620864, 425984, 638976, 192512, 385024, 347319, 559795, 504, [(104857600, 112721920, 154349), (112721920, 119275520, 243800), (119275520, 124518400, 375234), (124518400, 127795200, 407981), (127795200, 129761280, 407981), (129761280, 130547712, 3960250), (130547712, 130940928, 3960250), (130940928, 131072000, 3960250)]⟩
private theorem h379_hdr : checkLeafHeader p379 = true := by decide
private theorem h379_c0 : checkCells p379 (-131072000) [((-126869504), true), ((-122667008), false), ((-114262016), false), ((-97452032), false), ((-63832064), false), (3407872, false), (3620864, false), (54239232, false), (79548416, false), (92203008, false), (98530304, false), (101693952, false)] 101693952 = true := by decide
private theorem h379_c1 : checkCells p379 101693952 [(103275776, false), (104066688, false), (104462144, false), (104857600, false), (108789760, false), (110755840, false), (111738880, false), (112230400, false), (112721920, true), (113541120, false), (114360320, false), (115998720, false)] 115998720 = true := by decide
private theorem h379_c2 : checkCells p379 115998720 [(117637120, true), (118456320, false), (118865920, false), (119275520, true), (119930880, false), (120586240, false), (121896960, false), (123207680, false), (123863040, false), (124190720, false), (124354560, false), (124518400, true)] 124518400 = true := by decide
private theorem h379_c3 : checkCells p379 124518400 [(124723200, true), (124928000, false), (125337600, false), (126156800, true), (126976000, true), (127795200, false), (128778240, false), (129269760, false), (129331200, false), (129361920, false), (129392640, false), (129515520, false)] 129515520 = true := by decide
private theorem h379_c4 : checkCells p379 129515520 [(129761280, false), (130547712, false), (130940928, false), (131006464, false), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_379 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3407872 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3620864 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((425984 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((638976 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((192512 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((385024 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h379_hdr h379_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h379_hdr h379_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h379_hdr h379_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h379_hdr h379_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h379_hdr h379_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h379_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (hc4)))))

private def p399 : LeafParams :=
  ⟨240123904, 4046848, 4259840, 212992, 425984, 0, 192512, 349481, 559583, 305, [(104857600, 112721920, 153414), (112721920, 119275520, 258564), (119275520, 124518400, 366830), (124518400, 127795200, 561278), (127795200, 129761280, 610843), (129761280, 130547712, 848027), (130547712, 130940928, 6385663), (130940928, 131072000, 6385663)]⟩
private theorem h399_hdr : checkLeafHeader p399 = true := by decide
private theorem h399_c0 : checkCells p399 (-131072000) [((-126849536), true), ((-122627072), false), ((-114182144), false), ((-97292288), false), ((-63512576), false), (4046848, false), (4259840, false), (54558720, false), (79708160, false), (92282880, false), (98570240, false), (101713920, false)] 101713920 = true := by decide
private theorem h399_c1 : checkCells p399 101713920 [(103285760, false), (104071680, false), (104464640, false), (104857600, false), (108789760, false), (110755840, false), (111738880, false), (112230400, false), (112721920, true), (114360320, true), (115998720, false), (117637120, true)] 117637120 = true := by decide
private theorem h399_c2 : checkCells p399 117637120 [(118456320, false), (118865920, false), (119275520, true), (119930880, false), (120586240, false), (121896960, false), (122552320, false), (123207680, true), (123863040, true), (124190720, false), (124354560, true), (124518400, false)] 124518400 = true := by decide
private theorem h399_c3 : checkCells p399 124518400 [(124928000, false), (125337600, false), (126156800, false), (126976000, false), (127385600, false), (127590400, false), (127692800, false), (127795200, false), (127918080, false), (128040960, false), (128286720, false), (128778240, true)] 128778240 = true := by decide
private theorem h399_c4 : checkCells p399 128778240 [(129269760, false), (129761280, true), (130154496, false), (130351104, false), (130400256, true), (130449408, false), (130547712, false), (130940928, false), (131006464, false), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_399 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((4046848 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((4259840 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((212992 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((425984 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((192512 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h399_hdr h399_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h399_hdr h399_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h399_hdr h399_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h399_hdr h399_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h399_hdr h399_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h399_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (hc4)))))

private def p430 : LeafParams :=
  ⟨240123904, 4366336, 4472832, 0, 212992, 0, 96256, 350265, 559744, 102, [(104857600, 112721920, 153968), (112721920, 119275520, 259712), (119275520, 124518400, 378513), (124518400, 127795200, 551659), (127795200, 129761280, 799315), (129761280, 130547712, 799875), (130547712, 130940928, 3281164), (130940928, 131072000, 12100826)]⟩
private theorem h430_hdr : checkLeafHeader p430 = true := by decide
private theorem h430_c0 : checkCells p430 (-131072000) [((-126839552), true), ((-122607104), false), ((-114142208), false), ((-97212416), false), ((-63352832), false), (4366336, false), (4472832, false), (54665216, false), (79761408, false), (92309504, false), (98583552, false), (101720576, false)] 101720576 = true := by decide
private theorem h430_c1 : checkCells p430 101720576 [(103289088, false), (104857600, true), (108789760, false), (110755840, false), (111738880, false), (112230400, false), (112721920, false), (114360320, false), (115998720, false), (117637120, true), (118456320, false), (118865920, false)] 118865920 = true := by decide
private theorem h430_c2 : checkCells p430 118865920 [(119275520, false), (119930880, false), (120586240, false), (121896960, false), (122552320, false), (123207680, true), (123535360, true), (123863040, true), (124190720, true), (124354560, false), (124518400, false), (124928000, false)] 124928000 = true := by decide
private theorem h430_c3 : checkCells p430 124928000 [(125337600, false), (126156800, false), (126566400, false), (126976000, false), (127385600, false), (127590400, false), (127795200, true), (128040960, false), (128286720, false), (128778240, false), (129269760, false), (129515520, false)] 129515520 = true := by decide
private theorem h430_c4 : checkCells p430 129515520 [(129638400, false), (129761280, false), (129859584, false), (129957888, false), (130154496, false), (130351104, false), (130547712, false), (130744320, false), (130940928, false), (131006464, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_430 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((4366336 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((4472832 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((212992 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((96256 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h430_hdr h430_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h430_hdr h430_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h430_hdr h430_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h430_hdr h430_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h430_hdr h430_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h430_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (hc4)))))

private def p460 : LeafParams :=
  ⟨240123904, 4792320, 4818944, 0, 212992, 0, 96256, 352452, 557475, 102, [(104857600, 112721920, 154234), (112721920, 119275520, 259863), (119275520, 124518400, 378843), (124518400, 127795200, 552155), (127795200, 129761280, 799985), (129761280, 130547712, 800545), (130547712, 130940928, 3285170), (130940928, 131072000, 12107146)]⟩
private theorem h460_hdr : checkLeafHeader p460 = true := by decide
private theorem h460_c0 : checkCells p460 (-131072000) [((-122580480), false), ((-114088960), false), ((-97105920), false), ((-63139840), false), (4792320, false), (4818944, false), (54838272, false), (79847936, false), (92352768, false), (98605184, false), (101731392, false), (103294496, false)] 103294496 = true := by decide
private theorem h460_c1 : checkCells p460 103294496 [(104857600, false), (108789760, false), (110755840, false), (111738880, false), (112721920, false), (114360320, false), (115998720, false), (117637120, false), (118456320, false), (119275520, true), (119930880, false), (120586240, false)] 120586240 = true := by decide
private theorem h460_c2 : checkCells p460 120586240 [(121896960, false), (122552320, false), (123207680, false), (123863040, true), (124190720, false), (124518400, true), (124928000, false), (125337600, false), (126156800, false), (126976000, false), (127385600, false), (127590400, false)] 127590400 = true := by decide
private theorem h460_c3 : checkCells p460 127590400 [(127795200, false), (128286720, false), (128778240, false), (129269760, false), (129515520, false), (129638400, false), (129761280, false), (129957888, false), (130154496, false), (130351104, false), (130547712, false), (130744320, false)] 130744320 = true := by decide
private theorem h460_c4 : checkCells p460 130744320 [(130940928, false), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_460 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((4792320 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((4818944 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((212992 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((96256 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h460_hdr h460_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h460_hdr h460_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h460_hdr h460_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h460_hdr h460_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h460_hdr h460_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h460_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (hc4)))))

private def p467 : LeafParams :=
  ⟨240123904, 4872192, 4898816, 0, 212992, 96256, 192512, 357908, 549180, 10658, [(104857600, 112721920, 178692), (112721920, 119275520, 257699), (119275520, 124518400, 370657), (124518400, 127795200, 570607), (127795200, 129761280, 696773), (129761280, 130547712, 1005338), (130547712, 130940928, 3268045), (130940928, 131072000, 3268045)]⟩
private theorem h467_hdr : checkLeafHeader p467 = true := by decide
private theorem h467_c0 : checkCells p467 (-131072000) [((-122575488), false), ((-114078976), false), ((-97085952), false), ((-63099904), false), (4872192, false), (4898816, false), (54878208, false), (79867904, false), (92362752, false), (98610176, false), (101733888, false), (103295744, false)] 103295744 = true := by decide
private theorem h467_c1 : checkCells p467 103295744 [(104076672, false), (104857600, false), (108789760, false), (110755840, false), (112721920, false), (114360320, false), (115998720, false), (117637120, false), (118456320, false), (118865920, false), (119275520, true), (119930880, false)] 119930880 = true := by decide
private theorem h467_c2 : checkCells p467 119930880 [(120586240, false), (121896960, false), (122552320, false), (123207680, false), (123863040, false), (124190720, false), (124518400, true), (125337600, true), (126156800, false), (126976000, false), (127385600, false), (127590400, false)] 127590400 = true := by decide
private theorem h467_c3 : checkCells p467 127590400 [(127795200, false), (128040960, false), (128286720, false), (128778240, false), (129269760, false), (129515520, false), (129761280, true), (130154496, false), (130351104, false), (130449408, false), (130547712, false), (130940928, false)] 130940928 = true := by decide
private theorem h467_c4 : checkCells p467 130940928 [(131072000, false)] 131072000 = true := by decide
theorem s2_leaf_467 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((4872192 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((4898816 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((212992 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((96256 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((192512 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h467_hdr h467_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h467_hdr h467_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h467_hdr h467_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h467_hdr h467_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h467_hdr h467_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h467_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (hc4)))))

private def p475 : LeafParams :=
  ⟨240123904, 4898816, 4952064, 0, 212992, 192512, 385024, 363920, 540030, 18027, [(104857600, 112721920, 207964), (112721920, 119275520, 253398), (119275520, 124518400, 384221), (124518400, 127795200, 551701), (127795200, 129761280, 850370), (129761280, 130547712, 1095833), (130547712, 130940928, 1095833), (130940928, 131072000, 1095833)]⟩
private theorem h475_hdr : checkLeafHeader p475 = true := by decide
private theorem h475_c0 : checkCells p475 (-131072000) [((-122573824), true), ((-114075648), false), ((-97079296), false), ((-63086592), false), (4898816, false), (4952064, false), (54904832, false), (79881216, false), (92369408, false), (98613504, false), (101735552, false), (103296576, false)] 103296576 = true := by decide
private theorem h475_c1 : checkCells p475 103296576 [(104077088, false), (104857600, true), (108789760, false), (110755840, false), (112721920, false), (115998720, true), (117637120, false), (118456320, false), (118865920, false), (119275520, false), (120586240, true), (121896960, false)] 121896960 = true := by decide
private theorem h475_c2 : checkCells p475 121896960 [(123207680, false), (123863040, false), (124190720, false), (124518400, false), (125337600, true), (126156800, false), (126976000, false), (127385600, false), (127795200, true), (128286720, false), (128778240, false), (129269760, false)] 129269760 = true := by decide
private theorem h475_c3 : checkCells p475 129269760 [(129515520, false), (129638400, false), (129761280, false), (129957888, true), (130154496, false), (130351104, false), (130547712, true), (130646016, false), (130744320, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_475 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((4898816 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((4952064 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((212992 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((192512 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((385024 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h475_hdr h475_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h475_hdr h475_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h475_hdr h475_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h475_hdr h475_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h475_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (hc3))))

private def p489 : LeafParams :=
  ⟨240123904, 4685824, 5111808, 425984, 851968, 385024, 770048, 383963, 507184, 30990, [(91750400, 104857600, 30116), (104857600, 112721920, 255250), (112721920, 119275520, 255250), (119275520, 124518400, 382276), (124518400, 127795200, 537515), (127795200, 129761280, 705522), (129761280, 130547712, 746230), (130547712, 130940928, 746230), (130940928, 131072000, 746230)]⟩
private theorem h489_hdr : checkLeafHeader p489 = true := by decide
private theorem h489_c0 : checkCells p489 (-131072000) [((-122587136), true), ((-114102272), false), ((-97132544), false), ((-63193088), false), (4685824, false), (5111808, false), (48431104, false), (70090752, false), (91750400, false), (98304000, false), (101580800, false), (103219200, false)] 103219200 = true := by decide
private theorem h489_c1 : checkCells p489 103219200 [(104038400, false), (104857600, true), (108789760, false), (112721920, false), (115998720, false), (117637120, false), (118456320, false), (119275520, true), (120586240, true), (121896960, false), (123207680, false), (123863040, true)] 123863040 = true := by decide
private theorem h489_c2 : checkCells p489 123863040 [(124518400, true), (125337600, true), (126156800, false), (126976000, false), (127385600, true), (127795200, true), (128286720, true), (128778240, false), (129269760, true), (129515520, true), (129761280, true), (129859584, true)] 129859584 = true := by decide
private theorem h489_c3 : checkCells p489 129859584 [(129957888, true), (130154496, true), (130351104, true), (130449408, false), (130547712, false), (130646016, false), (130744320, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_489 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((4685824 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((5111808 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((425984 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((851968 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((385024 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((770048 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h489_hdr h489_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h489_hdr h489_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h489_hdr h489_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h489_hdr h489_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h489_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (hc3))))

private def p496 : LeafParams :=
  ⟨240123904, 4685824, 5111808, 851968, 1277952, 0, 770048, 383285, 507439, 1119, [(91750400, 104857600, 24488), (104857600, 112721920, 253161), (112721920, 119275520, 253161), (119275520, 124518400, 297566), (124518400, 127795200, 297566), (127795200, 129761280, 957671), (129761280, 130547712, 4415327), (130547712, 130940928, 4415327), (130940928, 131072000, 4415327)]⟩
private theorem h496_hdr : checkLeafHeader p496 = true := by decide
private theorem h496_c0 : checkCells p496 (-131072000) [((-128950784), true), ((-126829568), true), ((-122587136), false), ((-114102272), false), ((-97132544), false), ((-63193088), false), (4685824, false), (5111808, false), (48431104, false), (70090752, false), (91750400, false), (98304000, false)] 98304000 = true := by decide
private theorem h496_c1 : checkCells p496 98304000 [(99942400, false), (101580800, true), (103219200, true), (104038400, false), (104089600, true), (104140800, true), (104243200, true), (104448000, true), (104857600, false), (108789760, false), (112721920, false), (115998720, true)] 115998720 = true := by decide
private theorem h496_c2 : checkCells p496 115998720 [(117637120, true), (118456320, true), (118661120, true), (118763520, true), (118865920, true), (118968320, true), (119070720, true), (119173120, true), (119275520, true), (119357440, true), (119439360, true), (119603200, true)] 119603200 = true := by decide
private theorem h496_c3 : checkCells p496 119603200 [(119930880, true), (120586240, true), (120913920, true), (121241600, true), (121569280, true), (121896960, true), (122224640, true), (122552320, true), (123207680, true), (123863040, true), (124518400, false), (125337600, false)] 125337600 = true := by decide
private theorem h496_c4 : checkCells p496 125337600 [(126156800, false), (126976000, false), (127795200, false), (128778240, false), (128901120, false), (128962560, false), (128977920, false), (128985600, false), (128989440, false), (128993280, true), (129024000, true), (129269760, true)] 129269760 = true := by decide
private theorem h496_c5 : checkCells p496 129269760 [(129761280, false), (130547712, false), (130940928, false), (131006464, false), (131039232, false), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_496 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((4685824 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((5111808 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((851968 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((1277952 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((770048 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h496_hdr h496_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h496_hdr h496_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h496_hdr h496_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h496_hdr h496_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h496_hdr h496_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h496_hdr h496_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h496_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p585 : LeafParams :=
  ⟨240123904, 6815744, 10223616, 3407872, 6815744, 3080192, 6160384, 393961, 467266, 92362, [(91750400, 104857600, 25765), (104857600, 112721920, 170576), (112721920, 119275520, 221892), (119275520, 124518400, 250059), (124518400, 127795200, 250059), (127795200, 129761280, 250059), (129761280, 130547712, 250059), (130547712, 130940928, 250059), (130940928, 131072000, 250059)]⟩
private theorem h585_hdr : checkLeafHeader p585 = true := by decide
private theorem h585_c0 : checkCells p585 (-131072000) [((-113836032), true), ((-96600064), true), ((-62128128), false), (6815744, false), (10223616, false), (50987008, false), (71368704, false), (91750400, false), (98304000, false), (104857600, true), (108789760, true), (112721920, true)] 112721920 = true := by decide
private theorem h585_c1 : checkCells p585 112721920 [(115998720, true), (119275520, true), (121896960, true), (124518400, true), (126156800, true), (127795200, true), (128778240, true), (129761280, true), (130547712, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_585 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((6815744 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((10223616 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((3407872 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((6815744 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((3080192 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((6160384 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h585_hdr h585_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h585_hdr h585_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h585_hdr hbR (intervalNeg_trans hc0 (hc1))

private def p613 : LeafParams :=
  ⟨240123904, 6815744, 13631488, 95420416, 102236160, 0, 6160384, 42313, 949247, 8440, []⟩
private theorem h613_hdr : checkLeafHeader p613 = true := by decide
private theorem h613_c0 : checkCells p613 (-131072000) [((-96600064), true), ((-62128128), false), (6815744, false), (13631488, false), (72351744, false), (101711872, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_613 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((6815744 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((13631488 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((95420416 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((102236160 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((6160384 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h613_hdr h613_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h613_hdr hbR (hc0)

private def p616 : LeafParams :=
  ⟨240123904, 27262976, 40894464, 54525952, 68157440, 0, 6160384, 227322, 721543, 51135, []⟩
private theorem h616_hdr : checkLeafHeader p616 = true := by decide
private theorem h616_c0 : checkCells p616 (-131072000) [((-51904512), false), (27262976, false), (40894464, false), (85983232, false), (108527616, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_616 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((27262976 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((40894464 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((54525952 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((68157440 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((6160384 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h616_hdr h616_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h616_hdr hbR (hc0)

end Erdos1038.Stage2Cert16
