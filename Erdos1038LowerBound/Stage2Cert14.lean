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
# Stage 2 Pure-Kernel Leaf Certificates — Shard 14

Verifies 27 Stage-2 leaves (1399 adaptive `t`-cells) using pure-kernel `by decide`.
-/

@[expose] public section

open scoped Real
open Polynomial Erdos1038.Canonical Erdos1038.CellEval

namespace Erdos1038.Stage2Cert14

private def p11 : LeafParams :=
  ⟨240123904, 1277952, 1703936, 212992, 425984, 385024, 770048, 275206, 654560, 18983, [(112721920, 119275520, 165912), (119275520, 124518400, 293745), (124518400, 127795200, 461392), (127795200, 129761280, 707159), (129761280, 130547712, 906332), (130547712, 130940928, 906332), (130940928, 131072000, 906332)]⟩
private theorem h11_hdr : checkLeafHeader p11 = true := by decide
private theorem h11_c0 : checkCells p11 (-131072000) [((-122800128), true), ((-114528256), false), ((-97984512), false), ((-64897024), false), (1277952, false), (1703936, false), (57212928, false), (84967424, false), (98844672, false), (105783296, false), (109252608, false), (110987264, false)] 110987264 = true := by decide
private theorem h11_c1 : checkCells p11 110987264 [(112721920, false), (115998720, false), (117637120, false), (118456320, false), (119275520, true), (120586240, false), (121896960, false), (123207680, false), (123863040, true), (124518400, true), (125337600, false), (126156800, false)] 126156800 = true := by decide
private theorem h11_c2 : checkCells p11 126156800 [(126976000, false), (127385600, true), (127795200, true), (128286720, false), (128778240, false), (129269760, true), (129515520, true), (129638400, true), (129761280, true), (129957888, true), (130154496, false), (130351104, false)] 130351104 = true := by decide
private theorem h11_c3 : checkCells p11 130351104 [(130547712, true), (130646016, true), (130744320, false), (130842624, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_11 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((1277952 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((1703936 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((212992 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((425984 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((385024 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((770048 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h11_hdr h11_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h11_hdr h11_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h11_hdr h11_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h11_hdr h11_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h11_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (hc3))))

private def p56 : LeafParams :=
  ⟨240123904, 1703936, 1916928, 425984, 851968, 385024, 770048, 279615, 648288, 26516, [(112721920, 119275520, 162260), (119275520, 124518400, 287879), (124518400, 127795200, 434258), (127795200, 129761280, 588002), (129761280, 130547712, 627661), (130547712, 130940928, 627661), (130940928, 131072000, 627661)]⟩
private theorem h56_hdr : checkLeafHeader p56 = true := by decide
private theorem h56_c0 : checkCells p56 (-131072000) [((-126922752), true), ((-122773504), false), ((-114475008), false), ((-97878016), false), ((-64684032), false), (1703936, false), (1916928, false), (57319424, false), (85020672, false), (98871296, false), (105796608, false), (109259264, false)] 109259264 = true := by decide
private theorem h56_c1 : checkCells p56 109259264 [(110990592, false), (112721920, true), (115998720, false), (117637120, false), (118456320, false), (118865920, true), (119275520, true), (120586240, true), (121896960, false), (123207680, false), (123535360, false), (123863040, true)] 123863040 = true := by decide
private theorem h56_c2 : checkCells p56 123863040 [(124190720, true), (124518400, true), (125337600, true), (126156800, false), (126976000, false), (127385600, true), (127590400, true), (127795200, true), (128040960, true), (128286720, false), (128778240, false), (129269760, true)] 129269760 = true := by decide
private theorem h56_c3 : checkCells p56 129269760 [(129515520, true), (129638400, true), (129761280, true), (129810432, true), (129859584, true), (129957888, true), (130056192, true), (130154496, true), (130252800, true), (130351104, true), (130449408, true), (130547712, true)] 130547712 = true := by decide
private theorem h56_c4 : checkCells p56 130547712 [(130596864, false), (130646016, false), (130744320, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_56 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((1703936 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((1916928 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((425984 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((851968 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((385024 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((770048 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h56_hdr h56_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h56_hdr h56_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h56_hdr h56_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h56_hdr h56_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h56_hdr h56_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h56_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (hc4)))))

private def p75 : LeafParams :=
  ⟨240123904, 2342912, 2555904, 425984, 638976, 0, 192512, 279541, 652674, 0, [(112721920, 119275520, 171828), (119275520, 124518400, 293469), (124518400, 127795200, 479703), (127795200, 129761280, 526989), (129761280, 130547712, 741455), (130547712, 130940928, 5777198), (130940928, 131072000, 5777198)]⟩
private theorem h75_hdr : checkLeafHeader p75 = true := by decide
private theorem h75_c0 : checkCells p75 (-131072000) [((-122733568), true), ((-114395136), false), ((-97718272), false), ((-64364544), false), (2342912, false), (2555904, false), (57638912, false), (85180416, false), (98951168, false), (105836544, false), (109279232, false), (111000576, false)] 111000576 = true := by decide
private theorem h75_c1 : checkCells p75 111000576 [(112721920, false), (115998720, false), (117637120, false), (118456320, false), (119275520, true), (120586240, false), (121896960, false), (123207680, false), (123863040, false), (124190720, false), (124518400, false), (125337600, false)] 125337600 = true := by decide
private theorem h75_c2 : checkCells p75 125337600 [(126156800, false), (126976000, false), (127385600, false), (127590400, false), (127795200, false), (128040960, false), (128286720, false), (128778240, false), (129269760, false), (129761280, false), (130154496, false), (130351104, false)] 130351104 = true := by decide
private theorem h75_c3 : checkCells p75 130351104 [(130449408, false), (130547712, false), (130940928, false), (131006464, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_75 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((2342912 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((2555904 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((425984 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((638976 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((192512 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h75_hdr h75_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h75_hdr h75_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h75_hdr h75_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h75_hdr h75_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h75_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (hc3))))

private def p99 : LeafParams :=
  ⟨240123904, 2129920, 2555904, 851968, 1277952, 770048, 1155072, 285446, 639313, 32241, [(112721920, 119275520, 161276), (119275520, 124518400, 284707), (124518400, 127795200, 418567), (127795200, 129761280, 523320), (129761280, 130547712, 523320), (130547712, 130940928, 523320), (130940928, 131072000, 523320)]⟩
private theorem h99_hdr : checkLeafHeader p99 = true := by decide
private theorem h99_c0 : checkCells p99 (-131072000) [((-126909440), true), ((-122746880), false), ((-114421760), false), ((-97771520), false), ((-64471040), false), (2129920, false), (2555904, false), (57638912, false), (85180416, false), (98951168, false), (105836544, false), (109279232, false)] 109279232 = true := by decide
private theorem h99_c1 : checkCells p99 109279232 [(111000576, false), (112721920, true), (115998720, false), (117637120, false), (118456320, true), (118865920, true), (119275520, true), (120586240, true), (121896960, false), (123207680, false), (123863040, true), (124190720, true)] 124190720 = true := by decide
private theorem h99_c2 : checkCells p99 124190720 [(124518400, true), (125337600, true), (126156800, false), (126566400, false), (126976000, true), (127385600, true), (127590400, true), (127795200, true), (128040960, true), (128286720, false), (128778240, true), (129269760, true)] 129269760 = true := by decide
private theorem h99_c3 : checkCells p99 129269760 [(129515520, true), (129638400, true), (129761280, true), (129810432, true), (129859584, true), (129957888, true), (130056192, true), (130154496, true), (130252800, true), (130351104, true), (130449408, true), (130547712, true)] 130547712 = true := by decide
private theorem h99_c4 : checkCells p99 130547712 [(130646016, true), (130744320, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_99 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((2129920 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((2555904 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((851968 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((1277952 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((770048 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((1155072 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h99_hdr h99_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h99_hdr h99_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h99_hdr h99_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h99_hdr h99_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h99_hdr h99_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h99_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (hc4)))))

private def p103 : LeafParams :=
  ⟨240123904, 2555904, 2662400, 106496, 212992, 0, 192512, 280470, 652145, 13045, [(112721920, 119275520, 167115), (119275520, 124518400, 308312), (124518400, 127795200, 454089), (127795200, 129761280, 729812), (129761280, 130547712, 1051723), (130547712, 130940928, 1260479), (130940928, 131072000, 1260479)]⟩
private theorem h103_hdr : checkLeafHeader p103 = true := by decide
private theorem h103_c0 : checkCells p103 (-131072000) [((-126896128), true), ((-122720256), false), ((-114368512), false), ((-97665024), false), ((-64258048), false), (2555904, false), (2662400, false), (57692160, false), (85207040, false), (98964480, false), (105843200, false), (109282560, false)] 109282560 = true := by decide
private theorem h103_c1 : checkCells p103 109282560 [(111002240, false), (111432160, false), (111862080, true), (112292000, true), (112506960, false), (112721920, true), (115998720, false), (116817920, false), (117637120, true), (118456320, true), (118865920, true), (119070720, false)] 119070720 = true := by decide
private theorem h103_c2 : checkCells p103 119070720 [(119275520, false), (120586240, true), (121896960, false), (123207680, true), (123863040, true), (124190720, false), (124354560, true), (124518400, true), (124928000, true), (125337600, false), (126156800, false), (126976000, true)] 126976000 = true := by decide
private theorem h103_c3 : checkCells p103 126976000 [(127385600, false), (127590400, false), (127692800, true), (127795200, false), (128286720, true), (128778240, false), (129269760, false), (129515520, false), (129638400, true), (129761280, true), (129957888, true), (130154496, false)] 130154496 = true := by decide
private theorem h103_c4 : checkCells p103 130154496 [(130351104, false), (130449408, true), (130498560, true), (130547712, true), (130572288, true), (130596864, false), (130646016, false), (130744320, false), (130793472, false), (130842624, false), (130891776, false), (130940928, false)] 130940928 = true := by decide
private theorem h103_c5 : checkCells p103 130940928 [(130973696, false), (131006464, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_103 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((2555904 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((2662400 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((106496 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((212992 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((192512 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h103_hdr h103_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h103_hdr h103_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h103_hdr h103_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h103_hdr h103_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h103_hdr h103_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h103_hdr h103_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h103_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p161 : LeafParams :=
  ⟨240123904, 3141632, 3154944, 0, 106496, 48128, 96256, 343864, 566288, 12315, [(104857600, 112721920, 155532), (112721920, 119275520, 256344), (119275520, 124518400, 386246), (124518400, 127795200, 544379), (127795200, 129761280, 842759), (129761280, 130547712, 1274231), (130547712, 130940928, 1509564), (130940928, 131072000, 1509564)]⟩
private theorem h161_hdr : checkLeafHeader p161 = true := by decide
private theorem h161_c0 : checkCells p161 (-131072000) [((-126877824), false), ((-122683648), false), ((-114295296), false), ((-97518592), false), ((-63965184), false), (3141632, false), (3154944, false), (54006272, false), (79431936, false), (92144768, false), (98501184, false), (101679392, false)] 101679392 = true := by decide
private theorem h161_c1 : checkCells p161 101679392 [(103268496, false), (104063048, false), (104460324, false), (104857600, false), (108789760, false), (110755840, true), (111738880, true), (112230400, false), (112721920, true), (113541120, false), (114360320, false), (115998720, false)] 115998720 = true := by decide
private theorem h161_c2 : checkCells p161 115998720 [(116817920, false), (117637120, false), (118456320, true), (118865920, false), (119275520, false), (119930880, false), (120586240, false), (121896960, false), (122552320, false), (123207680, false), (123535360, false), (123863040, false)] 123863040 = true := by decide
private theorem h161_c3 : checkCells p161 123863040 [(124190720, false), (124354560, false), (124518400, false), (124928000, false), (125337600, false), (126156800, false), (126566400, false), (126976000, false), (127385600, true), (127590400, false), (127692800, false), (127795200, false)] 127795200 = true := by decide
private theorem h161_c4 : checkCells p161 127795200 [(128040960, false), (128286720, false), (128778240, false), (129269760, false), (129515520, false), (129638400, false), (129699840, false), (129761280, false), (129957888, false), (130154496, false), (130351104, false), (130449408, false)] 130449408 = true := by decide
private theorem h161_c5 : checkCells p161 130449408 [(130498560, false), (130547712, true), (130596864, true), (130646016, false), (130744320, false), (130842624, false), (130940928, false), (131006464, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_161 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3141632 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3154944 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((106496 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((48128 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((96256 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h161_hdr h161_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h161_hdr h161_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h161_hdr h161_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h161_hdr h161_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h161_hdr h161_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h161_hdr h161_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h161_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p170 : LeafParams :=
  ⟨240123904, 3088384, 3115008, 106496, 212992, 96256, 192512, 344718, 564457, 14649, [(104857600, 112721920, 156569), (112721920, 119275520, 254787), (119275520, 124518400, 383892), (124518400, 127795200, 533831), (127795200, 129761280, 834198), (129761280, 130547712, 1190249), (130547712, 130940928, 1421689), (130940928, 131072000, 1421689)]⟩
private theorem h170_hdr : checkLeafHeader p170 = true := by decide
private theorem h170_c0 : checkCells p170 (-131072000) [((-126879488), false), ((-122686976), false), ((-114301952), false), ((-97531904), false), ((-63991808), false), (3088384, false), (3115008, false), (53986304, false), (79421952, false), (92139776, false), (98498688, false), (101678144, false)] 101678144 = true := by decide
private theorem h170_c1 : checkCells p170 101678144 [(102473008, false), (103267872, false), (103665304, true), (104062736, true), (104460168, true), (104658884, false), (104857600, false), (108789760, false), (110755840, true), (111738880, true), (112230400, false), (112721920, true)] 112721920 = true := by decide
private theorem h170_c2 : checkCells p170 112721920 [(113541120, false), (114360320, false), (115998720, false), (116817920, false), (117637120, false), (118456320, true), (118865920, false), (119275520, true), (119930880, false), (120586240, false), (121896960, false), (123207680, true)] 123207680 = true := by decide
private theorem h170_c3 : checkCells p170 123207680 [(123863040, false), (124190720, false), (124354560, true), (124518400, false), (124928000, false), (125337600, false), (126156800, false), (126976000, true), (127385600, false), (127590400, false), (127795200, true), (128286720, false)] 128286720 = true := by decide
private theorem h170_c4 : checkCells p170 128286720 [(128778240, false), (129269760, false), (129515520, false), (129638400, false), (129761280, false), (129957888, false), (130154496, false), (130351104, false), (130449408, true), (130498560, false), (130547712, true), (130596864, true)] 130596864 = true := by decide
private theorem h170_c5 : checkCells p170 130596864 [(130646016, false), (130744320, false), (130842624, false), (130891776, false), (130940928, false), (131006464, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_170 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3088384 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3115008 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((106496 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((212992 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((96256 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((192512 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h170_hdr h170_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h170_hdr h170_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h170_hdr h170_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h170_hdr h170_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h170_hdr h170_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h170_hdr h170_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h170_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p198 : LeafParams :=
  ⟨240123904, 3341312, 3354624, 0, 106496, 48128, 96256, 344699, 565515, 12313, [(104857600, 112721920, 154953), (112721920, 119275520, 255875), (119275520, 124518400, 386505), (124518400, 127795200, 544059), (127795200, 129761280, 842575), (129761280, 130547712, 1274029), (130547712, 130940928, 1509351), (130940928, 131072000, 1509351)]⟩
private theorem h198_hdr : checkLeafHeader p198 = true := by decide
private theorem h198_c0 : checkCells p198 (-131072000) [((-126871584), false), ((-122671168), false), ((-114270336), false), ((-97468672), false), ((-63865344), false), (3341312, false), (3354624, false), (54106112, false), (79481856, false), (92169728, false), (98513664, false), (101685632, false)] 101685632 = true := by decide
private theorem h198_c1 : checkCells p198 101685632 [(103271616, false), (104064608, false), (104461104, false), (104857600, false), (108789760, false), (110755840, true), (111738880, false), (112230400, false), (112721920, false), (113541120, false), (114360320, false), (115998720, false)] 115998720 = true := by decide
private theorem h198_c2 : checkCells p198 115998720 [(116817920, false), (117637120, false), (118456320, true), (118865920, false), (119275520, false), (119930880, false), (120586240, false), (121896960, false), (122552320, false), (123207680, false), (123863040, true), (124190720, false)] 124190720 = true := by decide
private theorem h198_c3 : checkCells p198 124190720 [(124354560, false), (124518400, false), (124928000, false), (125337600, false), (126156800, false), (126566400, false), (126976000, false), (127385600, false), (127590400, false), (127692800, false), (127795200, false), (128286720, true)] 128286720 = true := by decide
private theorem h198_c4 : checkCells p198 128286720 [(128778240, false), (129269760, false), (129515520, false), (129638400, false), (129761280, true), (129957888, false), (130154496, false), (130351104, false), (130449408, false), (130498560, false), (130547712, true), (130596864, false)] 130596864 = true := by decide
private theorem h198_c5 : checkCells p198 130596864 [(130646016, false), (130744320, false), (130842624, false), (130940928, false), (131006464, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_198 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3341312 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3354624 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((106496 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((48128 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((96256 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h198_hdr h198_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h198_hdr h198_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h198_hdr h198_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h198_hdr h198_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h198_hdr h198_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h198_hdr h198_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h198_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p211 : LeafParams :=
  ⟨240123904, 3274752, 3301376, 106496, 212992, 0, 192512, 344985, 564533, 14627, [(104857600, 112721920, 154156), (112721920, 119275520, 253505), (119275520, 124518400, 382818), (124518400, 127795200, 532718), (127795200, 129761280, 832758), (129761280, 130547712, 1188348), (130547712, 130940928, 1419481), (130940928, 131072000, 1419481)]⟩
private theorem h211_hdr : checkLeafHeader p211 = true := by decide
private theorem h211_c0 : checkCells p211 (-131072000) [((-126873664), true), ((-122675328), false), ((-114278656), false), ((-97485312), false), ((-63898624), false), (3274752, false), (3301376, false), (54079488, false), (79468544, false), (92163072, false), (98510336, false), (101683968, false)] 101683968 = true := by decide
private theorem h211_c1 : checkCells p211 101683968 [(103270784, true), (103667488, false), (104064192, false), (104460896, true), (104857600, true), (108789760, false), (109772800, false), (110755840, true), (111247360, true), (111738880, true), (112230400, true), (112476160, true)] 112476160 = true := by decide
private theorem h211_c2 : checkCells p211 112476160 [(112721920, true), (113541120, true), (114360320, false), (115998720, false), (116817920, false), (117637120, true), (118046720, true), (118456320, true), (118865920, true), (119070720, false), (119275520, true), (119930880, true)] 119930880 = true := by decide
private theorem h211_c3 : checkCells p211 119930880 [(120586240, false), (121896960, false), (122552320, false), (123207680, false), (123863040, true), (124190720, true), (124272640, false), (124354560, true), (124518400, true), (124928000, true), (125337600, false), (126156800, false)] 126156800 = true := by decide
private theorem h211_c4 : checkCells p211 126156800 [(126566400, false), (126976000, false), (127385600, true), (127590400, false), (127692800, true), (127795200, false), (128040960, false), (128286720, false), (128778240, false), (129269760, false), (129515520, false), (129638400, true)] 129638400 = true := by decide
private theorem h211_c5 : checkCells p211 129638400 [(129699840, true), (129761280, true), (129957888, true), (130154496, false), (130351104, false), (130400256, true), (130449408, true), (130473984, true), (130498560, true), (130510848, true), (130523136, true), (130535424, true)] 130535424 = true := by decide
private theorem h211_c6 : checkCells p211 130535424 [(130547712, true), (130572288, true), (130596864, true), (130646016, true), (130695168, true), (130744320, true), (130793472, true), (130842624, true), (130867200, true), (130891776, true), (130916352, false), (130940928, false)] 130940928 = true := by decide
private theorem h211_c7 : checkCells p211 130940928 [(130957312, false), (130973696, false), (131006464, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_211 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3274752 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3301376 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((106496 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((212992 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((192512 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h211_hdr h211_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h211_hdr h211_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h211_hdr h211_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h211_hdr h211_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h211_hdr h211_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h211_hdr h211_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc6 := checkCells_cons_sound h211_hdr h211_c6 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc7 := checkCells_cons_sound h211_hdr h211_c7 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h211_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (intervalNeg_trans hc5 (intervalNeg_trans hc6 (hc7))))))))

private def p270 : LeafParams :=
  ⟨240123904, 2555904, 2981888, 851968, 1277952, 770048, 1155072, 345179, 557062, 35826, [(104857600, 112721920, 146780), (112721920, 119275520, 241014), (119275520, 124518400, 351915), (124518400, 127795200, 486654), (127795200, 129761280, 593328), (129761280, 130547712, 593328), (130547712, 130940928, 593328), (130940928, 131072000, 593328)]⟩
private theorem h270_hdr : checkLeafHeader p270 = true := by decide
private theorem h270_c0 : checkCells p270 (-131072000) [((-126896128), true), ((-122720256), false), ((-114368512), false), ((-97665024), false), ((-64258048), false), (2555904, false), (2981888, false), (53919744, false), (79388672, false), (92123136, false), (98490368, false), (101673984, false)] 101673984 = true := by decide
private theorem h270_c1 : checkCells p270 101673984 [(103265792, false), (104857600, true), (108789760, false), (110755840, false), (111738880, true), (112230400, true), (112721920, true), (114360320, true), (115998720, false), (117637120, false), (118046720, false), (118456320, true)] 118456320 = true := by decide
private theorem h270_c2 : checkCells p270 118456320 [(118865920, true), (119275520, true), (120586240, true), (121896960, false), (123207680, false), (123863040, true), (124190720, true), (124518400, true), (125337600, true), (126156800, false), (126566400, false), (126976000, true)] 126976000 = true := by decide
private theorem h270_c3 : checkCells p270 126976000 [(127385600, true), (127590400, true), (127795200, true), (128040960, true), (128286720, false), (128778240, true), (129269760, true), (129515520, true), (129638400, true), (129761280, true), (129859584, true), (129957888, true)] 129957888 = true := by decide
private theorem h270_c4 : checkCells p270 129957888 [(130056192, true), (130154496, true), (130252800, true), (130351104, true), (130449408, true), (130547712, true), (130646016, true), (130744320, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_270 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((2555904 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((2981888 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((851968 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((1277952 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((770048 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((1155072 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h270_hdr h270_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h270_hdr h270_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h270_hdr h270_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h270_hdr h270_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h270_hdr h270_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h270_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (hc4)))))

private def p286 : LeafParams :=
  ⟨240123904, 2981888, 3407872, 0, 425984, 1540096, 2310144, 350244, 550447, 28954, [(104857600, 112721920, 149186), (112721920, 119275520, 254258), (119275520, 124518400, 402372), (124518400, 127795200, 592971), (127795200, 129761280, 710873), (129761280, 130547712, 710873), (130547712, 130940928, 710873), (130940928, 131072000, 710873)]⟩
private theorem h286_hdr : checkLeafHeader p286 = true := by decide
private theorem h286_c0 : checkCells p286 (-131072000) [((-126882816), true), ((-122693632), false), ((-114315264), false), ((-97558528), false), ((-64045056), false), (2981888, false), (3407872, false), (54132736, false), (79495168, false), (92176384, false), (98516992, false), (101687296, false)] 101687296 = true := by decide
private theorem h286_c1 : checkCells p286 101687296 [(102479872, false), (103272448, true), (104065024, true), (104857600, true), (108789760, true), (109772800, false), (110755840, true), (111738880, true), (112721920, true), (114360320, false), (115998720, false), (116817920, false)] 116817920 = true := by decide
private theorem h286_c2 : checkCells p286 116817920 [(117637120, true), (118456320, true), (119275520, true), (121896960, true), (122224640, true), (122552320, true), (123207680, true), (123863040, true), (124518400, true), (125337600, false), (126156800, true), (126566400, true)] 126566400 = true := by decide
private theorem h286_c3 : checkCells p286 126566400 [(126976000, true), (127385600, true), (127590400, true), (127692800, true), (127795200, true), (127918080, true), (128040960, true), (128286720, true), (128778240, true), (129024000, true), (129269760, true), (129392640, true)] 129392640 = true := by decide
private theorem h286_c4 : checkCells p286 129392640 [(129454080, true), (129515520, true), (129576960, true), (129638400, true), (129699840, true), (129761280, true), (129810432, true), (129859584, true), (129957888, true), (130056192, true), (130154496, true), (130351104, false)] 130351104 = true := by decide
private theorem h286_c5 : checkCells p286 130351104 [(130547712, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_286 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((2981888 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3407872 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((425984 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((1540096 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((2310144 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h286_hdr h286_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h286_hdr h286_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h286_hdr h286_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h286_hdr h286_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h286_hdr h286_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h286_hdr h286_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h286_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p289 : LeafParams :=
  ⟨240123904, 2555904, 2981888, 851968, 1703936, 1540096, 2310144, 349480, 547365, 43208, [(104857600, 112721920, 146086), (112721920, 119275520, 244390), (119275520, 124518400, 360226), (124518400, 127795200, 481134), (127795200, 129761280, 501001), (129761280, 130547712, 501001), (130547712, 130940928, 501001), (130940928, 131072000, 501001)]⟩
private theorem h289_hdr : checkLeafHeader p289 = true := by decide
private theorem h289_c0 : checkCells p289 (-131072000) [((-126896128), true), ((-122720256), false), ((-114368512), false), ((-97665024), false), ((-64258048), false), (2555904, false), (2981888, false), (53919744, false), (79388672, false), (92123136, false), (98490368, false), (101673984, false)] 101673984 = true := by decide
private theorem h289_c1 : checkCells p289 101673984 [(103265792, true), (104061696, true), (104857600, true), (108789760, true), (109772800, false), (110755840, true), (111738880, true), (112721920, true), (114360320, true), (115998720, false), (116817920, false), (117637120, true)] 117637120 = true := by decide
private theorem h289_c2 : checkCells p289 117637120 [(118456320, true), (119275520, true), (120586240, true), (121896960, false), (122552320, true), (123207680, true), (123863040, true), (124518400, true), (125337600, true), (126156800, true), (126976000, true), (127385600, true)] 127385600 = true := by decide
private theorem h289_c3 : checkCells p289 127385600 [(127795200, true), (128040960, true), (128286720, true), (128778240, true), (129024000, true), (129269760, true), (129392640, true), (129515520, true), (129638400, true), (129761280, true), (129810432, true), (129859584, true)] 129859584 = true := by decide
private theorem h289_c4 : checkCells p289 129859584 [(129957888, true), (130056192, true), (130154496, true), (130252800, true), (130351104, true), (130449408, true), (130547712, false), (130646016, false), (130744320, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_289 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((2555904 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((2981888 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((851968 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((1703936 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((1540096 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((2310144 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h289_hdr h289_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h289_hdr h289_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h289_hdr h289_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h289_hdr h289_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h289_hdr h289_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h289_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (hc4)))))

private def p302 : LeafParams :=
  ⟨240123904, 1703936, 2555904, 1703936, 2555904, 2310144, 3080192, 348857, 542050, 52472, [(104857600, 112721920, 151686), (112721920, 119275520, 247298), (119275520, 124518400, 346654), (124518400, 127795200, 425772), (127795200, 129761280, 425772), (129761280, 130547712, 425772), (130547712, 130940928, 425772), (130940928, 131072000, 425772)]⟩
private theorem h302_hdr : checkLeafHeader p302 = true := by decide
private theorem h302_c0 : checkCells p302 (-131072000) [((-122773504), true), ((-114475008), false), ((-97878016), false), ((-64684032), false), (1703936, false), (2555904, false), (53706752, false), (79282176, false), (92069888, false), (98463744, false), (101660672, false), (104857600, true)] 104857600 = true := by decide
private theorem h302_c1 : checkCells p302 104857600 [(108789760, false), (110755840, true), (112721920, true), (115998720, true), (117637120, true), (119275520, true), (120586240, false), (121896960, true), (123207680, true), (124518400, true), (125337600, true), (126156800, false)] 126156800 = true := by decide
private theorem h302_c2 : checkCells p302 126156800 [(126976000, false), (127795200, true), (128286720, true), (128778240, false), (129761280, true), (130154496, true), (130547712, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_302 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((1703936 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((2555904 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((1703936 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((2555904 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((2310144 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((3080192 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h302_hdr h302_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h302_hdr h302_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h302_hdr h302_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h302_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (hc2)))

private def p350 : LeafParams :=
  ⟨240123904, 3501056, 3514368, 0, 106496, 48128, 96256, 346230, 563717, 12340, [(104857600, 112721920, 156099), (112721920, 119275520, 260532), (119275520, 124518400, 379754), (124518400, 127795200, 554740), (127795200, 129761280, 816292), (129761280, 130547712, 1360269), (130547712, 130940928, 1463826), (130940928, 131072000, 1463826)]⟩
private theorem h350_hdr : checkLeafHeader p350 = true := by decide
private theorem h350_c0 : checkCells p350 (-131072000) [((-126866592), false), ((-122661184), false), ((-114250368), false), ((-97428736), false), ((-63785472), false), (3501056, false), (3514368, false), (54185984, false), (79521792, false), (92189696, false), (98523648, false), (101690624, false)] 101690624 = true := by decide
private theorem h350_c1 : checkCells p350 101690624 [(103274112, true), (103669984, false), (104065856, false), (104461728, false), (104857600, false), (108789760, false), (110755840, false), (111738880, false), (112230400, false), (112721920, false), (114360320, true), (115998720, false)] 115998720 = true := by decide
private theorem h350_c2 : checkCells p350 115998720 [(116817920, false), (117637120, false), (118456320, true), (118865920, false), (119275520, false), (119930880, false), (120586240, false), (121896960, false), (122552320, false), (122880000, false), (123207680, true), (123371520, true)] 123371520 = true := by decide
private theorem h350_c3 : checkCells p350 123371520 [(123535360, true), (123699200, true), (123863040, true), (124026880, true), (124190720, true), (124354560, false), (124518400, true), (124928000, false), (125337600, false), (126156800, false), (126566400, false), (126976000, false)] 126976000 = true := by decide
private theorem h350_c4 : checkCells p350 126976000 [(127385600, false), (127590400, false), (127692800, false), (127795200, false), (128040960, false), (128286720, false), (128778240, false), (129269760, false), (129515520, false), (129638400, false), (129761280, true), (129957888, false)] 129957888 = true := by decide
private theorem h350_c5 : checkCells p350 129957888 [(130154496, false), (130351104, false), (130449408, false), (130547712, false), (130646016, false), (130744320, false), (130842624, false), (130940928, false), (131006464, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_350 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3501056 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3514368 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((106496 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((48128 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((96256 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h350_hdr h350_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h350_hdr h350_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h350_hdr h350_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h350_hdr h350_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h350_hdr h350_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h350_hdr h350_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h350_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p362 : LeafParams :=
  ⟨240123904, 3407872, 3620864, 212992, 425984, 192512, 385024, 346690, 561215, 20800, [(104857600, 112721920, 152203), (112721920, 119275520, 250935), (119275520, 124518400, 370819), (124518400, 127795200, 527202), (127795200, 129761280, 779407), (129761280, 130547712, 991176), (130547712, 130940928, 991176), (130940928, 131072000, 991176)]⟩
private theorem h362_hdr : checkLeafHeader p362 = true := by decide
private theorem h362_c0 : checkCells p362 (-131072000) [((-128970752), true), ((-126869504), false), ((-122667008), false), ((-114262016), false), ((-97452032), false), ((-63832064), false), (3407872, false), (3620864, false), (54239232, false), (79548416, false), (92203008, false), (98530304, false)] 98530304 = true := by decide
private theorem h362_c1 : checkCells p362 98530304 [(101693952, false), (103275776, false), (104066688, false), (104462144, false), (104857600, true), (108789760, true), (110755840, true), (111738880, true), (112230400, true), (112476160, true), (112721920, true), (113541120, true)] 113541120 = true := by decide
private theorem h362_c2 : checkCells p362 113541120 [(114360320, false), (115998720, false), (116817920, false), (117637120, true), (118456320, true), (118865920, false), (119070720, true), (119275520, true), (119930880, true), (120586240, false), (121896960, false), (123207680, true)] 123207680 = true := by decide
private theorem h362_c3 : checkCells p362 123207680 [(123863040, false), (124026880, false), (124108800, false), (124190720, true), (124354560, true), (124518400, true), (124928000, true), (125337600, false), (126156800, false), (126976000, false), (127385600, false), (127488000, true)] 127488000 = true := by decide
private theorem h362_c4 : checkCells p362 127488000 [(127590400, true), (127795200, true), (128286720, true), (128778240, false), (129269760, false), (129392640, true), (129515520, true), (129576960, true), (129607680, true), (129638400, true), (129699840, true), (129761280, true)] 129761280 = true := by decide
private theorem h362_c5 : checkCells p362 129761280 [(129859584, true), (129957888, false), (130154496, false), (130351104, true), (130449408, true), (130498560, true), (130547712, true), (130572288, true), (130596864, true), (130621440, true), (130646016, true), (130670592, true)] 130670592 = true := by decide
private theorem h362_c6 : checkCells p362 130670592 [(130695168, true), (130719744, true), (130744320, true), (130768896, false), (130793472, false), (130842624, false), (130940928, false), (131006464, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_362 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3407872 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3620864 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((212992 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((425984 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((192512 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((385024 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h362_hdr h362_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h362_hdr h362_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h362_hdr h362_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h362_hdr h362_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h362_hdr h362_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h362_hdr h362_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc6 := checkCells_cons_sound h362_hdr h362_c6 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h362_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (intervalNeg_trans hc5 (hc6)))))))

private def p391 : LeafParams :=
  ⟨240123904, 3833856, 4046848, 0, 212992, 192512, 385024, 348736, 559798, 17724, [(104857600, 112721920, 153391), (112721920, 119275520, 253367), (119275520, 124518400, 376257), (124518400, 127795200, 539390), (127795200, 129761280, 839733), (129761280, 130547712, 1073968), (130547712, 130940928, 1073968), (130940928, 131072000, 1073968)]⟩
private theorem h391_hdr : checkLeafHeader p391 = true := by decide
private theorem h391_c0 : checkCells p391 (-131072000) [((-128964096), true), ((-126856192), false), ((-122640384), false), ((-114208768), false), ((-97345536), false), ((-63619072), false), (3833856, false), (4046848, false), (54452224, false), (79654912, false), (92256256, false), (98556928, false)] 98556928 = true := by decide
private theorem h391_c1 : checkCells p391 98556928 [(101707264, false), (103282432, false), (104070016, false), (104463808, false), (104660704, true), (104857600, true), (108789760, true), (110755840, true), (111738880, true), (112230400, true), (112291840, false), (112353280, true)] 112353280 = true := by decide
private theorem h391_c2 : checkCells p391 112353280 [(112476160, true), (112721920, true), (113541120, true), (114360320, false), (115998720, false), (116817920, false), (117637120, true), (118456320, true), (118865920, true), (118968320, true), (119070720, true), (119275520, true)] 119275520 = true := by decide
private theorem h391_c3 : checkCells p391 119275520 [(119930880, true), (120586240, false), (121896960, false), (123207680, true), (123863040, false), (124026880, false), (124108800, false), (124190720, true), (124354560, true), (124518400, true), (124928000, true), (125337600, false)] 125337600 = true := by decide
private theorem h391_c4 : checkCells p391 125337600 [(126156800, false), (126976000, false), (127385600, false), (127436800, true), (127488000, true), (127590400, true), (127795200, true), (128286720, true), (128778240, false), (129269760, false), (129392640, true), (129515520, true)] 129515520 = true := by decide
private theorem h391_c5 : checkCells p391 129515520 [(129576960, true), (129592320, true), (129607680, true), (129623040, true), (129638400, true), (129669120, true), (129699840, true), (129730560, true), (129761280, true), (129810432, true), (129859584, false), (129957888, false)] 129957888 = true := by decide
private theorem h391_c6 : checkCells p391 129957888 [(130154496, true), (130252800, true), (130351104, true), (130400256, true), (130424832, true), (130449408, true), (130473984, true), (130486272, true), (130498560, true), (130510848, true), (130523136, true), (130535424, true)] 130535424 = true := by decide
private theorem h391_c7 : checkCells p391 130535424 [(130541568, true), (130547712, true), (130553856, true), (130560000, true), (130572288, true), (130584576, true), (130596864, true), (130609152, true), (130621440, true), (130646016, true), (130695168, false), (130744320, false)] 130744320 = true := by decide
private theorem h391_c8 : checkCells p391 130744320 [(130842624, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_391 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3833856 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((4046848 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((212992 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((192512 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((385024 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h391_hdr h391_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h391_hdr h391_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h391_hdr h391_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h391_hdr h391_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h391_hdr h391_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h391_hdr h391_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc6 := checkCells_cons_sound h391_hdr h391_c6 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc7 := checkCells_cons_sound h391_hdr h391_c7 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc8 := checkCells_cons_sound h391_hdr h391_c8 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h391_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (intervalNeg_trans hc5 (intervalNeg_trans hc6 (intervalNeg_trans hc7 (hc8)))))))))

private def p392 : LeafParams :=
  ⟨240123904, 4046848, 4153344, 0, 106496, 0, 192512, 349324, 560308, 12473, [(104857600, 112721920, 155662), (112721920, 119275520, 255183), (119275520, 124518400, 387322), (124518400, 127795200, 538806), (127795200, 129761280, 860464), (129761280, 130547712, 1295006), (130547712, 130940928, 1538982), (130940928, 131072000, 1538982)]⟩
private theorem h392_hdr : checkLeafHeader p392 = true := by decide
private theorem h392_c0 : checkCells p392 (-131072000) [((-126849536), true), ((-122627072), false), ((-114182144), false), ((-97292288), false), ((-63512576), false), (4046848, false), (4153344, false), (54505472, false), (79681536, false), (92269568, false), (98563584, false), (101710592, false)] 101710592 = true := by decide
private theorem h392_c1 : checkCells p392 101710592 [(103284096, false), (104070848, true), (104464224, false), (104857600, true), (108789760, false), (109772800, false), (110755840, false), (111738880, true), (112230400, true), (112476160, false), (112721920, true), (113541120, true)] 113541120 = true := by decide
private theorem h392_c2 : checkCells p392 113541120 [(114360320, false), (115998720, false), (116817920, false), (117637120, true), (118456320, true), (118865920, true), (119070720, false), (119275520, false), (119930880, false), (120586240, false), (121896960, false), (122552320, false)] 122552320 = true := by decide
private theorem h392_c3 : checkCells p392 122552320 [(123207680, false), (123863040, true), (124190720, true), (124354560, true), (124518400, true), (124928000, true), (125337600, false), (126156800, false), (126976000, true), (127385600, false), (127590400, false), (127692800, true)] 127692800 = true := by decide
private theorem h392_c4 : checkCells p392 127692800 [(127795200, false), (128286720, true), (128778240, false), (129269760, false), (129515520, false), (129638400, true), (129761280, true), (129957888, false), (130154496, false), (130351104, false), (130449408, true), (130498560, true)] 130498560 = true := by decide
private theorem h392_c5 : checkCells p392 130498560 [(130523136, true), (130547712, true), (130572288, true), (130596864, false), (130646016, false), (130695168, false), (130744320, false), (130793472, false), (130842624, false), (130891776, false), (130940928, false), (131006464, false)] 131006464 = true := by decide
private theorem h392_c6 : checkCells p392 131006464 [(131072000, false)] 131072000 = true := by decide
theorem s2_leaf_392 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((4046848 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((4153344 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((106496 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((192512 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h392_hdr h392_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h392_hdr h392_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h392_hdr h392_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h392_hdr h392_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h392_hdr h392_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h392_hdr h392_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc6 := checkCells_cons_sound h392_hdr h392_c6 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h392_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (intervalNeg_trans hc5 (hc6)))))))

private def p407 : LeafParams :=
  ⟨240123904, 3833856, 4259840, 638976, 851968, 0, 385024, 349833, 557173, 0, [(104857600, 112721920, 154503), (112721920, 119275520, 243925), (119275520, 124518400, 375155), (124518400, 127795200, 405156), (127795200, 129761280, 405156), (129761280, 130547712, 4031555), (130547712, 130940928, 4031555), (130940928, 131072000, 4031555)]⟩
private theorem h407_hdr : checkLeafHeader p407 = true := by decide
private theorem h407_c0 : checkCells p407 (-131072000) [((-126856192), true), ((-122640384), false), ((-114208768), false), ((-97345536), false), ((-63619072), false), (3833856, false), (4259840, false), (54558720, false), (79708160, false), (92282880, false), (98570240, false), (101713920, false)] 101713920 = true := by decide
private theorem h407_c1 : checkCells p407 101713920 [(103285760, false), (104071680, false), (104857600, true), (108789760, false), (110755840, false), (111738880, false), (112721920, true), (114360320, true), (115998720, false), (117637120, true), (118456320, false), (118865920, false)] 118865920 = true := by decide
private theorem h407_c2 : checkCells p407 118865920 [(119275520, true), (120586240, true), (121896960, false), (123207680, false), (123863040, false), (124190720, false), (124518400, true), (124723200, true), (124928000, false), (125337600, false), (126156800, true), (126976000, true)] 126976000 = true := by decide
private theorem h407_c3 : checkCells p407 126976000 [(127795200, false), (128778240, false), (129269760, false), (129331200, false), (129392640, true), (129515520, false), (129761280, false), (130547712, false), (130940928, false), (131006464, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_407 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3833856 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((4259840 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((638976 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((851968 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((385024 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h407_hdr h407_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h407_hdr h407_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h407_hdr h407_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h407_hdr h407_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h407_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (hc3))))

private def p417 : LeafParams :=
  ⟨240123904, 3833856, 4259840, 0, 425984, 1155072, 1540096, 351830, 551716, 25993, [(104857600, 112721920, 150542), (112721920, 119275520, 248155), (119275520, 124518400, 379252), (124518400, 127795200, 578446), (127795200, 129761280, 775558), (129761280, 130547712, 775558), (130547712, 130940928, 775558), (130940928, 131072000, 775558)]⟩
private theorem h417_hdr : checkLeafHeader p417 = true := by decide
private theorem h417_c0 : checkCells p417 (-131072000) [((-122640384), true), ((-114208768), false), ((-97345536), false), ((-63619072), false), (3833856, false), (4259840, false), (54558720, false), (79708160, false), (92282880, false), (98570240, false), (101713920, false), (103285760, false)] 103285760 = true := by decide
private theorem h417_c1 : checkCells p417 103285760 [(104857600, true), (108789760, false), (110755840, false), (111738880, true), (112721920, true), (114360320, false), (115998720, false), (117637120, false), (118456320, true), (119275520, true), (120586240, false), (121896960, false)] 121896960 = true := by decide
private theorem h417_c2 : checkCells p417 121896960 [(122552320, false), (123207680, true), (123863040, true), (124518400, true), (126156800, true), (126976000, true), (127385600, true), (127795200, true), (128286720, true), (128778240, false), (129269760, false), (129515520, false)] 129515520 = true := by decide
private theorem h417_c3 : checkCells p417 129515520 [(129761280, true), (129859584, true), (129957888, false), (130154496, true), (130351104, false), (130547712, false), (130744320, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_417 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3833856 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((4259840 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((425984 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((1155072 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((1540096 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h417_hdr h417_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h417_hdr h417_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h417_hdr h417_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h417_hdr h417_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h417_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (hc3))))

private def p456 : LeafParams :=
  ⟨240123904, 4739072, 4765696, 0, 212992, 0, 96256, 352061, 557924, 102, [(104857600, 112721920, 153736), (112721920, 119275520, 259763), (119275520, 124518400, 378684), (124518400, 127795200, 551958), (127795200, 129761280, 799722), (129761280, 130547712, 800283), (130547712, 130940928, 3284268), (130940928, 131072000, 12103514)]⟩
private theorem h456_hdr : checkLeafHeader p456 = true := by decide
private theorem h456_c0 : checkCells p456 (-131072000) [((-122583808), false), ((-114095616), false), ((-97119232), false), ((-63166464), false), (4739072, false), (4765696, false), (54811648, false), (79834624, false), (92346112, false), (98601856, false), (101729728, false), (103293664, false)] 103293664 = true := by decide
private theorem h456_c1 : checkCells p456 103293664 [(104857600, false), (108789760, false), (110755840, false), (111738880, false), (112721920, false), (114360320, false), (115998720, false), (117637120, false), (118456320, false), (119275520, true), (119930880, false), (120586240, false)] 120586240 = true := by decide
private theorem h456_c2 : checkCells p456 120586240 [(121896960, false), (122552320, false), (123207680, false), (123863040, true), (124190720, false), (124518400, true), (124928000, false), (125337600, false), (126156800, false), (126976000, false), (127385600, false), (127590400, false)] 127590400 = true := by decide
private theorem h456_c3 : checkCells p456 127590400 [(127795200, false), (128286720, true), (128778240, false), (129269760, false), (129515520, false), (129638400, false), (129761280, false), (129957888, true), (130154496, false), (130351104, false), (130547712, false), (130744320, false)] 130744320 = true := by decide
private theorem h456_c4 : checkCells p456 130744320 [(130940928, false), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_456 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((4739072 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((4765696 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((212992 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((96256 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h456_hdr h456_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h456_hdr h456_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h456_hdr h456_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h456_hdr h456_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h456_hdr h456_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h456_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (hc4)))))

private def p462 : LeafParams :=
  ⟨240123904, 4818944, 4845568, 0, 212992, 0, 96256, 352975, 556774, 103, [(104857600, 112721920, 156419), (112721920, 119275520, 259821), (119275520, 124518400, 379154), (124518400, 127795200, 552590), (127795200, 129761280, 800486), (129761280, 130547712, 801049), (130547712, 130940928, 3288864), (130940928, 131072000, 12110899)]⟩
private theorem h462_hdr : checkLeafHeader p462 = true := by decide
private theorem h462_c0 : checkCells p462 (-131072000) [((-122578816), false), ((-114085632), false), ((-97099264), false), ((-63126528), false), (4818944, false), (4845568, false), (54851584, false), (79854592, false), (92356096, false), (98606848, false), (101732224, false), (103294912, false)] 103294912 = true := by decide
private theorem h462_c1 : checkCells p462 103294912 [(104857600, false), (108789760, false), (110755840, false), (111738880, false), (112721920, false), (114360320, false), (115998720, false), (117637120, false), (118456320, false), (119275520, true), (119930880, false), (120586240, false)] 120586240 = true := by decide
private theorem h462_c2 : checkCells p462 120586240 [(121896960, false), (122552320, false), (123207680, false), (123863040, false), (124190720, false), (124518400, true), (124928000, false), (125337600, false), (126156800, false), (126976000, false), (127385600, false), (127590400, false)] 127590400 = true := by decide
private theorem h462_c3 : checkCells p462 127590400 [(127795200, false), (128286720, false), (128778240, false), (129269760, false), (129515520, false), (129761280, true), (129957888, false), (130154496, false), (130351104, false), (130547712, false), (130744320, false), (130940928, false)] 130940928 = true := by decide
private theorem h462_c4 : checkCells p462 130940928 [(131072000, true)] 131072000 = true := by decide
theorem s2_leaf_462 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((4818944 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((4845568 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((212992 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((96256 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h462_hdr h462_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h462_hdr h462_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h462_hdr h462_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h462_hdr h462_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h462_hdr h462_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h462_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (hc4)))))

private def p499 : LeafParams :=
  ⟨240123904, 4259840, 5111808, 1277952, 1703936, 770048, 1540096, 380086, 507272, 43086, [(91750400, 104857600, 51660), (104857600, 112721920, 175359), (112721920, 119275520, 263526), (119275520, 124518400, 370048), (124518400, 127795200, 486144), (127795200, 129761280, 549457), (129761280, 130547712, 549457), (130547712, 130940928, 549457), (130940928, 131072000, 549457)]⟩
private theorem h499_hdr : checkLeafHeader p499 = true := by decide
private theorem h499_c0 : checkCells p499 (-131072000) [((-122613760), true), ((-114155520), false), ((-97239040), false), ((-63406080), false), (4259840, false), (5111808, false), (48431104, false), (70090752, false), (91750400, false), (98304000, false), (101580800, false), (104857600, true)] 104857600 = true := by decide
private theorem h499_c1 : checkCells p499 104857600 [(108789760, true), (110755840, false), (112721920, true), (114360320, true), (115998720, false), (117637120, false), (119275520, true), (120586240, false), (121896960, false), (123207680, true), (123863040, true), (124518400, true)] 124518400 = true := by decide
private theorem h499_c2 : checkCells p499 124518400 [(125337600, true), (126156800, false), (126976000, true), (127385600, true), (127795200, true), (128286720, true), (128778240, true), (129269760, true), (129761280, true), (130154496, true), (130547712, true), (130940928, true)] 130940928 = true := by decide
private theorem h499_c3 : checkCells p499 130940928 [(131072000, false)] 131072000 = true := by decide
theorem s2_leaf_499 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((4259840 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((5111808 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((1277952 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((1703936 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((770048 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((1540096 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h499_hdr h499_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h499_hdr h499_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h499_hdr h499_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h499_hdr h499_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h499_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (hc3))))

private def p576 : LeafParams :=
  ⟨240123904, 6815744, 8519680, 1703936, 3407872, 1540096, 3080192, 403580, 468840, 64758, [(91750400, 104857600, 62562), (104857600, 112721920, 183340), (112721920, 119275520, 264168), (119275520, 124518400, 337594), (124518400, 127795200, 377071), (127795200, 129761280, 377071), (129761280, 130547712, 377071), (130547712, 130940928, 377071), (130940928, 131072000, 377071)]⟩
private theorem h576_hdr : checkLeafHeader p576 = true := by decide
private theorem h576_c0 : checkCells p576 (-131072000) [((-113836032), true), ((-96600064), false), ((-62128128), false), (6815744, false), (8519680, false), (50135040, false), (70942720, false), (91750400, false), (98304000, false), (101580800, false), (104857600, true), (108789760, true)] 108789760 = true := by decide
private theorem h576_c1 : checkCells p576 108789760 [(112721920, true), (115998720, true), (119275520, true), (120586240, true), (121896960, true), (124518400, true), (126156800, true), (127795200, true), (128778240, true), (129761280, false), (130547712, false), (130940928, false)] 130940928 = true := by decide
private theorem h576_c2 : checkCells p576 130940928 [(131072000, false)] 131072000 = true := by decide
theorem s2_leaf_576 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((6815744 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((8519680 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((1703936 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((3407872 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((1540096 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((3080192 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h576_hdr h576_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h576_hdr h576_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h576_hdr h576_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h576_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (hc2)))

private def p582 : LeafParams :=
  ⟨240123904, 6815744, 8519680, 1703936, 3407872, 3080192, 6160384, 399375, 469081, 66213, [(91750400, 104857600, 43037), (104857600, 112721920, 210107), (112721920, 119275520, 299233), (119275520, 124518400, 371776), (124518400, 127795200, 371776), (127795200, 129761280, 371776), (129761280, 130547712, 371776), (130547712, 130940928, 371776), (130940928, 131072000, 371776)]⟩
private theorem h582_hdr : checkLeafHeader p582 = true := by decide
private theorem h582_c0 : checkCells p582 (-131072000) [((-113836032), true), ((-96600064), false), ((-62128128), false), (6815744, false), (8519680, false), (50135040, false), (70942720, false), (91750400, false), (98304000, false), (104857600, true), (108789760, true), (112721920, false)] 112721920 = true := by decide
private theorem h582_c1 : checkCells p582 112721920 [(115998720, true), (119275520, true), (121896960, false), (124518400, true), (126156800, true), (127795200, true), (128778240, true), (129761280, false), (130547712, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_582 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((6815744 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((8519680 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((1703936 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((3407872 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((3080192 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((6160384 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h582_hdr h582_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h582_hdr h582_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h582_hdr hbR (intervalNeg_trans hc0 (hc1))

private def p583 : LeafParams :=
  ⟨240123904, 8519680, 10223616, 0, 3407872, 3080192, 6160384, 397924, 475474, 77754, [(91750400, 104857600, 20230), (104857600, 112721920, 184054), (112721920, 119275520, 240617), (119275520, 124518400, 263903), (124518400, 127795200, 263903), (127795200, 129761280, 263903), (129761280, 130547712, 263903), (130547712, 130940928, 263903), (130940928, 131072000, 263903)]⟩
private theorem h583_hdr : checkLeafHeader p583 = true := by decide
private theorem h583_c0 : checkCells p583 (-131072000) [((-113623040), true), ((-96174080), true), ((-61276160), false), (8519680, false), (10223616, false), (50987008, false), (71368704, false), (91750400, false), (98304000, false), (101580800, true), (104857600, true), (105840640, true)] 105840640 = true := by decide
private theorem h583_c1 : checkCells p583 105840640 [(106823680, true), (108789760, true), (112721920, true), (114360320, true), (115998720, true), (117637120, true), (119275520, true), (120586240, true), (121896960, true), (123207680, true), (124518400, true), (125337600, true)] 125337600 = true := by decide
private theorem h583_c2 : checkCells p583 125337600 [(126156800, true), (126976000, true), (127795200, true), (128778240, false), (129761280, false), (130547712, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_583 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((8519680 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((10223616 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((3407872 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((3080192 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((6160384 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h583_hdr h583_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h583_hdr h583_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h583_hdr h583_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h583_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (hc2)))

private def p607 : LeafParams :=
  ⟨240123904, 27262976, 40894464, 13631488, 27262976, 0, 6160384, 362475, 494630, 142895, []⟩
private theorem h607_hdr : checkLeafHeader p607 = true := by decide
private theorem h607_c0 : checkCells p607 (-131072000) [((-51904512), true), ((-12320768), false), (27262976, false), (40894464, false), (85983232, false), (108527616, false), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_607 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((27262976 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((40894464 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((13631488 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((27262976 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((6160384 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h607_hdr h607_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h607_hdr hbR (hc0)

private def p622 : LeafParams :=
  ⟨240123904, 54525952, 68157440, 27262976, 40894464, 0, 6160384, 393395, 487661, 118945, []⟩
private theorem h622_hdr : checkLeafHeader p622 = true := by decide
private theorem h622_c0 : checkCells p622 (-131072000) [((-84672512), false), ((-38273024), false), (8126464, false), (54525952, false), (68157440, false), (99614720, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_622 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((54525952 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((68157440 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((27262976 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((40894464 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((6160384 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h622_hdr h622_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h622_hdr hbR (hc0)

end Erdos1038.Stage2Cert14
