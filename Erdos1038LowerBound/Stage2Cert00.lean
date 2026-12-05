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
# Stage 2 Pure-Kernel Leaf Certificates — Shard 00

Verifies 26 Stage-2 leaves (1401 adaptive `t`-cells) using pure-kernel `by decide`.
-/

@[expose] public section

open scoped Real
open Polynomial Erdos1038.Canonical Erdos1038.CellEval

namespace Erdos1038.Stage2Cert00

private def p5 : LeafParams :=
  ⟨240123904, 0, 851968, 851968, 1703936, 770048, 1540096, 216474, 725636, 33431, [(119275520, 124518400, 188904), (124518400, 127795200, 310094), (127795200, 129761280, 366016), (129761280, 130547712, 366016), (130547712, 130940928, 366016), (130940928, 131072000, 366016)]⟩
private theorem h5_hdr : checkLeafHeader p5 = true := by decide
private theorem h5_c0 : checkCells p5 (-131072000) [((-126976000), true), ((-122880000), false), ((-114688000), false), ((-98304000), false), ((-65536000), false), (0, false), (851968, false), (60063744, false), (89669632, false), (104472576, false), (111874048, false), (115574784, false)] 115574784 = true := by decide
private theorem h5_c1 : checkCells p5 115574784 [(117425152, false), (119275520, true), (121896960, false), (123207680, true), (123863040, true), (124190720, true), (124518400, true), (125337600, true), (126156800, false), (126976000, true), (127385600, true), (127590400, true)] 127590400 = true := by decide
private theorem h5_c2 : checkCells p5 127590400 [(127795200, true), (128040960, true), (128286720, true), (128778240, true), (129024000, true), (129269760, true), (129515520, true), (129638400, true), (129761280, true), (129859584, true), (129957888, true), (130154496, true)] 130154496 = true := by decide
private theorem h5_c3 : checkCells p5 130154496 [(130351104, true), (130547712, false), (130744320, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_5 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((851968 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((851968 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((1703936 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((770048 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((1540096 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h5_hdr h5_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h5_hdr h5_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h5_hdr h5_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h5_hdr h5_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h5_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (hc3))))

private def p59 : LeafParams :=
  ⟨240123904, 2236416, 2342912, 0, 212992, 0, 192512, 279022, 653326, 9251, [(112721920, 119275520, 171504), (119275520, 124518400, 293588), (124518400, 127795200, 483476), (127795200, 129761280, 599146), (129761280, 130547712, 878654), (130547712, 130940928, 2933862), (130940928, 131072000, 2933862)]⟩
private theorem h59_hdr : checkLeafHeader p59 = true := by decide
private theorem h59_c0 : checkCells p59 (-131072000) [((-126906112), true), ((-122740224), false), ((-114408448), false), ((-97744896), false), ((-64417792), false), (2236416, false), (2342912, false), (57532416, false), (85127168, false), (98924544, false), (105823232, false), (109272576, false)] 109272576 = true := by decide
private theorem h59_c1 : checkCells p59 109272576 [(110997248, false), (111428416, false), (111859584, true), (112075168, true), (112290752, true), (112506336, false), (112721920, true), (115998720, false), (116817920, false), (117637120, true), (118046720, true), (118456320, true)] 118456320 = true := by decide
private theorem h59_c2 : checkCells p59 118456320 [(118865920, true), (119070720, true), (119275520, true), (119930880, true), (120586240, false), (121896960, false), (122552320, true), (122880000, true), (123207680, true), (123535360, true), (123699200, true), (123863040, true)] 123863040 = true := by decide
private theorem h59_c3 : checkCells p59 123863040 [(124190720, true), (124272640, false), (124354560, true), (124518400, true), (124928000, false), (125337600, false), (126156800, false), (126976000, false), (127385600, false), (127590400, false), (127692800, true), (127795200, true)] 127795200 = true := by decide
private theorem h59_c4 : checkCells p59 127795200 [(127918080, true), (128040960, false), (128286720, false), (128532480, true), (128778240, true), (129024000, true), (129269760, true), (129515520, true), (129546240, false), (129576960, true), (129638400, true), (129761280, false)] 129761280 = true := by decide
private theorem h59_c5 : checkCells p59 129761280 [(129957888, false), (130154496, false), (130351104, false), (130400256, true), (130449408, false), (130547712, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_59 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((2236416 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((2342912 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((212992 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((192512 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h59_hdr h59_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h59_hdr h59_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h59_hdr h59_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h59_hdr h59_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h59_hdr h59_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h59_hdr h59_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h59_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p76 : LeafParams :=
  ⟨240123904, 2342912, 2555904, 425984, 638976, 192512, 385024, 280235, 650452, 406, [(112721920, 119275520, 157068), (119275520, 124518400, 301802), (124518400, 127795200, 340679), (127795200, 129761280, 340679), (129761280, 130547712, 3535488), (130547712, 130940928, 3535488), (130940928, 131072000, 3535488)]⟩
private theorem h76_hdr : checkLeafHeader p76 = true := by decide
private theorem h76_c0 : checkCells p76 (-131072000) [((-126902784), true), ((-122733568), false), ((-114395136), false), ((-97718272), false), ((-64364544), false), (2342912, false), (2555904, false), (57638912, false), (85180416, false), (98951168, false), (105836544, false), (109279232, false)] 109279232 = true := by decide
private theorem h76_c1 : checkCells p76 109279232 [(111000576, false), (112721920, true), (115998720, false), (117637120, false), (118456320, false), (118865920, false), (119275520, false), (120586240, false), (121896960, false), (123207680, false), (123863040, false), (124190720, false)] 124190720 = true := by decide
private theorem h76_c2 : checkCells p76 124190720 [(124354560, false), (124518400, false), (124723200, false), (124928000, false), (125337600, false), (126156800, true), (126976000, true), (127795200, false), (128778240, false), (129269760, false), (129331200, false), (129361920, false)] 129361920 = true := by decide
private theorem h76_c3 : checkCells p76 129361920 [(129392640, false), (129515520, false), (129761280, false), (130547712, false), (130940928, false), (131006464, false), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_76 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((2342912 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((2555904 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((425984 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((638976 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((192512 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((385024 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h76_hdr h76_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h76_hdr h76_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h76_hdr h76_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h76_hdr h76_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h76_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (hc3))))

private def p102 : LeafParams :=
  ⟨240123904, 2555904, 2662400, 0, 106496, 0, 192512, 280118, 652894, 11098, [(112721920, 119275520, 167533), (119275520, 124518400, 311221), (124518400, 127795200, 458189), (127795200, 129761280, 752601), (129761280, 130547712, 1144027), (130547712, 130940928, 1363905), (130940928, 131072000, 1363905)]⟩
private theorem h102_hdr : checkLeafHeader p102 = true := by decide
private theorem h102_c0 : checkCells p102 (-131072000) [((-126896128), true), ((-122720256), false), ((-114368512), false), ((-97665024), false), ((-64258048), false), (2555904, false), (2662400, false), (57692160, false), (85207040, false), (98964480, false), (105843200, false), (109282560, false)] 109282560 = true := by decide
private theorem h102_c1 : checkCells p102 109282560 [(111002240, false), (111432160, false), (111647120, true), (111754600, true), (111862080, true), (111969560, true), (112077040, true), (112292000, true), (112506960, false), (112721920, true), (115998720, true), (116817920, false)] 116817920 = true := by decide
private theorem h102_c2 : checkCells p102 116817920 [(117637120, true), (118456320, true), (118865920, true), (119070720, false), (119275520, false), (120586240, true), (121896960, false), (123207680, true), (123863040, true), (124190720, false), (124272640, false), (124354560, true)] 124354560 = true := by decide
private theorem h102_c3 : checkCells p102 124354560 [(124518400, true), (124928000, true), (125337600, false), (126156800, false), (126976000, true), (127385600, false), (127590400, false), (127692800, true), (127795200, false), (128286720, true), (128778240, false), (129269760, false)] 129269760 = true := by decide
private theorem h102_c4 : checkCells p102 129269760 [(129515520, false), (129638400, true), (129761280, true), (129957888, false), (130154496, false), (130351104, false), (130449408, true), (130498560, true), (130523136, true), (130547712, true), (130572288, true), (130596864, false)] 130596864 = true := by decide
private theorem h102_c5 : checkCells p102 130596864 [(130646016, false), (130695168, false), (130744320, false), (130793472, false), (130842624, false), (130891776, false), (130940928, false), (131006464, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_102 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((2555904 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((2662400 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((106496 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((192512 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h102_hdr h102_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h102_hdr h102_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h102_hdr h102_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h102_hdr h102_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h102_hdr h102_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h102_hdr h102_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h102_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p113 : LeafParams :=
  ⟨240123904, 2875392, 2981888, 0, 106496, 96256, 192512, 304998, 619249, 11612, [(104857600, 112721920, 57370), (112721920, 119275520, 201855), (119275520, 124518400, 339566), (124518400, 127795200, 488351), (127795200, 129761280, 792953), (129761280, 130547712, 1200494), (130547712, 130940928, 1429377), (130940928, 131072000, 1429377)]⟩
private theorem h113_hdr : checkLeafHeader p113 = true := by decide
private theorem h113_c0 : checkCells p113 (-131072000) [((-126886144), true), ((-122700288), false), ((-114328576), false), ((-97585152), false), ((-64098304), false), (2875392, false), (2981888, false), (53919744, false), (79388672, false), (92123136, false), (104857600, false), (108789760, false)] 108789760 = true := by decide
private theorem h113_c1 : checkCells p113 108789760 [(110755840, false), (111247360, false), (111738880, true), (112230400, true), (112476160, false), (112599040, true), (112721920, false), (114360320, false), (115998720, false), (116817920, false), (117637120, true), (118456320, true)] 118456320 = true := by decide
private theorem h113_c2 : checkCells p113 118456320 [(118865920, false), (119070720, false), (119275520, false), (119930880, false), (120586240, false), (121896960, false), (122552320, false), (123207680, false), (123863040, true), (124190720, false), (124272640, false), (124354560, true)] 124354560 = true := by decide
private theorem h113_c3 : checkCells p113 124354560 [(124518400, true), (124928000, true), (125337600, false), (126156800, false), (126566400, false), (126976000, false), (127385600, false), (127590400, false), (127692800, true), (127795200, false), (128286720, true), (128778240, false)] 128778240 = true := by decide
private theorem h113_c4 : checkCells p113 128778240 [(129269760, false), (129515520, false), (129638400, true), (129761280, true), (129957888, false), (130154496, false), (130351104, false), (130449408, true), (130498560, true), (130523136, true), (130535424, true), (130547712, true)] 130547712 = true := by decide
private theorem h113_c5 : checkCells p113 130547712 [(130572288, true), (130596864, false), (130646016, false), (130695168, false), (130744320, false), (130793472, false), (130842624, false), (130891776, false), (130940928, false), (131006464, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_113 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((2875392 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((2981888 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((106496 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((96256 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((192512 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h113_hdr h113_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h113_hdr h113_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h113_hdr h113_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h113_hdr h113_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h113_hdr h113_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h113_hdr h113_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h113_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p145 : LeafParams :=
  ⟨240123904, 3061760, 3075072, 0, 106496, 0, 48128, 343230, 567342, 50, [(104857600, 112721920, 156060), (112721920, 119275520, 259707), (119275520, 124518400, 385034), (124518400, 127795200, 566489), (127795200, 129761280, 822932), (129761280, 130547712, 1329511), (130547712, 130940928, 1499862), (130940928, 131072000, 12645516)]⟩
private theorem h145_hdr : checkLeafHeader p145 = true := by decide
private theorem h145_c0 : checkCells p145 (-131072000) [((-126880320), false), ((-122688640), false), ((-114305280), false), ((-97538560), false), ((-64005120), false), (3061760, false), (3075072, false), (53966336, false), (79411968, false), (92134784, false), (98496192, false), (101676896, false)] 101676896 = true := by decide
private theorem h145_c1 : checkCells p145 101676896 [(103267248, false), (104062424, false), (104460012, false), (104857600, false), (108789760, false), (110755840, false), (111738880, false), (112230400, false), (112721920, false), (114360320, false), (115998720, false), (116817920, false)] 116817920 = true := by decide
private theorem h145_c2 : checkCells p145 116817920 [(117637120, false), (118456320, false), (118865920, false), (119275520, false), (119930880, false), (120586240, false), (121896960, false), (122552320, false), (123207680, false), (123535360, false), (123863040, false), (124190720, false)] 124190720 = true := by decide
private theorem h145_c3 : checkCells p145 124190720 [(124518400, true), (124928000, false), (125337600, false), (126156800, false), (126566400, false), (126976000, false), (127385600, false), (127590400, false), (127692800, false), (127795200, false), (128040960, false), (128286720, false)] 128286720 = true := by decide
private theorem h145_c4 : checkCells p145 128286720 [(128778240, false), (129024000, false), (129269760, true), (129392640, true), (129515520, true), (129638400, true), (129699840, false), (129761280, false), (129957888, false), (130154496, false), (130351104, false), (130547712, false)] 130547712 = true := by decide
private theorem h145_c5 : checkCells p145 130547712 [(130744320, false), (130842624, false), (130891776, false), (130916352, true), (130940928, false), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_145 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3061760 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3075072 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((106496 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((48128 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h145_hdr h145_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h145_hdr h145_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h145_hdr h145_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h145_hdr h145_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h145_hdr h145_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h145_hdr h145_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h145_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p193 : LeafParams :=
  ⟨240123904, 3314688, 3328000, 0, 106496, 0, 48128, 344333, 566299, 50, [(104857600, 112721920, 155503), (112721920, 119275520, 258713), (119275520, 124518400, 386304), (124518400, 127795200, 565733), (127795200, 129761280, 822608), (129761280, 130547712, 1329268), (130547712, 130940928, 1499605), (130940928, 131072000, 12643128)]⟩
private theorem h193_hdr : checkLeafHeader p193 = true := by decide
private theorem h193_c0 : checkCells p193 (-131072000) [((-126872416), false), ((-122672832), false), ((-114273664), false), ((-97475328), false), ((-63878656), false), (3314688, false), (3328000, false), (54092800, false), (79475200, false), (92166400, false), (98512000, false), (101684800, false)] 101684800 = true := by decide
private theorem h193_c1 : checkCells p193 101684800 [(103271200, false), (104064400, false), (104857600, true), (108789760, false), (110755840, false), (111738880, false), (112230400, false), (112721920, false), (114360320, false), (115998720, false), (116817920, false), (117637120, false)] 117637120 = true := by decide
private theorem h193_c2 : checkCells p193 117637120 [(118456320, false), (118865920, false), (119275520, false), (119930880, false), (120586240, false), (121896960, false), (122552320, false), (123207680, false), (123863040, false), (124190720, false), (124518400, false), (124928000, false)] 124928000 = true := by decide
private theorem h193_c3 : checkCells p193 124928000 [(125337600, false), (126156800, false), (126566400, false), (126976000, false), (127385600, false), (127590400, false), (127795200, true), (128040960, false), (128286720, false), (128778240, false), (129024000, false), (129269760, false)] 129269760 = true := by decide
private theorem h193_c4 : checkCells p193 129269760 [(129392640, false), (129515520, false), (129638400, false), (129699840, false), (129761280, false), (129957888, false), (130154496, false), (130351104, false), (130547712, false), (130744320, false), (130842624, false), (130891776, false)] 130891776 = true := by decide
private theorem h193_c5 : checkCells p193 130891776 [(130916352, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_193 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3314688 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3328000 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((106496 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((48128 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h193_hdr h193_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h193_hdr h193_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h193_hdr h193_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h193_hdr h193_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h193_hdr h193_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h193_hdr h193_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h193_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p223 : LeafParams :=
  ⟨240123904, 2981888, 3088384, 0, 212992, 481280, 577536, 343875, 564206, 17918, [(104857600, 112721920, 151936), (112721920, 119275520, 253202), (119275520, 124518400, 371741), (124518400, 127795200, 548422), (127795200, 129761280, 845344), (129761280, 130547712, 1096541), (130547712, 130940928, 1096541), (130940928, 131072000, 1096541)]⟩
private theorem h223_hdr : checkLeafHeader p223 = true := by decide
private theorem h223_c0 : checkCells p223 (-131072000) [((-126882816), true), ((-122693632), false), ((-114315264), false), ((-97558528), false), ((-64045056), false), (2981888, false), (3088384, false), (53972992, false), (79415296, false), (92136448, false), (98497024, false), (101677312, false)] 101677312 = true := by decide
private theorem h223_c1 : checkCells p223 101677312 [(103267456, false), (104062528, false), (104857600, true), (108789760, false), (110755840, false), (111738880, false), (112230400, true), (112721920, true), (114360320, true), (115998720, false), (117637120, false), (118456320, false)] 118456320 = true := by decide
private theorem h223_c2 : checkCells p223 118456320 [(118865920, true), (119275520, true), (119930880, false), (120586240, false), (121896960, false), (123207680, false), (123863040, false), (124190720, true), (124518400, false), (125337600, false), (126156800, false), (126976000, false)] 126976000 = true := by decide
private theorem h223_c3 : checkCells p223 126976000 [(127180800, false), (127385600, true), (127590400, false), (127795200, false), (128286720, false), (128778240, false), (129024000, false), (129269760, true), (129392640, true), (129454080, true), (129515520, true), (129530880, true)] 129530880 = true := by decide
private theorem h223_c4 : checkCells p223 129530880 [(129546240, true), (129553920, true), (129561600, true), (129569280, true), (129576960, true), (129584640, true), (129592320, true), (129607680, true), (129623040, true), (129638400, true), (129669120, true), (129699840, true)] 129699840 = true := by decide
private theorem h223_c5 : checkCells p223 129699840 [(129730560, true), (129761280, true), (129810432, true), (129859584, false), (129957888, false), (130154496, false), (130351104, true), (130449408, false), (130498560, false), (130547712, false), (130596864, false), (130646016, false)] 130646016 = true := by decide
private theorem h223_c6 : checkCells p223 130646016 [(130744320, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_223 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((2981888 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3088384 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((212992 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((481280 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((577536 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h223_hdr h223_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h223_hdr h223_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h223_hdr h223_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h223_hdr h223_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h223_hdr h223_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h223_hdr h223_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc6 := checkCells_cons_sound h223_hdr h223_c6 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h223_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (intervalNeg_trans hc5 (hc6)))))))

private def p229 : LeafParams :=
  ⟨240123904, 2981888, 3194880, 212992, 425984, 385024, 577536, 344392, 563005, 20997, [(104857600, 112721920, 151049), (112721920, 119275520, 251008), (119275520, 124518400, 367537), (124518400, 127795200, 532076), (127795200, 129761280, 798242), (129761280, 130547712, 1001544), (130547712, 130940928, 1001544), (130940928, 131072000, 1001544)]⟩
private theorem h229_hdr : checkLeafHeader p229 = true := by decide
private theorem h229_c0 : checkCells p229 (-131072000) [((-126882816), true), ((-122693632), false), ((-114315264), false), ((-97558528), false), ((-64045056), false), (2981888, false), (3194880, false), (54026240, false), (79441920, false), (92149760, false), (98503680, false), (101680640, false)] 101680640 = true := by decide
private theorem h229_c1 : checkCells p229 101680640 [(103269120, false), (104063360, false), (104460480, true), (104857600, true), (108789760, false), (110755840, false), (111738880, false), (111984640, false), (112230400, true), (112721920, true), (113541120, false), (114360320, false)] 114360320 = true := by decide
private theorem h229_c2 : checkCells p229 114360320 [(115998720, false), (117637120, false), (118456320, false), (118661120, false), (118865920, true), (119275520, true), (119930880, false), (120586240, false), (121896960, false), (123207680, false), (123863040, false), (124190720, true)] 124190720 = true := by decide
private theorem h229_c3 : checkCells p229 124190720 [(124518400, true), (125337600, true), (126156800, false), (126976000, false), (127180800, false), (127385600, true), (127590400, true), (127795200, false), (128286720, false), (128778240, false), (129269760, true), (129515520, true)] 129515520 = true := by decide
private theorem h229_c4 : checkCells p229 129515520 [(129638400, true), (129761280, true), (129859584, true), (129957888, false), (130154496, false), (130351104, true), (130449408, true), (130547712, true), (130572288, true), (130596864, false), (130646016, true), (130695168, false)] 130695168 = true := by decide
private theorem h229_c5 : checkCells p229 130695168 [(130744320, false), (130842624, false), (130940928, false), (131006464, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_229 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((2981888 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3194880 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((212992 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((425984 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((385024 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((577536 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h229_hdr h229_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h229_hdr h229_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h229_hdr h229_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h229_hdr h229_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h229_hdr h229_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h229_hdr h229_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h229_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p327 : LeafParams :=
  ⟨240123904, 1703936, 3407872, 3407872, 5111808, 0, 1540096, 344629, 552009, 0, [(104857600, 112721920, 136987), (112721920, 119275520, 148952), (119275520, 124518400, 148952), (124518400, 127795200, 533805), (127795200, 129761280, 2735687), (129761280, 130547712, 2735687), (130547712, 130940928, 2735687), (130940928, 131072000, 2735687)]⟩
private theorem h327_hdr : checkLeafHeader p327 = true := by decide
private theorem h327_c0 : checkCells p327 (-131072000) [((-122773504), true), ((-114475008), false), ((-97878016), false), ((-64684032), false), (1703936, false), (3407872, false), (54132736, false), (79495168, false), (92176384, false), (98516992, false), (101687296, false), (104857600, true)] 104857600 = true := by decide
private theorem h327_c1 : checkCells p327 104857600 [(108789760, false), (110755840, false), (112721920, true), (114360320, true), (115998720, true), (119275520, true), (121896960, false), (124518400, false), (126156800, false), (126566400, true), (126976000, false), (127795200, false)] 127795200 = true := by decide
private theorem h327_c2 : checkCells p327 127795200 [(129761280, false), (130547712, false), (130940928, false), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_327 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((1703936 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3407872 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((3407872 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((5111808 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((1540096 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h327_hdr h327_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h327_hdr h327_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h327_hdr h327_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h327_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (hc2)))

private def p343 : LeafParams :=
  ⟨240123904, 3461120, 3474432, 0, 106496, 0, 48128, 344859, 565851, 50, [(104857600, 112721920, 154872), (112721920, 119275520, 258154), (119275520, 124518400, 386566), (124518400, 127795200, 565304), (127795200, 129761280, 822293), (129761280, 130547712, 1328899), (130547712, 130940928, 1499206), (130940928, 131072000, 12639645)]⟩
private theorem h343_hdr : checkLeafHeader p343 = true := by decide
private theorem h343_c0 : checkCells p343 (-131072000) [((-126867840), false), ((-122663680), false), ((-114255360), false), ((-97438720), false), ((-63805440), false), (3461120, false), (3474432, false), (54166016, false), (79511808, false), (92184704, false), (98521152, false), (101689376, false)] 101689376 = true := by decide
private theorem h343_c1 : checkCells p343 101689376 [(103273488, false), (104857600, false), (108789760, false), (110755840, false), (111738880, false), (112230400, false), (112721920, false), (114360320, false), (115998720, false), (116817920, false), (117637120, false), (118456320, false)] 118456320 = true := by decide
private theorem h343_c2 : checkCells p343 118456320 [(118865920, false), (119275520, false), (119930880, false), (120586240, false), (121896960, false), (122552320, false), (123207680, false), (123863040, false), (124190720, false), (124518400, false), (124928000, false), (125337600, false)] 125337600 = true := by decide
private theorem h343_c3 : checkCells p343 125337600 [(126156800, false), (126976000, true), (127385600, false), (127590400, false), (127795200, false), (128040960, false), (128286720, false), (128778240, false), (129024000, false), (129269760, false), (129392640, false), (129515520, false)] 129515520 = true := by decide
private theorem h343_c4 : checkCells p343 129515520 [(129638400, false), (129699840, false), (129761280, false), (129957888, false), (130154496, false), (130351104, false), (130547712, false), (130744320, false), (130842624, false), (130891776, false), (130916352, false), (130940928, false)] 130940928 = true := by decide
private theorem h343_c5 : checkCells p343 130940928 [(131072000, false)] 131072000 = true := by decide
theorem s2_leaf_343 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3461120 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3474432 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((106496 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((48128 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h343_hdr h343_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h343_hdr h343_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h343_hdr h343_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h343_hdr h343_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h343_hdr h343_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h343_hdr h343_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h343_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p378 : LeafParams :=
  ⟨240123904, 3407872, 3620864, 425984, 638976, 0, 192512, 346268, 562694, 0, [(104857600, 112721920, 154533), (112721920, 119275520, 258930), (119275520, 124518400, 366952), (124518400, 127795200, 560995), (127795200, 129761280, 608378), (129761280, 130547712, 839628), (130547712, 130940928, 6488300), (130940928, 131072000, 6488300)]⟩
private theorem h378_hdr : checkLeafHeader p378 = true := by decide
private theorem h378_c0 : checkCells p378 (-131072000) [((-122667008), true), ((-114262016), false), ((-97452032), false), ((-63832064), false), (3407872, false), (3620864, false), (54239232, false), (79548416, false), (92203008, false), (98530304, false), (101693952, false), (103275776, false)] 103275776 = true := by decide
private theorem h378_c1 : checkCells p378 103275776 [(104066688, false), (104857600, true), (108789760, false), (110755840, false), (111738880, false), (112721920, true), (114360320, false), (115998720, false), (117637120, false), (118456320, false), (119275520, true), (119930880, false)] 119930880 = true := by decide
private theorem h378_c2 : checkCells p378 119930880 [(120586240, false), (121896960, false), (123207680, true), (123863040, false), (124190720, false), (124518400, false), (125337600, false), (126156800, false), (126976000, false), (127385600, false), (127590400, false), (127795200, false)] 127795200 = true := by decide
private theorem h378_c3 : checkCells p378 127795200 [(128040960, false), (128286720, false), (128778240, false), (129269760, false), (129761280, false), (130154496, false), (130351104, false), (130449408, false), (130547712, false), (130940928, false), (131006464, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_378 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3407872 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3620864 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((425984 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((638976 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((192512 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h378_hdr h378_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h378_hdr h378_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h378_hdr h378_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h378_hdr h378_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h378_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (hc3))))

private def p388 : LeafParams :=
  ⟨240123904, 3833856, 3940352, 0, 106496, 0, 192512, 347968, 561789, 12463, [(104857600, 112721920, 155028), (112721920, 119275520, 254736), (119275520, 124518400, 386866), (124518400, 127795200, 538274), (127795200, 129761280, 859706), (129761280, 130547712, 1293917), (130547712, 130940928, 1537707), (130940928, 131072000, 1537707)]⟩
private theorem h388_hdr : checkLeafHeader p388 = true := by decide
private theorem h388_c0 : checkCells p388 (-131072000) [((-126856192), true), ((-122640384), false), ((-114208768), false), ((-97345536), false), ((-63619072), false), (3833856, false), (3940352, false), (54398976, false), (79628288, false), (92242944, false), (98550272, false), (101703936, false)] 101703936 = true := by decide
private theorem h388_c1 : checkCells p388 101703936 [(103280768, false), (103674976, false), (104069184, false), (104463392, false), (104857600, true), (108789760, false), (109772800, false), (110755840, true), (111247360, true), (111738880, true), (112230400, true), (112476160, true)] 112476160 = true := by decide
private theorem h388_c2 : checkCells p388 112476160 [(112721920, true), (113541120, true), (114360320, false), (115998720, false), (116817920, false), (117637120, true), (118046720, true), (118456320, true), (118865920, true), (119070720, false), (119275520, true), (119930880, true)] 119930880 = true := by decide
private theorem h388_c3 : checkCells p388 119930880 [(120586240, false), (121896960, false), (122552320, false), (123207680, false), (123863040, true), (124190720, true), (124272640, false), (124354560, true), (124518400, true), (124928000, true), (125337600, false), (126156800, false)] 126156800 = true := by decide
private theorem h388_c4 : checkCells p388 126156800 [(126566400, false), (126976000, false), (127385600, true), (127590400, false), (127692800, true), (127795200, false), (128286720, true), (128778240, false), (129269760, false), (129515520, false), (129576960, true), (129638400, true)] 129638400 = true := by decide
private theorem h388_c5 : checkCells p388 129638400 [(129761280, true), (129957888, true), (130154496, false), (130351104, false), (130449408, true), (130498560, true), (130523136, true), (130535424, true), (130547712, true), (130560000, true), (130572288, true), (130596864, true)] 130596864 = true := by decide
private theorem h388_c6 : checkCells p388 130596864 [(130646016, true), (130695168, true), (130744320, true), (130768896, true), (130793472, true), (130818048, true), (130842624, false), (130891776, false), (130940928, false), (131006464, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_388 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3833856 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3940352 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((106496 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((192512 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h388_hdr h388_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h388_hdr h388_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h388_hdr h388_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h388_hdr h388_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h388_hdr h388_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h388_hdr h388_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc6 := checkCells_cons_sound h388_hdr h388_c6 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h388_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (intervalNeg_trans hc5 (hc6)))))))

private def p416 : LeafParams :=
  ⟨240123904, 3833856, 4259840, 0, 425984, 770048, 1155072, 350961, 554038, 25610, [(104857600, 112721920, 150843), (112721920, 119275520, 248602), (119275520, 124518400, 372247), (124518400, 127795200, 559868), (127795200, 129761280, 760940), (129761280, 130547712, 760940), (130547712, 130940928, 760940), (130940928, 131072000, 760940)]⟩
private theorem h416_hdr : checkLeafHeader p416 = true := by decide
private theorem h416_c0 : checkCells p416 (-131072000) [((-130545024), true), ((-130018048), true), ((-128964096), true), ((-126856192), false), ((-122640384), false), ((-114208768), false), ((-97345536), false), ((-63619072), false), (3833856, false), (4259840, false), (54558720, false), (79708160, false)] 79708160 = true := by decide
private theorem h416_c1 : checkCells p416 79708160 [(92282880, false), (98570240, false), (101713920, false), (103285760, false), (103678720, false), (103875200, true), (104071680, true), (104464640, true), (104857600, true), (108789760, true), (110755840, false), (111247360, false)] 111247360 = true := by decide
private theorem h416_c2 : checkCells p416 111247360 [(111493120, false), (111554560, false), (111616000, true), (111738880, true), (111984640, true), (112230400, true), (112721920, true), (114360320, true), (115998720, false), (117637120, false), (118046720, false), (118097920, false)] 118097920 = true := by decide
private theorem h416_c3 : checkCells p416 118097920 [(118110720, false), (118123520, true), (118149120, true), (118251520, true), (118456320, true), (118865920, true), (119275520, true), (120586240, true), (121896960, false), (123207680, false), (123289600, false), (123330560, false)] 123330560 = true := by decide
private theorem h416_c4 : checkCells p416 123330560 [(123351040, false), (123371520, true), (123453440, true), (123535360, true), (123863040, true), (124190720, true), (124518400, true), (125337600, true), (126156800, false), (126566400, false), (126771200, true), (126873600, true)] 126873600 = true := by decide
private theorem h416_c5 : checkCells p416 126873600 [(126924800, true), (126976000, true), (127001600, true), (127027200, true), (127040000, true), (127052800, true), (127065600, true), (127078400, true), (127091200, true), (127104000, true), (127129600, true), (127155200, true)] 127155200 = true := by decide
private theorem h416_c6 : checkCells p416 127155200 [(127180800, true), (127232000, true), (127283200, true), (127385600, true), (127488000, true), (127590400, true), (127795200, true), (128040960, true), (128286720, false), (128778240, false), (129269760, true), (129515520, true)] 129515520 = true := by decide
private theorem h416_c7 : checkCells p416 129515520 [(129638400, true), (129699840, true), (129761280, true), (129785856, true), (129810432, true), (129835008, true), (129859584, true), (129884160, true), (129896448, true), (129908736, true), (129921024, true), (129933312, true)] 129933312 = true := by decide
private theorem h416_c8 : checkCells p416 129933312 [(129939456, true), (129945600, true), (129951744, true), (129957888, true), (129964032, true), (129970176, true), (129976320, true), (129979392, true), (129982464, true), (129985536, true), (129988608, true), (129991680, true)] 129991680 = true := by decide
private theorem h416_c9 : checkCells p416 129991680 [(129994752, true), (129997824, true), (130000896, true), (130003968, true), (130007040, true), (130010112, true), (130013184, true), (130016256, true), (130019328, true), (130022400, true), (130025472, true), (130028544, true)] 130028544 = true := by decide
private theorem h416_c10 : checkCells p416 130028544 [(130031616, true), (130034688, true), (130037760, true), (130040832, true), (130043904, true), (130046976, true), (130050048, true), (130053120, true), (130056192, true), (130062336, true), (130068480, true), (130074624, true)] 130074624 = true := by decide
private theorem h416_c11 : checkCells p416 130074624 [(130080768, true), (130086912, true), (130093056, true), (130099200, true), (130105344, true), (130117632, true), (130129920, true), (130142208, true), (130154496, true), (130166784, true), (130179072, true), (130203648, true)] 130203648 = true := by decide
private theorem h416_c12 : checkCells p416 130203648 [(130228224, true), (130252800, true), (130277376, true), (130301952, true), (130351104, true), (130449408, false), (130547712, false), (130744320, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_416 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3833856 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((4259840 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((425984 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((770048 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((1155072 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h416_hdr h416_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h416_hdr h416_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h416_hdr h416_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h416_hdr h416_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h416_hdr h416_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h416_hdr h416_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc6 := checkCells_cons_sound h416_hdr h416_c6 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc7 := checkCells_cons_sound h416_hdr h416_c7 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc8 := checkCells_cons_sound h416_hdr h416_c8 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc9 := checkCells_cons_sound h416_hdr h416_c9 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc10 := checkCells_cons_sound h416_hdr h416_c10 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc11 := checkCells_cons_sound h416_hdr h416_c11 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc12 := checkCells_cons_sound h416_hdr h416_c12 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h416_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (intervalNeg_trans hc5 (intervalNeg_trans hc6 (intervalNeg_trans hc7 (intervalNeg_trans hc8 (intervalNeg_trans hc9 (intervalNeg_trans hc10 (intervalNeg_trans hc11 (hc12)))))))))))))

private def p421 : LeafParams :=
  ⟨240123904, 3407872, 3833856, 1277952, 1703936, 0, 770048, 349230, 554350, 0, [(104857600, 112721920, 145240), (112721920, 119275520, 245291), (119275520, 124518400, 276864), (124518400, 127795200, 276864), (127795200, 129761280, 920654), (129761280, 130547712, 4363550), (130547712, 130940928, 4363550), (130940928, 131072000, 4363550)]⟩
private theorem h421_hdr : checkLeafHeader p421 = true := by decide
private theorem h421_c0 : checkCells p421 (-131072000) [((-126869504), true), ((-122667008), false), ((-114262016), false), ((-97452032), false), ((-63832064), false), (3407872, false), (3833856, false), (54345728, false), (79601664, false), (92229632, false), (98543616, false), (101700608, false)] 101700608 = true := by decide
private theorem h421_c1 : checkCells p421 101700608 [(103279104, false), (104857600, true), (108789760, false), (110755840, false), (111738880, false), (112230400, true), (112721920, true), (114360320, true), (115998720, false), (117637120, true), (118456320, true), (118865920, true)] 118865920 = true := by decide
private theorem h421_c2 : checkCells p421 118865920 [(119275520, true), (119603200, true), (119930880, true), (120586240, true), (121896960, true), (123207680, true), (124518400, true), (126156800, true), (126976000, false), (127795200, false), (128778240, false), (128901120, false)] 128901120 = true := by decide
private theorem h421_c3 : checkCells p421 128901120 [(128962560, false), (128977920, false), (128993280, true), (129024000, true), (129269760, false), (129761280, false), (130547712, false), (130940928, false), (131006464, false), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_421 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3407872 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3833856 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((1277952 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((1703936 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((770048 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h421_hdr h421_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h421_hdr h421_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h421_hdr h421_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h421_hdr h421_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h421_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (hc3))))

private def p457 : LeafParams :=
  ⟨240123904, 4739072, 4765696, 0, 212992, 96256, 192512, 354924, 553236, 10641, [(104857600, 112721920, 165052), (112721920, 119275520, 258297), (119275520, 124518400, 368964), (124518400, 127795200, 568018), (127795200, 129761280, 694380), (129761280, 130547712, 1001643), (130547712, 130940928, 3248987), (130940928, 131072000, 3248987)]⟩
private theorem h457_hdr : checkLeafHeader p457 = true := by decide
private theorem h457_c0 : checkCells p457 (-131072000) [((-122583808), true), ((-114095616), false), ((-97119232), false), ((-63166464), false), (4739072, false), (4765696, false), (54811648, false), (79834624, false), (92346112, false), (98601856, false), (101729728, false), (103293664, false)] 103293664 = true := by decide
private theorem h457_c1 : checkCells p457 103293664 [(104075632, false), (104857600, true), (108789760, false), (110755840, false), (111738880, false), (112721920, false), (114360320, false), (115998720, false), (117637120, true), (118456320, false), (118865920, false), (119275520, true)] 119275520 = true := by decide
private theorem h457_c2 : checkCells p457 119275520 [(119930880, false), (120586240, false), (121896960, false), (122552320, false), (123207680, false), (123863040, true), (124190720, false), (124518400, true), (125337600, true), (126156800, false), (126976000, false), (127385600, false)] 127385600 = true := by decide
private theorem h457_c3 : checkCells p457 127385600 [(127590400, false), (127795200, true), (128040960, true), (128286720, false), (128778240, false), (129269760, true), (129515520, false), (129638400, false), (129761280, false), (130154496, false), (130351104, false), (130449408, false)] 130449408 = true := by decide
private theorem h457_c4 : checkCells p457 130449408 [(130547712, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_457 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((4739072 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((4765696 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((212992 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((96256 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((192512 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h457_hdr h457_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h457_hdr h457_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h457_hdr h457_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h457_hdr h457_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h457_hdr h457_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h457_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (hc4)))))

private def p482 : LeafParams :=
  ⟨240123904, 4898816, 5111808, 212992, 425984, 0, 385024, 385897, 507191, 21864, [(91750400, 104857600, 56021), (104857600, 112721920, 210165), (112721920, 119275520, 278589), (119275520, 124518400, 401186), (124518400, 127795200, 561977), (127795200, 129761280, 824210), (129761280, 130547712, 1044581), (130547712, 130940928, 1044581), (130940928, 131072000, 1044581)]⟩
private theorem h482_hdr : checkLeafHeader p482 = true := by decide
private theorem h482_c0 : checkCells p482 (-131072000) [((-126822912), true), ((-122573824), false), ((-114075648), false), ((-97079296), false), ((-63086592), false), (4898816, false), (5111808, false), (48431104, false), (70090752, false), (91750400, false), (98304000, false), (101580800, false)] 101580800 = true := by decide
private theorem h482_c1 : checkCells p482 101580800 [(103219200, true), (104038400, true), (104448000, false), (104857600, true), (108789760, true), (110755840, false), (111738880, false), (112721920, false), (114360320, false), (115998720, false), (117637120, true), (118456320, true)] 118456320 = true := by decide
private theorem h482_c2 : checkCells p482 118456320 [(118865920, false), (119275520, true), (119930880, true), (120586240, false), (121896960, false), (123207680, true), (123863040, false), (124190720, true), (124518400, true), (124928000, true), (125337600, false), (126156800, false)] 126156800 = true := by decide
private theorem h482_c3 : checkCells p482 126156800 [(126976000, false), (127385600, false), (127590400, true), (127795200, true), (128286720, true), (128778240, false), (129269760, false), (129515520, true), (129638400, true), (129761280, true), (129859584, true), (129957888, false)] 129957888 = true := by decide
private theorem h482_c4 : checkCells p482 129957888 [(130154496, false), (130351104, true), (130449408, true), (130547712, true), (130596864, true), (130646016, true), (130744320, true), (130842624, true), (130940928, false), (131006464, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_482 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((4898816 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((5111808 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((212992 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((425984 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((385024 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h482_hdr h482_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h482_hdr h482_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h482_hdr h482_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h482_hdr h482_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h482_hdr h482_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h482_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (hc4)))))

private def p495 : LeafParams :=
  ⟨240123904, 4259840, 4685824, 851968, 1277952, 385024, 770048, 383800, 505381, 1120, [(91750400, 104857600, 31807), (104857600, 112721920, 256388), (112721920, 119275520, 256388), (119275520, 124518400, 300269), (124518400, 127795200, 300269), (127795200, 129761280, 962248), (129761280, 130547712, 4436477), (130547712, 130940928, 4436477), (130940928, 131072000, 4436477)]⟩
private theorem h495_hdr : checkLeafHeader p495 = true := by decide
private theorem h495_c0 : checkCells p495 (-131072000) [((-122613760), true), ((-114155520), false), ((-97239040), false), ((-63406080), false), (4259840, false), (4685824, false), (48218112, false), (69984256, false), (91750400, false), (98304000, false), (101580800, false), (103219200, false)] 103219200 = true := by decide
private theorem h495_c1 : checkCells p495 103219200 [(104038400, false), (104857600, true), (108789760, false), (112721920, false), (115998720, false), (117637120, false), (118456320, false), (118865920, false), (119275520, true), (119930880, true), (120586240, false), (121896960, true)] 121896960 = true := by decide
private theorem h495_c2 : checkCells p495 121896960 [(123207680, true), (124518400, false), (126156800, true), (126976000, false), (127795200, false), (128778240, false), (128901120, false), (128962560, false), (129024000, true), (129269760, false), (129761280, false), (130547712, false)] 130547712 = true := by decide
private theorem h495_c3 : checkCells p495 130547712 [(130940928, false), (131006464, false), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_495 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((4259840 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((4685824 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((851968 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((1277952 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((385024 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((770048 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h495_hdr h495_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h495_hdr h495_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h495_hdr h495_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h495_hdr h495_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h495_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (hc3))))

private def p510 : LeafParams :=
  ⟨240123904, 3407872, 4259840, 1703936, 2555904, 0, 770048, 364865, 531323, 0, [(104857600, 112721920, 240551), (112721920, 119275520, 240551), (119275520, 124518400, 284415), (124518400, 127795200, 284415), (127795200, 129761280, 945248), (129761280, 130547712, 4468560), (130547712, 130940928, 4468560), (130940928, 131072000, 4468560)]⟩
private theorem h510_hdr : checkLeafHeader p510 = true := by decide
private theorem h510_c0 : checkCells p510 (-131072000) [((-122667008), true), ((-114262016), false), ((-97452032), false), ((-63832064), false), (3407872, false), (4259840, false), (54558720, false), (79708160, false), (92282880, false), (98570240, false), (101713920, false), (103285760, false)] 103285760 = true := by decide
private theorem h510_c1 : checkCells p510 103285760 [(104071680, false), (104857600, false), (108789760, false), (112721920, false), (115998720, false), (117637120, false), (118456320, false), (119275520, true), (120586240, true), (121896960, false), (123207680, false), (124518400, false)] 124518400 = true := by decide
private theorem h510_c2 : checkCells p510 124518400 [(126156800, false), (126976000, false), (127795200, false), (128778240, false), (128901120, false), (128962560, false), (129024000, false), (129269760, false), (129761280, false), (130547712, false), (130940928, false), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_510 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3407872 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((4259840 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((1703936 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((2555904 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((770048 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h510_hdr h510_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h510_hdr h510_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h510_hdr h510_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h510_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (hc2)))

private def p522 : LeafParams :=
  ⟨240123904, 5324800, 5537792, 0, 212992, 0, 385024, 409509, 473814, 19245, [(91750400, 104857600, 103895), (104857600, 112721920, 237156), (112721920, 119275520, 303858), (119275520, 124518400, 428414), (124518400, 127795200, 600676), (127795200, 129761280, 915073), (129761280, 130547712, 1174138), (130547712, 130940928, 1174138), (130940928, 131072000, 1174138)]⟩
private theorem h522_hdr : checkLeafHeader p522 = true := by decide
private theorem h522_c0 : checkCells p522 (-131072000) [((-122547200), true), ((-114022400), false), ((-96972800), false), ((-62873600), false), (5324800, false), (5537792, false), (48644096, false), (70197248, false), (80973824, false), (91750400, false), (98304000, false), (101580800, true)] 101580800 = true := by decide
private theorem h522_c1 : checkCells p522 101580800 [(103219200, true), (104038400, true), (104448000, false), (104857600, true), (106823680, false), (108789760, false), (110755840, false), (111738880, false), (112721920, false), (114360320, true), (115998720, false), (117637120, true)] 117637120 = true := by decide
private theorem h522_c2 : checkCells p522 117637120 [(118456320, false), (118865920, false), (119275520, true), (119930880, true), (120586240, false), (121896960, false), (123207680, false), (123863040, false), (124190720, true), (124518400, true), (125337600, true), (126156800, false)] 126156800 = true := by decide
private theorem h522_c3 : checkCells p522 126156800 [(126976000, false), (127385600, false), (127795200, true), (128286720, false), (128778240, false), (129269760, false), (129515520, true), (129638400, true), (129761280, true), (129859584, true), (129957888, false), (130154496, false)] 130154496 = true := by decide
private theorem h522_c4 : checkCells p522 130154496 [(130351104, true), (130449408, false), (130547712, true), (130596864, false), (130646016, false), (130744320, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_522 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((5324800 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((5537792 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((212992 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((385024 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h522_hdr h522_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h522_hdr h522_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h522_hdr h522_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h522_hdr h522_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h522_hdr h522_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h522_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (hc4)))))

private def p532 : LeafParams :=
  ⟨240123904, 5963776, 6815744, 0, 425984, 0, 770048, 409407, 473665, 27207, [(91750400, 104857600, 73104), (104857600, 112721920, 280052), (112721920, 119275520, 280052), (119275520, 124518400, 411560), (124518400, 127795200, 594424), (127795200, 129761280, 811268), (129761280, 130547712, 811268), (130547712, 130940928, 811268), (130940928, 131072000, 811268)]⟩
private theorem h532_hdr : checkLeafHeader p532 = true := by decide
private theorem h532_c0 : checkCells p532 (-131072000) [((-122507264), true), ((-113942528), true), ((-96813056), false), ((-62554112), false), (5963776, false), (6815744, false), (49283072, false), (70516736, false), (81133568, false), (91750400, false), (98304000, false), (101580800, true)] 101580800 = true := by decide
private theorem h532_c1 : checkCells p532 101580800 [(103219200, true), (104038400, false), (104857600, true), (108789760, false), (112721920, true), (115998720, true), (117637120, true), (118456320, false), (118865920, true), (119275520, true), (120586240, true), (121896960, false)] 121896960 = true := by decide
private theorem h532_c2 : checkCells p532 121896960 [(123207680, false), (123863040, true), (124190720, true), (124518400, true), (125337600, true), (126156800, false), (126976000, false), (127385600, true), (127590400, true), (127795200, true), (128286720, true), (128778240, false)] 128778240 = true := by decide
private theorem h532_c3 : checkCells p532 128778240 [(129269760, true), (129515520, true), (129761280, true), (129859584, true), (129957888, true), (130056192, true), (130154496, true), (130252800, true), (130351104, true), (130449408, true), (130547712, false), (130744320, false)] 130744320 = true := by decide
private theorem h532_c4 : checkCells p532 130744320 [(130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_532 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((5963776 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((6815744 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((425984 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((770048 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h532_hdr h532_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h532_hdr h532_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h532_hdr h532_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h532_hdr h532_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h532_hdr h532_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h532_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (hc4)))))

private def p539 : LeafParams :=
  ⟨240123904, 5111808, 6815744, 0, 851968, 1540096, 3080192, 405398, 470993, 39844, [(91750400, 104857600, 87831), (104857600, 112721920, 203215), (112721920, 119275520, 307065), (119275520, 124518400, 448225), (124518400, 127795200, 590124), (127795200, 129761280, 590124), (129761280, 130547712, 590124), (130547712, 130940928, 590124), (130940928, 131072000, 590124)]⟩
private theorem h539_hdr : checkLeafHeader p539 = true := by decide
private theorem h539_c0 : checkCells p539 (-131072000) [((-122560512), true), ((-114049024), true), ((-97026048), false), ((-62980096), false), (5111808, false), (6815744, false), (49283072, false), (70516736, false), (91750400, true), (98304000, false), (101580800, false), (102400000, true)] 102400000 = true := by decide
private theorem h539_c1 : checkCells p539 102400000 [(103219200, true), (104038400, true), (104857600, true), (108789760, true), (109772800, true), (110755840, true), (111738880, true), (112721920, true), (115998720, true), (116817920, true), (117637120, true), (119275520, true)] 119275520 = true := by decide
private theorem h539_c2 : checkCells p539 119275520 [(120586240, true), (121241600, false), (121896960, true), (122552320, true), (123207680, true), (123863040, true), (124518400, true), (125337600, true), (126156800, true), (126976000, true), (127385600, true), (127795200, true)] 127795200 = true := by decide
private theorem h539_c3 : checkCells p539 127795200 [(128040960, true), (128286720, true), (128532480, true), (128778240, true), (129024000, true), (129146880, true), (129269760, true), (129392640, true), (129515520, true), (129638400, true), (129761280, true), (129859584, true)] 129859584 = true := by decide
private theorem h539_c4 : checkCells p539 129859584 [(129957888, true), (130154496, true), (130547712, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_539 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((5111808 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((6815744 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((851968 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((1540096 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((3080192 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h539_hdr h539_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h539_hdr h539_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h539_hdr h539_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h539_hdr h539_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h539_hdr h539_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h539_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (hc4)))))

private def p540 : LeafParams :=
  ⟨240123904, 5111808, 6815744, 851968, 1703936, 1540096, 3080192, 405286, 468546, 46730, [(91750400, 104857600, 87621), (104857600, 112721920, 199946), (112721920, 119275520, 295262), (119275520, 124518400, 419019), (124518400, 127795200, 543118), (127795200, 129761280, 543118), (129761280, 130547712, 543118), (130547712, 130940928, 543118), (130940928, 131072000, 543118)]⟩
private theorem h540_hdr : checkLeafHeader p540 = true := by decide
private theorem h540_c0 : checkCells p540 (-131072000) [((-114049024), true), ((-97026048), false), ((-62980096), false), (5111808, false), (6815744, false), (49283072, false), (70516736, false), (91750400, false), (98304000, false), (101580800, false), (104857600, true), (108789760, true)] 108789760 = true := by decide
private theorem h540_c1 : checkCells p540 108789760 [(110755840, true), (112721920, true), (115998720, true), (117637120, true), (119275520, true), (120586240, false), (121896960, true), (123207680, true), (124518400, true), (126156800, true), (126976000, false), (127795200, true)] 127795200 = true := by decide
private theorem h540_c2 : checkCells p540 127795200 [(128286720, true), (128778240, true), (129269760, true), (129761280, true), (130154496, true), (130547712, true), (130744320, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_540 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((5111808 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((6815744 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((851968 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((1703936 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((1540096 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((3080192 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h540_hdr h540_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h540_hdr h540_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h540_hdr h540_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h540_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (hc2)))

private def p554 : LeafParams :=
  ⟨240123904, 3407872, 5111808, 5111808, 6815744, 0, 3080192, 377903, 496641, 0, [(104857600, 112721920, 44326), (112721920, 119275520, 44326), (119275520, 124518400, 460343), (124518400, 127795200, 2043329), (127795200, 129761280, 2043329), (129761280, 130547712, 2043329), (130547712, 130940928, 2043329), (130940928, 131072000, 2043329)]⟩
private theorem h554_hdr : checkLeafHeader p554 = true := by decide
private theorem h554_c0 : checkCells p554 (-131072000) [((-114262016), true), ((-97452032), false), ((-63832064), false), (3407872, false), (5111808, false), (54984704, false), (79921152, false), (92389376, false), (98623488, false), (104857600, true), (108789760, true), (112721920, false)] 112721920 = true := by decide
private theorem h554_c1 : checkCells p554 112721920 [(115998720, false), (119275520, false), (120586240, false), (121241600, false), (121569280, true), (121896960, false), (124518400, true), (127795200, false), (129761280, false), (130547712, false), (130940928, false), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_554 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3407872 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((5111808 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((5111808 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((6815744 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((3080192 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h554_hdr h554_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h554_hdr h554_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h554_hdr hbR (intervalNeg_trans hc0 (hc1))

private def p592 : LeafParams :=
  ⟨240123904, 6815744, 10223616, 6815744, 10223616, 3080192, 6160384, 393179, 449864, 9583, [(112721920, 119275520, 432767), (119275520, 124518400, 1397059), (124518400, 127795200, 1397059), (127795200, 129761280, 1397059), (129761280, 130547712, 1397059), (130547712, 130940928, 1397059), (130940928, 131072000, 1397059)]⟩
private theorem h592_hdr : checkLeafHeader p592 = true := by decide
private theorem h592_c0 : checkCells p592 (-131072000) [((-96600064), true), ((-62128128), false), (6815744, false), (10223616, false), (61472768, false), (87097344, false), (112721920, false), (114360320, true), (115998720, false), (119275520, false), (124518400, false), (127795200, false)] 127795200 = true := by decide
private theorem h592_c1 : checkCells p592 127795200 [(129761280, false), (130547712, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_592 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((6815744 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((10223616 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((6815744 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((10223616 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((3080192 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((6160384 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h592_hdr h592_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h592_hdr h592_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h592_hdr hbR (intervalNeg_trans hc0 (hc1))

private def p627 : LeafParams :=
  ⟨240123904, 81788928, 95420416, 0, 13631488, 0, 6160384, 502996, 497004, 0, []⟩
private theorem h627_hdr : checkLeafHeader p627 = true := by decide
private theorem h627_c0 : checkCells p627 (-131072000) [(81788928, true), (95420416, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_627 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((81788928 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((95420416 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((13631488 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((6160384 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h627_hdr h627_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h627_hdr hbR (hc0)

end Erdos1038.Stage2Cert00
