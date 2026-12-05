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
# Stage 2 Pure-Kernel Leaf Certificates — Shard 08

Verifies 26 Stage-2 leaves (1398 adaptive `t`-cells) using pure-kernel `by decide`.
-/

@[expose] public section

open scoped Real
open Polynomial Erdos1038.Canonical Erdos1038.CellEval

namespace Erdos1038.Stage2Cert08

private def p41 : LeafParams :=
  ⟨240123904, 851968, 1703936, 2555904, 3407872, 0, 1540096, 281855, 638146, 0, [(112721920, 119275520, 71788), (119275520, 124518400, 71788), (124518400, 127795200, 483258), (127795200, 129761280, 2458260), (129761280, 130547712, 2458260), (130547712, 130940928, 2458260), (130940928, 131072000, 2458260)]⟩
private theorem h41_hdr : checkLeafHeader p41 = true := by decide
private theorem h41_c0 : checkCells p41 (-131072000) [((-126949376), true), ((-122826752), false), ((-114581504), false), ((-98091008), false), ((-65110016), false), (851968, false), (1703936, false), (57212928, false), (84967424, false), (98844672, false), (105783296, false), (109252608, false)] 109252608 = true := by decide
private theorem h41_c1 : checkCells p41 109252608 [(110987264, false), (111854592, true), (112721920, true), (114360320, true), (115179520, true), (115998720, true), (116817920, true), (117637120, true), (119275520, true), (121896960, true), (122552320, false), (123207680, false)] 123207680 = true := by decide
private theorem h41_c2 : checkCells p41 123207680 [(124518400, false), (126156800, false), (126208000, false), (126233600, false), (126246400, false), (126259200, true), (126361600, true), (126566400, false), (126976000, false), (127795200, false), (129761280, false), (130547712, false)] 130547712 = true := by decide
private theorem h41_c3 : checkCells p41 130547712 [(130940928, false), (131006464, false), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_41 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((851968 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((1703936 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((2555904 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((3407872 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((1540096 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h41_hdr h41_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h41_hdr h41_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h41_hdr h41_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h41_hdr h41_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h41_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (hc3))))

private def p43 : LeafParams :=
  ⟨240123904, 0, 851968, 2555904, 3407872, 1540096, 3080192, 226647, 705521, 47846, [(119275520, 124518400, 179002), (124518400, 127795200, 256516), (127795200, 129761280, 256516), (129761280, 130547712, 256516), (130547712, 130940928, 256516), (130940928, 131072000, 256516)]⟩
private theorem h43_hdr : checkLeafHeader p43 = true := by decide
private theorem h43_c0 : checkCells p43 (-131072000) [((-122880000), true), ((-114688000), false), ((-98304000), false), ((-65536000), false), (0, false), (851968, false), (60063744, false), (89669632, false), (104472576, false), (111874048, false), (115574784, false), (117425152, true)] 117425152 = true := by decide
private theorem h43_c1 : checkCells p43 117425152 [(119275520, true), (120586240, false), (121896960, true), (123207680, true), (123863040, true), (124518400, true), (125337600, true), (126156800, true), (126976000, true), (127795200, true), (128286720, true), (128778240, true)] 128778240 = true := by decide
private theorem h43_c2 : checkCells p43 128778240 [(129269760, true), (129761280, true), (130154496, true), (130547712, true), (130940928, true), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_43 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((851968 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((2555904 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((3407872 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((1540096 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((3080192 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h43_hdr h43_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h43_hdr h43_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h43_hdr h43_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h43_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (hc2)))

private def p49 : LeafParams :=
  ⟨240123904, 1916928, 2129920, 0, 212992, 0, 192512, 277012, 655381, 9237, [(112721920, 119275520, 171373), (119275520, 124518400, 293367), (124518400, 127795200, 483209), (127795200, 129761280, 598600), (129761280, 130547712, 878052), (130547712, 130940928, 2934864), (130940928, 131072000, 2934864)]⟩
private theorem h49_hdr : checkLeafHeader p49 = true := by decide
private theorem h49_c0 : checkCells p49 (-131072000) [((-126916096), true), ((-122760192), false), ((-114448384), false), ((-97824768), false), ((-64577536), false), (1916928, false), (2129920, false), (57425920, false), (85073920, false), (98897920, false), (105809920, false), (109265920, false)] 109265920 = true := by decide
private theorem h49_c1 : checkCells p49 109265920 [(110993920, false), (111425920, false), (111857920, true), (112289920, true), (112505920, false), (112721920, true), (115998720, false), (116817920, false), (117637120, true), (118456320, true), (118865920, true), (119070720, false)] 119070720 = true := by decide
private theorem h49_c2 : checkCells p49 119070720 [(119275520, true), (119930880, true), (120586240, false), (121896960, false), (122552320, false), (123207680, true), (123535360, true), (123863040, true), (124190720, true), (124272640, false), (124354560, true), (124518400, true)] 124518400 = true := by decide
private theorem h49_c3 : checkCells p49 124518400 [(124928000, false), (125337600, false), (126156800, false), (126976000, false), (127385600, false), (127590400, false), (127692800, true), (127795200, true), (127918080, true), (128040960, false), (128286720, false), (128778240, true)] 128778240 = true := by decide
private theorem h49_c4 : checkCells p49 128778240 [(129024000, true), (129269760, true), (129515520, true), (129576960, true), (129638400, true), (129761280, false), (130154496, true), (130351104, false), (130400256, true), (130449408, false), (130547712, false), (130940928, false)] 130940928 = true := by decide
private theorem h49_c5 : checkCells p49 130940928 [(131072000, false)] 131072000 = true := by decide
theorem s2_leaf_49 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((1916928 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((2129920 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((212992 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((192512 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h49_hdr h49_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h49_hdr h49_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h49_hdr h49_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h49_hdr h49_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h49_hdr h49_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h49_hdr h49_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h49_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p66 : LeafParams :=
  ⟨240123904, 2129920, 2342912, 212992, 425984, 192512, 385024, 279032, 652055, 18549, [(112721920, 119275520, 164945), (119275520, 124518400, 297289), (124518400, 127795200, 449005), (127795200, 129761280, 682102), (129761280, 130547712, 876893), (130547712, 130940928, 876893), (130940928, 131072000, 876893)]⟩
private theorem h66_hdr : checkLeafHeader p66 = true := by decide
private theorem h66_c0 : checkCells p66 (-131072000) [((-126909440), true), ((-122746880), false), ((-114421760), false), ((-97771520), false), ((-64471040), false), (2129920, false), (2342912, false), (57532416, false), (85127168, false), (98924544, false), (105823232, false), (109272576, false)] 109272576 = true := by decide
private theorem h66_c1 : checkCells p66 109272576 [(110997248, false), (112721920, true), (115998720, false), (117637120, false), (118456320, false), (118865920, false), (119275520, true), (120586240, true), (121896960, false), (123207680, false), (123863040, false), (124190720, true)] 124190720 = true := by decide
private theorem h66_c2 : checkCells p66 124190720 [(124518400, true), (125337600, true), (126156800, false), (126976000, false), (127385600, false), (127590400, true), (127795200, false), (128286720, false), (128778240, false), (129269760, false), (129515520, true), (129638400, true)] 129638400 = true := by decide
private theorem h66_c3 : checkCells p66 129638400 [(129761280, true), (129859584, false), (129957888, false), (130154496, false), (130351104, false), (130449408, false), (130547712, true), (130596864, false), (130646016, false), (130744320, false), (130842624, false), (130940928, false)] 130940928 = true := by decide
private theorem h66_c4 : checkCells p66 130940928 [(131072000, false)] 131072000 = true := by decide
theorem s2_leaf_66 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((2129920 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((2342912 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((212992 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((425984 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((192512 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((385024 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h66_hdr h66_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h66_hdr h66_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h66_hdr h66_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h66_hdr h66_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h66_hdr h66_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h66_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (hc4)))))

private def p118 : LeafParams :=
  ⟨240123904, 2875392, 2981888, 0, 106496, 192512, 385024, 343197, 565906, 12724, [(104857600, 112721920, 154504), (112721920, 119275520, 253731), (119275520, 124518400, 380736), (124518400, 127795200, 538099), (127795200, 129761280, 875823), (129761280, 130547712, 1351220), (130547712, 130940928, 1572278), (130940928, 131072000, 1572278)]⟩
private theorem h118_hdr : checkLeafHeader p118 = true := by decide
private theorem h118_c0 : checkCells p118 (-131072000) [((-128979072), true), ((-126886144), false), ((-122700288), false), ((-114328576), false), ((-97585152), false), ((-64098304), false), (2875392, false), (2981888, false), (53919744, false), (79388672, false), (92123136, false), (98490368, false)] 98490368 = true := by decide
private theorem h118_c1 : checkCells p118 98490368 [(101673984, false), (103265792, false), (104061696, false), (104459648, false), (104658624, true), (104857600, false), (108789760, false), (110755840, true), (111738880, true), (112230400, false), (112291840, false), (112353280, true)] 112353280 = true := by decide
private theorem h118_c2 : checkCells p118 112353280 [(112476160, true), (112721920, true), (113541120, true), (114360320, false), (115998720, false), (116817920, false), (117637120, true), (118456320, true), (118865920, false), (118968320, true), (119070720, true), (119275520, true)] 119275520 = true := by decide
private theorem h118_c3 : checkCells p118 119275520 [(119930880, true), (120586240, false), (121896960, false), (123207680, true), (123863040, false), (124026880, false), (124108800, false), (124190720, true), (124354560, true), (124518400, true), (124928000, true), (125337600, false)] 125337600 = true := by decide
private theorem h118_c4 : checkCells p118 125337600 [(126156800, false), (126976000, false), (127385600, false), (127398400, false), (127411200, true), (127436800, true), (127488000, true), (127590400, true), (127795200, true), (128286720, false), (128778240, false), (129269760, false)] 129269760 = true := by decide
private theorem h118_c5 : checkCells p118 129269760 [(129392640, true), (129454080, true), (129515520, true), (129576960, true), (129638400, true), (129761280, true), (129957888, false), (130154496, false), (130351104, true), (130449408, true), (130473984, true), (130498560, true)] 130498560 = true := by decide
private theorem h118_c6 : checkCells p118 130498560 [(130510848, true), (130523136, true), (130535424, true), (130547712, true), (130560000, true), (130572288, true), (130596864, true), (130646016, true), (130695168, true), (130719744, true), (130732032, true), (130744320, true)] 130744320 = true := by decide
private theorem h118_c7 : checkCells p118 130744320 [(130756608, true), (130768896, true), (130775040, true), (130781184, true), (130787328, true), (130793472, true), (130799616, true), (130805760, true), (130811904, true), (130818048, true), (130830336, true), (130842624, true)] 130842624 = true := by decide
private theorem h118_c8 : checkCells p118 130842624 [(130854912, false), (130867200, false), (130891776, false), (130940928, false), (131006464, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_118 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((2875392 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((2981888 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((106496 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((192512 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((385024 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h118_hdr h118_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h118_hdr h118_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h118_hdr h118_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h118_hdr h118_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h118_hdr h118_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h118_hdr h118_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc6 := checkCells_cons_sound h118_hdr h118_c6 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc7 := checkCells_cons_sound h118_hdr h118_c7 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc8 := checkCells_cons_sound h118_hdr h118_c8 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h118_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (intervalNeg_trans hc5 (intervalNeg_trans hc6 (intervalNeg_trans hc7 (hc8)))))))))

private def p140 : LeafParams :=
  ⟨240123904, 3021824, 3035136, 0, 106496, 48128, 96256, 343341, 566781, 12315, [(104857600, 112721920, 155825), (112721920, 119275520, 256619), (119275520, 124518400, 386026), (124518400, 127795200, 544565), (127795200, 129761280, 842844), (129761280, 130547712, 1274314), (130547712, 130940928, 1509647), (130940928, 131072000, 1509647)]⟩
private theorem h140_hdr : checkLeafHeader p140 = true := by decide
private theorem h140_c0 : checkCells p140 (-131072000) [((-126881568), false), ((-122691136), false), ((-114310272), false), ((-97548544), false), ((-64025088), false), (3021824, false), (3035136, false), (53946368, false), (79401984, false), (92129792, false), (98493696, false), (101675648, false)] 101675648 = true := by decide
private theorem h140_c1 : checkCells p140 101675648 [(103266624, true), (103664368, false), (104062112, false), (104459856, false), (104857600, true), (108789760, false), (110755840, true), (111738880, true), (112230400, false), (112721920, true), (113541120, false), (114360320, false)] 114360320 = true := by decide
private theorem h140_c2 : checkCells p140 114360320 [(115998720, false), (116817920, false), (117637120, false), (118456320, true), (118865920, false), (119275520, true), (119930880, false), (120586240, false), (121896960, false), (122552320, false), (123207680, false), (123535360, false)] 123535360 = true := by decide
private theorem h140_c3 : checkCells p140 123535360 [(123863040, true), (124190720, true), (124354560, false), (124518400, false), (124928000, false), (125337600, false), (126156800, false), (126566400, false), (126976000, false), (127385600, true), (127590400, false), (127692800, false)] 127692800 = true := by decide
private theorem h140_c4 : checkCells p140 127692800 [(127795200, false), (128040960, false), (128286720, false), (128778240, false), (129269760, false), (129515520, false), (129638400, false), (129699840, false), (129761280, false), (129957888, false), (130154496, false), (130351104, false)] 130351104 = true := by decide
private theorem h140_c5 : checkCells p140 130351104 [(130449408, false), (130498560, false), (130547712, true), (130572288, false), (130596864, false), (130646016, false), (130744320, false), (130842624, false), (130940928, false), (131006464, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_140 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3021824 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3035136 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((106496 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((48128 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((96256 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h140_hdr h140_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h140_hdr h140_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h140_hdr h140_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h140_hdr h140_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h140_hdr h140_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h140_hdr h140_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h140_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p148 : LeafParams :=
  ⟨240123904, 3075072, 3088384, 0, 106496, 48128, 96256, 343577, 566557, 12315, [(104857600, 112721920, 155704), (112721920, 119275520, 256498), (119275520, 124518400, 386136), (124518400, 127795200, 544483), (127795200, 129761280, 842811), (129761280, 130547712, 1274284), (130547712, 130940928, 1509618), (130940928, 131072000, 1509618)]⟩
private theorem h148_hdr : checkLeafHeader p148 = true := by decide
private theorem h148_c0 : checkCells p148 (-131072000) [((-126879904), false), ((-122687808), false), ((-114303616), false), ((-97535232), false), ((-63998464), false), (3075072, false), (3088384, false), (53972992, false), (79415296, false), (92136448, false), (98497024, false), (101677312, false)] 101677312 = true := by decide
private theorem h148_c1 : checkCells p148 101677312 [(103267456, false), (104062528, true), (104460064, false), (104857600, false), (108789760, false), (110755840, true), (111738880, true), (112230400, false), (112721920, true), (113541120, false), (114360320, false), (115998720, false)] 115998720 = true := by decide
private theorem h148_c2 : checkCells p148 115998720 [(116817920, false), (117637120, false), (118456320, true), (118865920, false), (119275520, true), (119930880, false), (120586240, false), (121896960, false), (122552320, false), (123207680, false), (123535360, false), (123863040, false)] 123863040 = true := by decide
private theorem h148_c3 : checkCells p148 123863040 [(124190720, true), (124354560, false), (124518400, false), (124928000, false), (125337600, false), (126156800, false), (126566400, false), (126976000, false), (127385600, true), (127590400, false), (127692800, false), (127795200, false)] 127795200 = true := by decide
private theorem h148_c4 : checkCells p148 127795200 [(128040960, false), (128286720, false), (128778240, false), (129269760, false), (129515520, false), (129638400, false), (129699840, false), (129761280, false), (129957888, false), (130154496, false), (130351104, false), (130449408, false)] 130449408 = true := by decide
private theorem h148_c5 : checkCells p148 130449408 [(130498560, false), (130547712, true), (130596864, true), (130646016, false), (130744320, false), (130842624, false), (130940928, false), (131006464, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_148 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3075072 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3088384 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((106496 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((48128 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((96256 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h148_hdr h148_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h148_hdr h148_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h148_hdr h148_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h148_hdr h148_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h148_hdr h148_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h148_hdr h148_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h148_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p204 : LeafParams :=
  ⟨240123904, 3381248, 3394560, 0, 106496, 48128, 96256, 344864, 565363, 12313, [(104857600, 112721920, 154827), (112721920, 119275520, 255821), (119275520, 124518400, 386473), (124518400, 127795200, 544032), (127795200, 129761280, 842548), (129761280, 130547712, 1273997), (130547712, 130940928, 1509316), (130940928, 131072000, 1509316)]⟩
private theorem h204_hdr : checkLeafHeader p204 = true := by decide
private theorem h204_c0 : checkCells p204 (-131072000) [((-126870336), false), ((-122668672), false), ((-114265344), false), ((-97458688), false), ((-63845376), false), (3381248, false), (3394560, false), (54126080, false), (79491840, false), (92174720, false), (98516160, false), (101686880, false)] 101686880 = true := by decide
private theorem h204_c1 : checkCells p204 101686880 [(103272240, false), (104064920, false), (104461260, false), (104857600, false), (108789760, false), (110755840, true), (111738880, false), (112230400, false), (112721920, false), (113541120, false), (114360320, false), (115998720, false)] 115998720 = true := by decide
private theorem h204_c2 : checkCells p204 115998720 [(116817920, false), (117637120, false), (118456320, false), (118865920, false), (119275520, false), (119930880, false), (120586240, false), (121896960, false), (122552320, false), (123207680, false), (123863040, true), (124190720, false)] 124190720 = true := by decide
private theorem h204_c3 : checkCells p204 124190720 [(124354560, false), (124518400, false), (124928000, false), (125337600, false), (126156800, false), (126566400, false), (126976000, false), (127385600, false), (127590400, false), (127795200, true), (128286720, true), (128778240, false)] 128778240 = true := by decide
private theorem h204_c4 : checkCells p204 128778240 [(129269760, false), (129515520, false), (129638400, false), (129761280, true), (129957888, false), (130154496, false), (130351104, false), (130449408, false), (130498560, false), (130547712, true), (130596864, false), (130646016, false)] 130646016 = true := by decide
private theorem h204_c5 : checkCells p204 130646016 [(130744320, false), (130842624, false), (130940928, false), (131006464, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_204 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3381248 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3394560 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((106496 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((48128 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((96256 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h204_hdr h204_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h204_hdr h204_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h204_hdr h204_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h204_hdr h204_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h204_hdr h204_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h204_hdr h204_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h204_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p219 : LeafParams :=
  ⟨240123904, 3088384, 3194880, 212992, 425984, 192512, 385024, 344885, 563082, 20788, [(104857600, 112721920, 152071), (112721920, 119275520, 250736), (119275520, 124518400, 370557), (124518400, 127795200, 526858), (127795200, 129761280, 778924), (129761280, 130547712, 990577), (130547712, 130940928, 990577), (130940928, 131072000, 990577)]⟩
private theorem h219_hdr : checkLeafHeader p219 = true := by decide
private theorem h219_c0 : checkCells p219 (-131072000) [((-128975744), true), ((-126879488), false), ((-122686976), false), ((-114301952), false), ((-97531904), false), ((-63991808), false), (3088384, false), (3194880, false), (54026240, false), (79441920, false), (92149760, false), (98503680, false)] 98503680 = true := by decide
private theorem h219_c1 : checkCells p219 98503680 [(101680640, false), (103269120, false), (104063360, false), (104460480, false), (104659040, true), (104857600, true), (108789760, true), (110755840, true), (111738880, true), (112230400, true), (112353280, true), (112476160, true)] 112476160 = true := by decide
private theorem h219_c2 : checkCells p219 112476160 [(112721920, true), (113541120, true), (114360320, false), (115998720, false), (116817920, false), (117637120, true), (118456320, true), (118865920, false), (119070720, true), (119275520, true), (119930880, true), (120586240, false)] 120586240 = true := by decide
private theorem h219_c3 : checkCells p219 120586240 [(121896960, false), (123207680, true), (123863040, false), (124026880, false), (124108800, false), (124190720, true), (124354560, true), (124518400, true), (124928000, true), (125337600, false), (126156800, false), (126976000, false)] 126976000 = true := by decide
private theorem h219_c4 : checkCells p219 126976000 [(127385600, false), (127488000, true), (127590400, true), (127795200, true), (128286720, true), (128778240, false), (129269760, false), (129392640, true), (129515520, true), (129546240, true), (129576960, true), (129607680, true)] 129607680 = true := by decide
private theorem h219_c5 : checkCells p219 129607680 [(129638400, true), (129669120, true), (129699840, true), (129761280, true), (129810432, true), (129859584, false), (129957888, false), (130154496, false), (130351104, true), (130449408, true), (130498560, true), (130547712, true)] 130547712 = true := by decide
private theorem h219_c6 : checkCells p219 130547712 [(130560000, true), (130572288, true), (130596864, true), (130621440, true), (130646016, true), (130670592, true), (130695168, true), (130719744, true), (130744320, true), (130768896, true), (130793472, false), (130842624, false)] 130842624 = true := by decide
private theorem h219_c7 : checkCells p219 130842624 [(130940928, false), (131006464, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_219 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3088384 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3194880 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((212992 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((425984 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((192512 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((385024 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h219_hdr h219_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h219_hdr h219_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h219_hdr h219_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h219_hdr h219_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h219_hdr h219_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h219_hdr h219_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc6 := checkCells_cons_sound h219_hdr h219_c6 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc7 := checkCells_cons_sound h219_hdr h219_c7 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h219_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (intervalNeg_trans hc5 (intervalNeg_trans hc6 (hc7))))))))

private def p231 : LeafParams :=
  ⟨240123904, 3194880, 3407872, 212992, 425984, 385024, 577536, 345558, 561797, 21024, [(104857600, 112721920, 151189), (112721920, 119275520, 251090), (119275520, 124518400, 368095), (124518400, 127795200, 533790), (127795200, 129761280, 790104), (129761280, 130547712, 1007457), (130547712, 130940928, 1007457), (130940928, 131072000, 1007457)]⟩
private theorem h231_hdr : checkLeafHeader p231 = true := by decide
private theorem h231_c0 : checkCells p231 (-131072000) [((-126876160), true), ((-122680320), false), ((-114288640), false), ((-97505280), false), ((-63938560), false), (3194880, false), (3407872, false), (54132736, false), (79495168, false), (92176384, false), (98516992, false), (101687296, false)] 101687296 = true := by decide
private theorem h231_c1 : checkCells p231 101687296 [(103272448, false), (104065024, false), (104461312, true), (104857600, false), (108789760, false), (110755840, false), (111738880, false), (112230400, true), (112721920, true), (114360320, true), (115998720, false), (117637120, false)] 117637120 = true := by decide
private theorem h231_c2 : checkCells p231 117637120 [(118456320, false), (118865920, true), (119275520, true), (119930880, false), (120586240, false), (121896960, false), (123207680, false), (123863040, false), (124190720, true), (124518400, true), (125337600, true), (126156800, false)] 126156800 = true := by decide
private theorem h231_c3 : checkCells p231 126156800 [(126976000, false), (127180800, false), (127385600, true), (127590400, true), (127795200, false), (128286720, false), (128778240, false), (129024000, false), (129269760, true), (129392640, true), (129515520, true), (129576960, true)] 129576960 = true := by decide
private theorem h231_c4 : checkCells p231 129576960 [(129638400, true), (129699840, true), (129761280, true), (129859584, true), (129957888, false), (130154496, false), (130351104, true), (130449408, false), (130547712, true), (130596864, true), (130646016, false), (130695168, false)] 130695168 = true := by decide
private theorem h231_c5 : checkCells p231 130695168 [(130744320, false), (130842624, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_231 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3194880 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3407872 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((212992 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((425984 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((385024 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((577536 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h231_hdr h231_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h231_hdr h231_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h231_hdr h231_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h231_hdr h231_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h231_hdr h231_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h231_hdr h231_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h231_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p258 : LeafParams :=
  ⟨240123904, 2555904, 2981888, 425984, 638976, 770048, 1155072, 343870, 560785, 25488, [(104857600, 112721920, 150061), (112721920, 119275520, 245839), (119275520, 124518400, 358895), (124518400, 127795200, 548463), (127795200, 129761280, 819780), (129761280, 130547712, 819780), (130547712, 130940928, 819780), (130940928, 131072000, 819780)]⟩
private theorem h258_hdr : checkLeafHeader p258 = true := by decide
private theorem h258_c0 : checkCells p258 (-131072000) [((-126896128), true), ((-122720256), false), ((-114368512), false), ((-97665024), false), ((-64258048), false), (2555904, false), (2981888, false), (53919744, false), (79388672, false), (92123136, false), (98490368, false), (101673984, false)] 101673984 = true := by decide
private theorem h258_c1 : checkCells p258 101673984 [(103265792, false), (104857600, true), (108789760, false), (110755840, false), (111738880, true), (112721920, true), (114360320, true), (115998720, false), (117637120, false), (118456320, true), (119275520, true), (120586240, true)] 120586240 = true := by decide
private theorem h258_c2 : checkCells p258 120586240 [(121896960, false), (123207680, false), (123863040, true), (124518400, true), (125337600, false), (126156800, false), (126566400, false), (126976000, true), (127385600, true), (127795200, true), (128286720, false), (128778240, false)] 128778240 = true := by decide
private theorem h258_c3 : checkCells p258 128778240 [(129269760, false), (129761280, true), (129957888, false), (130154496, false), (130351104, true), (130449408, true), (130547712, true), (130596864, true), (130646016, true), (130744320, true), (130842624, true), (130940928, false)] 130940928 = true := by decide
private theorem h258_c4 : checkCells p258 130940928 [(131006464, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_258 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((2555904 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((2981888 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((425984 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((638976 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((770048 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((1155072 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h258_hdr h258_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h258_hdr h258_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h258_hdr h258_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h258_hdr h258_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h258_hdr h258_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h258_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (hc4)))))

private def p283 : LeafParams :=
  ⟨240123904, 1703936, 2555904, 851968, 1703936, 2310144, 3080192, 348662, 544991, 43931, [(104857600, 112721920, 152802), (112721920, 119275520, 255952), (119275520, 124518400, 381006), (124518400, 127795200, 504190), (127795200, 129761280, 504190), (129761280, 130547712, 504190), (130547712, 130940928, 504190), (130940928, 131072000, 504190)]⟩
private theorem h283_hdr : checkLeafHeader p283 = true := by decide
private theorem h283_c0 : checkCells p283 (-131072000) [((-122773504), true), ((-114475008), false), ((-97878016), false), ((-64684032), false), (1703936, false), (2555904, false), (53706752, false), (79282176, false), (92069888, false), (98463744, false), (101660672, false), (104857600, true)] 104857600 = true := by decide
private theorem h283_c1 : checkCells p283 104857600 [(108789760, true), (110755840, true), (112721920, true), (115998720, true), (117637120, true), (119275520, true), (120586240, false), (121896960, true), (123207680, true), (124518400, true), (125337600, true), (126156800, false)] 126156800 = true := by decide
private theorem h283_c2 : checkCells p283 126156800 [(126976000, false), (127795200, true), (128286720, true), (128778240, true), (129269760, true), (129515520, true), (129761280, true), (129957888, true), (130154496, true), (130351104, false), (130547712, false), (130744320, false)] 130744320 = true := by decide
private theorem h283_c3 : checkCells p283 130744320 [(130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_283 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((1703936 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((2555904 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((851968 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((1703936 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((2310144 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((3080192 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h283_hdr h283_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h283_hdr h283_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h283_hdr h283_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h283_hdr h283_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h283_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (hc3))))

private def p361 : LeafParams :=
  ⟨240123904, 3407872, 3620864, 212992, 425984, 0, 192512, 345798, 563489, 301, [(104857600, 112721920, 152544), (112721920, 119275520, 257799), (119275520, 124518400, 365976), (124518400, 127795200, 560185), (127795200, 129761280, 609630), (129761280, 130547712, 846439), (130547712, 130940928, 6375711), (130940928, 131072000, 6375711)]⟩
private theorem h361_hdr : checkLeafHeader p361 = true := by decide
private theorem h361_c0 : checkCells p361 (-131072000) [((-126869504), true), ((-122667008), false), ((-114262016), false), ((-97452032), false), ((-63832064), false), (3407872, false), (3620864, false), (54239232, false), (79548416, false), (92203008, false), (98530304, false), (101693952, false)] 101693952 = true := by decide
private theorem h361_c1 : checkCells p361 101693952 [(103275776, false), (104066688, false), (104462144, false), (104857600, true), (108789760, false), (109772800, false), (110755840, false), (111738880, true), (112230400, true), (112476160, false), (112721920, false), (113541120, false)] 113541120 = true := by decide
private theorem h361_c2 : checkCells p361 113541120 [(114360320, false), (115998720, false), (116817920, false), (117637120, true), (118046720, true), (118456320, true), (118865920, true), (119070720, false), (119275520, true), (119603200, false), (119930880, false), (120586240, false)] 120586240 = true := by decide
private theorem h361_c3 : checkCells p361 120586240 [(121896960, false), (122552320, false), (122880000, true), (123207680, true), (123535360, true), (123863040, true), (124190720, true), (124272640, false), (124354560, true), (124518400, true), (124928000, false), (125337600, false)] 125337600 = true := by decide
private theorem h361_c4 : checkCells p361 125337600 [(126156800, false), (126976000, false), (127385600, false), (127590400, false), (127692800, true), (127744000, true), (127795200, true), (127856640, true), (127918080, false), (128040960, false), (128286720, true), (128532480, true)] 128532480 = true := by decide
private theorem h361_c5 : checkCells p361 128532480 [(128778240, true), (129024000, false), (129269760, false), (129515520, false), (129761280, false), (130154496, false), (130351104, false), (130375680, true), (130400256, false), (130449408, false), (130547712, false), (130940928, false)] 130940928 = true := by decide
private theorem h361_c6 : checkCells p361 130940928 [(131006464, false), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_361 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3407872 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3620864 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((212992 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((425984 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((192512 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h361_hdr h361_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h361_hdr h361_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h361_hdr h361_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h361_hdr h361_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h361_hdr h361_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h361_hdr h361_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc6 := checkCells_cons_sound h361_hdr h361_c6 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h361_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (intervalNeg_trans hc5 (hc6)))))))

private def p386 : LeafParams :=
  ⟨240123904, 3620864, 3833856, 425984, 638976, 385024, 770048, 348837, 556968, 25315, [(104857600, 112721920, 150372), (112721920, 119275520, 248512), (119275520, 124518400, 363315), (124518400, 127795200, 527085), (127795200, 129761280, 742069), (129761280, 130547712, 859192), (130547712, 130940928, 859192), (130940928, 131072000, 859192)]⟩
private theorem h386_hdr : checkLeafHeader p386 = true := by decide
private theorem h386_c0 : checkCells p386 (-131072000) [((-126862848), true), ((-122653696), false), ((-114235392), false), ((-97398784), false), ((-63725568), false), (3620864, false), (3833856, false), (54345728, false), (79601664, false), (92229632, false), (98543616, false), (101700608, false)] 101700608 = true := by decide
private theorem h386_c1 : checkCells p386 101700608 [(103279104, false), (104857600, true), (108789760, false), (110755840, false), (111738880, false), (112230400, true), (112721920, true), (114360320, true), (115998720, false), (117637120, false), (118456320, false), (118865920, true)] 118865920 = true := by decide
private theorem h386_c2 : checkCells p386 118865920 [(119275520, true), (120586240, true), (121896960, false), (123207680, false), (123535360, false), (123863040, true), (124190720, true), (124518400, true), (125337600, true), (126156800, false), (126976000, false), (127385600, true)] 127385600 = true := by decide
private theorem h386_c3 : checkCells p386 127385600 [(127795200, true), (128286720, true), (128778240, false), (129269760, true), (129515520, true), (129638400, true), (129761280, true), (129859584, true), (129957888, true), (130154496, true), (130351104, true), (130449408, true)] 130449408 = true := by decide
private theorem h386_c4 : checkCells p386 130449408 [(130547712, true), (130596864, true), (130646016, true), (130744320, true), (130842624, false), (130940928, false), (131006464, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_386 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3620864 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3833856 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((425984 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((638976 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((385024 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((770048 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h386_hdr h386_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h386_hdr h386_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h386_hdr h386_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h386_hdr h386_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h386_hdr h386_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h386_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (hc4)))))

private def p401 : LeafParams :=
  ⟨240123904, 3833856, 4046848, 0, 212992, 385024, 577536, 348774, 559137, 17928, [(104857600, 112721920, 152268), (112721920, 119275520, 253806), (119275520, 124518400, 371887), (124518400, 127795200, 547331), (127795200, 129761280, 858899), (129761280, 130547712, 1089254), (130547712, 130940928, 1089254), (130940928, 131072000, 1089254)]⟩
private theorem h401_hdr : checkLeafHeader p401 = true := by decide
private theorem h401_c0 : checkCells p401 (-131072000) [((-126856192), true), ((-122640384), false), ((-114208768), false), ((-97345536), false), ((-63619072), false), (3833856, false), (4046848, false), (54452224, false), (79654912, false), (92256256, false), (98556928, false), (101707264, false)] 101707264 = true := by decide
private theorem h401_c1 : checkCells p401 101707264 [(103282432, false), (104070016, false), (104463808, true), (104857600, false), (108789760, false), (110755840, false), (111738880, false), (112230400, true), (112721920, true), (114360320, true), (115998720, false), (117637120, false)] 117637120 = true := by decide
private theorem h401_c2 : checkCells p401 117637120 [(118456320, false), (118865920, true), (119275520, true), (119930880, false), (120586240, false), (121896960, false), (123207680, false), (123863040, false), (124190720, true), (124518400, true), (125337600, true), (126156800, false)] 126156800 = true := by decide
private theorem h401_c3 : checkCells p401 126156800 [(126976000, false), (127180800, false), (127385600, true), (127590400, true), (127795200, false), (128286720, false), (128778240, false), (129269760, true), (129515520, true), (129638400, true), (129761280, true), (129859584, true)] 129859584 = true := by decide
private theorem h401_c4 : checkCells p401 129859584 [(129957888, false), (130154496, false), (130351104, true), (130449408, true), (130498560, false), (130547712, true), (130572288, false), (130596864, false), (130646016, false), (130744320, false), (130842624, false), (130940928, false)] 130940928 = true := by decide
private theorem h401_c5 : checkCells p401 130940928 [(131072000, false)] 131072000 = true := by decide
theorem s2_leaf_401 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3833856 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((4046848 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((212992 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((385024 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((577536 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h401_hdr h401_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h401_hdr h401_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h401_hdr h401_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h401_hdr h401_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h401_hdr h401_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h401_hdr h401_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h401_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p418 : LeafParams :=
  ⟨240123904, 3833856, 4259840, 425984, 851968, 770048, 1540096, 353022, 549235, 30437, [(104857600, 112721920, 149494), (112721920, 119275520, 245494), (119275520, 124518400, 367378), (124518400, 127795200, 541082), (127795200, 129761280, 713576), (129761280, 130547712, 713576), (130547712, 130940928, 713576), (130940928, 131072000, 713576)]⟩
private theorem h418_hdr : checkLeafHeader p418 = true := by decide
private theorem h418_c0 : checkCells p418 (-131072000) [((-128964096), true), ((-126856192), false), ((-122640384), false), ((-114208768), false), ((-97345536), false), ((-63619072), false), (3833856, false), (4259840, false), (54558720, false), (79708160, false), (92282880, false), (98570240, false)] 98570240 = true := by decide
private theorem h418_c1 : checkCells p418 98570240 [(101713920, false), (103285760, false), (104071680, true), (104464640, true), (104857600, true), (108789760, true), (110755840, false), (111247360, true), (111738880, true), (112230400, true), (112721920, true), (114360320, true)] 114360320 = true := by decide
private theorem h418_c2 : checkCells p418 114360320 [(115998720, false), (117637120, false), (118046720, true), (118456320, true), (119275520, true), (120586240, true), (121896960, false), (122552320, false), (122880000, false), (123207680, true), (123535360, true), (123863040, true)] 123863040 = true := by decide
private theorem h418_c3 : checkCells p418 123863040 [(124518400, true), (125337600, true), (126156800, false), (126361600, true), (126566400, true), (126771200, true), (126976000, true), (127180800, true), (127385600, true), (127590400, true), (127795200, true), (128040960, true)] 128040960 = true := by decide
private theorem h418_c4 : checkCells p418 128040960 [(128286720, false), (128778240, false), (129269760, true), (129515520, true), (129638400, true), (129761280, true), (129859584, true), (129957888, true), (130056192, true), (130154496, true), (130203648, true), (130252800, true)] 130252800 = true := by decide
private theorem h418_c5 : checkCells p418 130252800 [(130301952, true), (130351104, true), (130400256, true), (130449408, true), (130498560, true), (130523136, true), (130547712, true), (130572288, true), (130596864, true), (130646016, true), (130695168, true), (130744320, true)] 130744320 = true := by decide
private theorem h418_c6 : checkCells p418 130744320 [(130793472, true), (130842624, true), (130940928, false), (131006464, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_418 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3833856 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((4259840 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((425984 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((851968 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((770048 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((1540096 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h418_hdr h418_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h418_hdr h418_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h418_hdr h418_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h418_hdr h418_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h418_hdr h418_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h418_hdr h418_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc6 := checkCells_cons_sound h418_hdr h418_c6 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h418_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (intervalNeg_trans hc5 (hc6)))))))

private def p432 : LeafParams :=
  ⟨240123904, 4259840, 4472832, 0, 212992, 192512, 385024, 351015, 557427, 17744, [(104857600, 112721920, 153582), (112721920, 119275520, 253742), (119275520, 124518400, 376517), (124518400, 127795200, 541362), (127795200, 129761280, 835846), (129761280, 130547712, 1077903), (130547712, 130940928, 1077903), (130940928, 131072000, 1077903)]⟩
private theorem h432_hdr : checkLeafHeader p432 = true := by decide
private theorem h432_c0 : checkCells p432 (-131072000) [((-126842880), true), ((-122613760), false), ((-114155520), false), ((-97239040), false), ((-63406080), false), (4259840, false), (4472832, false), (54665216, false), (79761408, false), (92309504, false), (98583552, false), (101720576, false)] 101720576 = true := by decide
private theorem h432_c1 : checkCells p432 101720576 [(103289088, false), (104073344, false), (104465472, false), (104857600, true), (108789760, false), (110755840, true), (111738880, true), (112230400, false), (112476160, true), (112721920, true), (113541120, true), (114360320, false)] 114360320 = true := by decide
private theorem h432_c2 : checkCells p432 114360320 [(115998720, false), (117637120, true), (118456320, false), (118865920, false), (119070720, true), (119275520, true), (119930880, true), (120586240, false), (121896960, false), (123207680, true), (123863040, false), (124026880, false)] 124026880 = true := by decide
private theorem h432_c3 : checkCells p432 124026880 [(124190720, true), (124518400, true), (124928000, false), (125337600, false), (126156800, false), (126976000, false), (127385600, false), (127590400, true), (127795200, true), (128286720, false), (128778240, false), (129269760, false)] 129269760 = true := by decide
private theorem h432_c4 : checkCells p432 129269760 [(129392640, true), (129515520, true), (129576960, true), (129638400, true), (129699840, true), (129761280, true), (129859584, true), (129957888, false), (130154496, false), (130351104, true), (130449408, true), (130498560, false)] 130498560 = true := by decide
private theorem h432_c5 : checkCells p432 130498560 [(130547712, true), (130572288, true), (130596864, false), (130646016, false), (130744320, false), (130842624, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_432 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((4259840 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((4472832 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((212992 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((192512 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((385024 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h432_hdr h432_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h432_hdr h432_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h432_hdr h432_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h432_hdr h432_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h432_hdr h432_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h432_hdr h432_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h432_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p452 : LeafParams :=
  ⟨240123904, 4685824, 4712448, 0, 212992, 0, 96256, 351746, 558263, 102, [(104857600, 112721920, 153626), (112721920, 119275520, 259677), (119275520, 124518400, 378591), (124518400, 127795200, 551845), (127795200, 129761280, 799563), (129761280, 130547712, 800124), (130547712, 130940928, 3283902), (130940928, 131072000, 12101019)]⟩
private theorem h452_hdr : checkLeafHeader p452 = true := by decide
private theorem h452_c0 : checkCells p452 (-131072000) [((-122587136), false), ((-114102272), false), ((-97132544), false), ((-63193088), false), (4685824, false), (4712448, false), (54785024, false), (79821312, false), (92339456, false), (98598528, false), (101728064, false), (103292832, false)] 103292832 = true := by decide
private theorem h452_c1 : checkCells p452 103292832 [(104857600, false), (108789760, false), (110755840, false), (111738880, false), (112721920, false), (114360320, false), (115998720, false), (117637120, false), (118456320, false), (119275520, true), (119930880, false), (120586240, false)] 120586240 = true := by decide
private theorem h452_c2 : checkCells p452 120586240 [(121896960, false), (122552320, false), (123207680, false), (123863040, true), (124190720, false), (124354560, false), (124518400, false), (124928000, false), (125337600, false), (126156800, false), (126976000, false), (127385600, false)] 127385600 = true := by decide
private theorem h452_c3 : checkCells p452 127385600 [(127590400, false), (127795200, false), (128286720, true), (128778240, false), (129269760, false), (129515520, false), (129638400, false), (129761280, false), (129957888, true), (130154496, false), (130351104, false), (130547712, false)] 130547712 = true := by decide
private theorem h452_c4 : checkCells p452 130547712 [(130744320, false), (130940928, false), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_452 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((4685824 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((4712448 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((212992 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((96256 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h452_hdr h452_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h452_hdr h452_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h452_hdr h452_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h452_hdr h452_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h452_hdr h452_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h452_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (hc4)))))

private def p468 : LeafParams :=
  ⟨240123904, 4685824, 4898816, 0, 212992, 192512, 385024, 358869, 546977, 17913, [(104857600, 112721920, 183710), (112721920, 119275520, 254390), (119275520, 124518400, 381321), (124518400, 127795200, 547629), (127795200, 129761280, 844576), (129761280, 130547712, 1088652), (130547712, 130940928, 1088652), (130940928, 131072000, 1088652)]⟩
private theorem h468_hdr : checkLeafHeader p468 = true := by decide
private theorem h468_c0 : checkCells p468 (-131072000) [((-126829568), true), ((-122587136), false), ((-114102272), false), ((-97132544), false), ((-63193088), false), (4685824, false), (4898816, false), (54878208, false), (79867904, false), (92362752, false), (98610176, false), (101733888, false)] 101733888 = true := by decide
private theorem h468_c1 : checkCells p468 101733888 [(103295744, false), (104076672, false), (104467136, false), (104857600, false), (108789760, false), (110755840, false), (112721920, false), (114360320, false), (115998720, false), (117637120, true), (118456320, false), (118865920, false)] 118865920 = true := by decide
private theorem h468_c2 : checkCells p468 118865920 [(119275520, true), (119930880, false), (120586240, false), (121896960, false), (123207680, false), (123863040, false), (124190720, true), (124518400, true), (125337600, true), (126156800, false), (126976000, false), (127385600, false)] 127385600 = true := by decide
private theorem h468_c3 : checkCells p468 127385600 [(127590400, true), (127795200, false), (128286720, false), (128778240, false), (129269760, false), (129515520, true), (129638400, true), (129761280, true), (129859584, true), (129957888, false), (130154496, false), (130351104, false)] 130351104 = true := by decide
private theorem h468_c4 : checkCells p468 130351104 [(130449408, false), (130547712, true), (130596864, false), (130646016, false), (130744320, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_468 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((4685824 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((4898816 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((212992 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((192512 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((385024 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h468_hdr h468_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h468_hdr h468_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h468_hdr h468_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h468_hdr h468_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h468_hdr h468_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h468_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (hc4)))))

private def p498 : LeafParams :=
  ⟨240123904, 4259840, 5111808, 851968, 1277952, 770048, 1540096, 381370, 506862, 37759, [(91750400, 104857600, 55517), (104857600, 112721920, 179354), (112721920, 119275520, 268737), (119275520, 124518400, 383252), (124518400, 127795200, 525936), (127795200, 129761280, 631198), (129761280, 130547712, 631198), (130547712, 130940928, 631198), (130940928, 131072000, 631198)]⟩
private theorem h498_hdr : checkLeafHeader p498 = true := by decide
private theorem h498_c0 : checkCells p498 (-131072000) [((-122613760), true), ((-114155520), false), ((-97239040), false), ((-63406080), false), (4259840, false), (5111808, false), (48431104, false), (70090752, false), (91750400, false), (98304000, false), (101580800, false), (103219200, false)] 103219200 = true := by decide
private theorem h498_c1 : checkCells p498 103219200 [(104857600, true), (108789760, true), (110755840, false), (111738880, true), (112721920, true), (114360320, true), (115998720, false), (117637120, false), (118456320, true), (119275520, true), (120586240, true), (121896960, false)] 121896960 = true := by decide
private theorem h498_c2 : checkCells p498 121896960 [(123207680, true), (123863040, true), (124518400, true), (125337600, true), (126156800, false), (126976000, true), (127385600, true), (127795200, true), (128286720, true), (128778240, true), (129269760, true), (129515520, true)] 129515520 = true := by decide
private theorem h498_c3 : checkCells p498 129515520 [(129761280, true), (129957888, true), (130154496, true), (130351104, true), (130547712, true), (130744320, true), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_498 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((4259840 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((5111808 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((851968 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((1277952 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((770048 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((1540096 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h498_hdr h498_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h498_hdr h498_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h498_hdr h498_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h498_hdr h498_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h498_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (hc3))))

private def p509 : LeafParams :=
  ⟨240123904, 4259840, 5111808, 851968, 1703936, 1540096, 3080192, 377496, 508524, 45060, [(91750400, 104857600, 32677), (104857600, 112721920, 170905), (112721920, 119275520, 271328), (119275520, 124518400, 396086), (124518400, 127795200, 519780), (127795200, 129761280, 519780), (129761280, 130547712, 519780), (130547712, 130940928, 519780), (130940928, 131072000, 519780)]⟩
private theorem h509_hdr : checkLeafHeader p509 = true := by decide
private theorem h509_c0 : checkCells p509 (-131072000) [((-122613760), true), ((-114155520), false), ((-97239040), false), ((-63406080), false), (4259840, false), (5111808, false), (48431104, false), (70090752, false), (91750400, false), (98304000, false), (101580800, false), (102400000, true)] 102400000 = true := by decide
private theorem h509_c1 : checkCells p509 102400000 [(103219200, true), (104038400, true), (104857600, true), (108789760, true), (110755840, true), (112721920, true), (115998720, true), (117637120, true), (119275520, true), (120586240, false), (121241600, false), (121896960, true)] 121896960 = true := by decide
private theorem h509_c2 : checkCells p509 121896960 [(123207680, true), (123863040, true), (124518400, true), (125337600, true), (126156800, false), (126976000, true), (127795200, true), (128286720, true), (128778240, true), (129269760, true), (129515520, true), (129761280, true)] 129761280 = true := by decide
private theorem h509_c3 : checkCells p509 129761280 [(129957888, true), (130154496, true), (130351104, true), (130547712, true), (130744320, true), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_509 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((4259840 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((5111808 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((851968 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((1703936 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((1540096 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((3080192 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h509_hdr h509_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h509_hdr h509_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h509_hdr h509_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h509_hdr h509_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h509_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (hc3))))

private def p550 : LeafParams :=
  ⟨240123904, 5111808, 6815744, 0, 1703936, 3080192, 6160384, 400676, 469267, 56723, [(91750400, 104857600, 64031), (104857600, 112721920, 231277), (112721920, 119275520, 328640), (119275520, 124518400, 406911), (124518400, 127795200, 406911), (127795200, 129761280, 406911), (129761280, 130547712, 406911), (130547712, 130940928, 406911), (130940928, 131072000, 406911)]⟩
private theorem h550_hdr : checkLeafHeader p550 = true := by decide
private theorem h550_c0 : checkCells p550 (-131072000) [((-122560512), true), ((-114049024), true), ((-97026048), false), ((-62980096), false), (5111808, false), (6815744, false), (49283072, false), (70516736, false), (91750400, false), (98304000, false), (99942400, true), (101580800, true)] 101580800 = true := by decide
private theorem h550_c1 : checkCells p550 101580800 [(103219200, true), (104857600, true), (105840640, true), (106332160, false), (106823680, true), (108789760, true), (112721920, true), (112926720, false), (113131520, true), (113541120, true), (114360320, true), (115998720, true)] 115998720 = true := by decide
private theorem h550_c2 : checkCells p550 115998720 [(117637120, true), (119275520, true), (120586240, true), (121896960, true), (123207680, true), (124518400, true), (124928000, true), (125337600, true), (126156800, true), (126566400, true), (126976000, true), (127180800, true)] 127180800 = true := by decide
private theorem h550_c3 : checkCells p550 127180800 [(127385600, true), (127590400, true), (127795200, true), (128040960, true), (128286720, true), (128532480, true), (128778240, true), (129269760, true), (129761280, true), (130547712, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_550 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((5111808 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((6815744 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((1703936 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((3080192 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((6160384 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h550_hdr h550_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h550_hdr h550_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h550_hdr h550_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h550_hdr h550_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h550_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (hc3))))

private def p562 : LeafParams :=
  ⟨240123904, 0, 3407872, 6815744, 8519680, 3080192, 6160384, 358382, 500573, 99087, [(91750400, 104857600, 18776), (104857600, 112721920, 156768), (112721920, 119275520, 203215), (119275520, 124518400, 227929), (124518400, 127795200, 227929), (127795200, 129761280, 227929), (129761280, 130547712, 227929), (130547712, 130940928, 227929), (130940928, 131072000, 227929)]⟩
private theorem h562_hdr : checkLeafHeader p562 = true := by decide
private theorem h562_c0 : checkCells p562 (-131072000) [((-122880000), true), ((-114688000), true), ((-98304000), false), ((-65536000), false), (0, false), (3407872, false), (47579136, false), (69664768, false), (91750400, false), (98304000, false), (101580800, true), (103219200, true)] 103219200 = true := by decide
private theorem h562_c1 : checkCells p562 103219200 [(104857600, true), (105840640, true), (106823680, true), (108789760, true), (112721920, true), (113541120, true), (114360320, true), (115998720, true), (117637120, true), (119275520, true), (120586240, true), (121896960, true)] 121896960 = true := by decide
private theorem h562_c2 : checkCells p562 121896960 [(123207680, true), (124518400, true), (125337600, true), (126156800, true), (127795200, true), (128778240, true), (129761280, true), (130547712, true), (130940928, true), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_562 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3407872 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((6815744 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((8519680 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((3080192 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((6160384 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h562_hdr h562_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h562_hdr h562_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h562_hdr h562_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h562_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (hc2)))

private def p564 : LeafParams :=
  ⟨240123904, 0, 3407872, 10223616, 13631488, 0, 3080192, 360988, 510549, 0, [(91750400, 104857600, 12124), (104857600, 112721920, 48261), (112721920, 119275520, 48261), (119275520, 124518400, 467371), (124518400, 127795200, 2064946), (127795200, 129761280, 2064946), (129761280, 130547712, 2064946), (130547712, 130940928, 2064946), (130940928, 131072000, 2064946)]⟩
private theorem h564_hdr : checkLeafHeader p564 = true := by decide
private theorem h564_c0 : checkCells p564 (-131072000) [((-98304000), true), ((-65536000), false), (0, false), (3407872, false), (47579136, false), (69664768, false), (91750400, false), (104857600, false), (112721920, false), (119275520, true), (120586240, false), (121896960, true)] 121896960 = true := by decide
private theorem h564_c1 : checkCells p564 121896960 [(124518400, false), (127795200, false), (129761280, false), (130547712, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_564 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3407872 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((10223616 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((13631488 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((3080192 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h564_hdr h564_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h564_hdr h564_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h564_hdr hbR (intervalNeg_trans hc0 (hc1))

private def p581 : LeafParams :=
  ⟨240123904, 6815744, 8519680, 0, 1703936, 3080192, 6160384, 404017, 467251, 56671, [(91750400, 104857600, 55052), (104857600, 112721920, 228396), (112721920, 119275520, 326758), (119275520, 124518400, 405711), (124518400, 127795200, 405711), (127795200, 129761280, 405711), (129761280, 130547712, 405711), (130547712, 130940928, 405711), (130940928, 131072000, 405711)]⟩
private theorem h581_hdr : checkLeafHeader p581 = true := by decide
private theorem h581_c0 : checkCells p581 (-131072000) [((-113836032), true), ((-96600064), false), ((-62128128), false), (6815744, false), (8519680, false), (50135040, false), (70942720, false), (91750400, false), (98304000, false), (104857600, true), (105840640, false), (106823680, true)] 106823680 = true := by decide
private theorem h581_c1 : checkCells p581 106823680 [(108789760, true), (112721920, true), (114360320, true), (115998720, true), (119275520, true), (121896960, true), (124518400, true), (126156800, true), (127795200, true), (128286720, true), (128778240, true), (129761280, true)] 129761280 = true := by decide
private theorem h581_c2 : checkCells p581 129761280 [(130547712, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_581 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((6815744 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((8519680 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((1703936 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((3080192 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((6160384 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h581_hdr h581_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h581_hdr h581_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h581_hdr h581_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h581_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (hc2)))

private def p608 : LeafParams :=
  ⟨240123904, 40894464, 54525952, 0, 27262976, 0, 6160384, 418619, 498418, 18601, [(119275520, 124518400, 715127), (124518400, 127795200, 715127), (127795200, 129761280, 715127), (129761280, 130547712, 715127), (130547712, 130940928, 715127), (130940928, 131072000, 715127)]⟩
private theorem h608_hdr : checkLeafHeader p608 = true := by decide
private theorem h608_c0 : checkCells p608 (-131072000) [((-120324096), false), ((-109576192), true), ((-98828288), true), ((-88080384), true), ((-45088768), true), ((-2097152), false), (40894464, false), (54525952, false), (86900736, false), (103088128, false), (119275520, false), (124518400, false)] 124518400 = true := by decide
private theorem h608_c1 : checkCells p608 124518400 [(127795200, false), (129761280, false), (130547712, true), (130940928, true), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_608 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((40894464 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((54525952 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((27262976 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((6160384 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h608_hdr h608_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h608_hdr h608_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h608_hdr hbR (intervalNeg_trans hc0 (hc1))

end Erdos1038.Stage2Cert08
