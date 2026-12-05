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
# Stage 2 Pure-Kernel Leaf Certificates — Shard 18

Verifies 26 Stage-2 leaves (1398 adaptive `t`-cells) using pure-kernel `by decide`.
-/

@[expose] public section

open scoped Real
open Polynomial Erdos1038.Canonical Erdos1038.CellEval

namespace Erdos1038.Stage2Cert18

private def p29 : LeafParams :=
  ⟨240123904, 851968, 1277952, 0, 851968, 1540096, 2310144, 220285, 723010, 28873, [(119275520, 124518400, 219026), (124518400, 127795200, 360548), (127795200, 129761280, 402320), (129761280, 130547712, 402320), (130547712, 130940928, 402320), (130940928, 131072000, 402320)]⟩
private theorem h29_hdr : checkLeafHeader p29 = true := by decide
private theorem h29_c0 : checkCells p29 (-131072000) [((-126949376), true), ((-122826752), false), ((-114581504), false), ((-98091008), false), ((-65110016), false), (851968, false), (1277952, false), (60276736, false), (89776128, false), (104525824, false), (111900672, false), (115588096, false)] 115588096 = true := by decide
private theorem h29_c1 : checkCells p29 115588096 [(117431808, true), (118353664, true), (119275520, true), (121896960, false), (123207680, true), (123863040, true), (124518400, true), (125337600, false), (126156800, false), (126976000, true), (127385600, true), (127795200, true)] 127795200 = true := by decide
private theorem h29_c2 : checkCells p29 127795200 [(128040960, true), (128286720, true), (128778240, true), (129024000, true), (129269760, true), (129515520, true), (129761280, false), (129957888, false), (130154496, false), (130547712, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_29 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((851968 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((1277952 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((851968 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((1540096 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((2310144 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h29_hdr h29_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h29_hdr h29_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h29_hdr h29_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h29_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (hc2)))

private def p61 : LeafParams :=
  ⟨240123904, 2342912, 2449408, 0, 212992, 0, 192512, 279410, 653034, 9029, [(112721920, 119275520, 170057), (119275520, 124518400, 294181), (124518400, 127795200, 483509), (127795200, 129761280, 594272), (129761280, 130547712, 876234), (130547712, 130940928, 2999255), (130940928, 131072000, 2999255)]⟩
private theorem h61_hdr : checkLeafHeader p61 = true := by decide
private theorem h61_c0 : checkCells p61 (-131072000) [((-128987392), true), ((-126902784), false), ((-122733568), false), ((-114395136), false), ((-97718272), false), ((-64364544), false), (2342912, false), (2449408, false), (57585664, false), (85153792, false), (98937856, false), (105829888, false)] 105829888 = true := by decide
private theorem h61_c1 : checkCells p61 105829888 [(109275904, false), (110998912, false), (111429664, false), (111645040, true), (111860416, true), (112075792, true), (112291168, true), (112506544, false), (112721920, true), (115998720, true), (116817920, false), (117637120, true)] 117637120 = true := by decide
private theorem h61_c2 : checkCells p61 117637120 [(118046720, true), (118251520, true), (118456320, true), (118661120, true), (118865920, true), (119070720, true), (119173120, true), (119275520, true), (119930880, true), (120586240, false), (121896960, false), (122552320, true)] 122552320 = true := by decide
private theorem h61_c3 : checkCells p61 122552320 [(122880000, true), (123207680, true), (123535360, true), (123699200, true), (123863040, true), (124190720, true), (124272640, false), (124354560, true), (124518400, true), (124928000, false), (125337600, false), (126156800, false)] 126156800 = true := by decide
private theorem h61_c4 : checkCells p61 126156800 [(126976000, false), (127385600, true), (127590400, false), (127692800, true), (127795200, true), (127918080, true), (128040960, false), (128286720, true), (128532480, true), (128778240, true), (128901120, true), (129024000, true)] 129024000 = true := by decide
private theorem h61_c5 : checkCells p61 129024000 [(129146880, true), (129269760, true), (129515520, true), (129546240, false), (129561600, false), (129576960, true), (129638400, true), (129761280, true), (129957888, false), (130154496, false), (130351104, false), (130354176, false)] 130354176 = true := by decide
private theorem h61_c6 : checkCells p61 130354176 [(130357248, true), (130363392, true), (130375680, true), (130400256, false), (130449408, false), (130547712, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_61 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((2342912 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((2449408 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((212992 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((192512 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h61_hdr h61_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h61_hdr h61_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h61_hdr h61_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h61_hdr h61_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h61_hdr h61_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h61_hdr h61_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc6 := checkCells_cons_sound h61_hdr h61_c6 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h61_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (intervalNeg_trans hc5 (hc6)))))))

private def p63 : LeafParams :=
  ⟨240123904, 2449408, 2555904, 106496, 212992, 0, 192512, 279754, 652872, 13043, [(112721920, 119275520, 167080), (119275520, 124518400, 308252), (124518400, 127795200, 454007), (127795200, 129761280, 729689), (129761280, 130547712, 1051549), (130547712, 130940928, 1260273), (130940928, 131072000, 1260273)]⟩
private theorem h63_hdr : checkLeafHeader p63 = true := by decide
private theorem h63_c0 : checkCells p63 (-131072000) [((-126899456), true), ((-122726912), false), ((-114381824), false), ((-97691648), false), ((-64311296), false), (2449408, false), (2555904, false), (57638912, false), (85180416, false), (98951168, false), (105836544, false), (109279232, false)] 109279232 = true := by decide
private theorem h63_c1 : checkCells p63 109279232 [(111000576, false), (111861248, true), (112291584, false), (112506752, false), (112721920, false), (115998720, false), (117637120, true), (118456320, true), (118865920, false), (119275520, true), (120586240, true), (121896960, false)] 121896960 = true := by decide
private theorem h63_c2 : checkCells p63 121896960 [(123207680, true), (123863040, false), (124190720, false), (124354560, true), (124518400, false), (124928000, false), (125337600, false), (126156800, false), (126976000, true), (127385600, false), (127590400, false), (127795200, true)] 127795200 = true := by decide
private theorem h63_c3 : checkCells p63 127795200 [(128286720, false), (128778240, false), (129269760, false), (129515520, false), (129638400, false), (129761280, true), (129957888, false), (130154496, false), (130351104, false), (130449408, true), (130498560, true), (130547712, true)] 130547712 = true := by decide
private theorem h63_c4 : checkCells p63 130547712 [(130596864, true), (130646016, false), (130744320, false), (130842624, false), (130891776, false), (130940928, false), (130973696, false), (131006464, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_63 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((2449408 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((2555904 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((106496 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((212992 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((192512 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h63_hdr h63_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h63_hdr h63_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h63_hdr h63_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h63_hdr h63_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h63_hdr h63_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h63_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (hc4)))))

private def p64 : LeafParams :=
  ⟨240123904, 2342912, 2555904, 0, 212992, 192512, 385024, 279874, 651947, 15790, [(112721920, 119275520, 166542), (119275520, 124518400, 301577), (124518400, 127795200, 459055), (127795200, 129761280, 735620), (129761280, 130547712, 948791), (130547712, 130940928, 948791), (130940928, 131072000, 948791)]⟩
private theorem h64_hdr : checkLeafHeader p64 = true := by decide
private theorem h64_c0 : checkCells p64 (-131072000) [((-130029696), true), ((-128987392), false), ((-126902784), false), ((-122733568), false), ((-114395136), false), ((-97718272), false), ((-64364544), false), (2342912, false), (2555904, false), (57638912, false), (85180416, false), (98951168, false)] 98951168 = true := by decide
private theorem h64_c1 : checkCells p64 98951168 [(105836544, false), (109279232, false), (111000576, false), (111861248, false), (112291584, false), (112318480, false), (112345376, true), (112399168, true), (112506752, true), (112721920, true), (115998720, true), (117637120, true)] 117637120 = true := by decide
private theorem h64_c2 : checkCells p64 117637120 [(118456320, false), (118865920, false), (118917120, true), (118968320, true), (119070720, true), (119275520, true), (119930880, false), (120586240, false), (121896960, false), (123207680, true), (123863040, false), (124026880, false)] 124026880 = true := by decide
private theorem h64_c3 : checkCells p64 124026880 [(124108800, false), (124149760, true), (124190720, true), (124354560, true), (124518400, true), (124928000, false), (125337600, false), (126156800, false), (126976000, false), (127385600, false), (127398400, false), (127411200, true)] 127411200 = true := by decide
private theorem h64_c4 : checkCells p64 127411200 [(127436800, true), (127488000, true), (127590400, true), (127795200, true), (128286720, false), (128778240, false), (129269760, false), (129392640, true), (129515520, true), (129576960, true), (129607680, true), (129623040, true)] 129623040 = true := by decide
private theorem h64_c5 : checkCells p64 129623040 [(129638400, true), (129669120, true), (129699840, true), (129730560, true), (129761280, true), (129810432, true), (129859584, false), (129957888, false), (130154496, true), (130252800, true), (130351104, true), (130400256, true)] 130400256 = true := by decide
private theorem h64_c6 : checkCells p64 130400256 [(130424832, true), (130449408, true), (130473984, true), (130486272, true), (130498560, true), (130510848, true), (130523136, true), (130529280, true), (130535424, true), (130541568, true), (130547712, true), (130550784, true)] 130550784 = true := by decide
private theorem h64_c7 : checkCells p64 130550784 [(130553856, true), (130560000, true), (130572288, true), (130584576, true), (130596864, true), (130609152, true), (130621440, false), (130646016, false), (130695168, false), (130744320, false), (130842624, false), (130940928, false)] 130940928 = true := by decide
private theorem h64_c8 : checkCells p64 130940928 [(131072000, false)] 131072000 = true := by decide
theorem s2_leaf_64 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((2342912 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((2555904 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((212992 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((192512 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((385024 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h64_hdr h64_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h64_hdr h64_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h64_hdr h64_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h64_hdr h64_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h64_hdr h64_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h64_hdr h64_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc6 := checkCells_cons_sound h64_hdr h64_c6 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc7 := checkCells_cons_sound h64_hdr h64_c7 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc8 := checkCells_cons_sound h64_hdr h64_c8 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h64_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (intervalNeg_trans hc5 (intervalNeg_trans hc6 (intervalNeg_trans hc7 (hc8)))))))))

private def p72 : LeafParams :=
  ⟨240123904, 2129920, 2342912, 212992, 425984, 385024, 770048, 280661, 648987, 19012, [(112721920, 119275520, 166260), (119275520, 124518400, 294289), (124518400, 127795200, 462170), (127795200, 129761280, 708284), (129761280, 130547712, 907736), (130547712, 130940928, 907736), (130940928, 131072000, 907736)]⟩
private theorem h72_hdr : checkLeafHeader p72 = true := by decide
private theorem h72_c0 : checkCells p72 (-131072000) [((-126909440), true), ((-122746880), false), ((-114421760), false), ((-97771520), false), ((-64471040), false), (2129920, false), (2342912, false), (57532416, false), (85127168, false), (98924544, false), (105823232, false), (109272576, false)] 109272576 = true := by decide
private theorem h72_c1 : checkCells p72 109272576 [(110997248, false), (112721920, true), (115998720, false), (117637120, false), (118456320, false), (118865920, true), (119275520, true), (120586240, true), (121896960, false), (123207680, false), (123535360, false), (123863040, true)] 123863040 = true := by decide
private theorem h72_c2 : checkCells p72 123863040 [(124190720, true), (124518400, false), (125337600, false), (126156800, false), (126976000, false), (127385600, true), (127795200, true), (128286720, false), (128778240, false), (129024000, true), (129269760, true), (129392640, true)] 129392640 = true := by decide
private theorem h72_c3 : checkCells p72 129392640 [(129454080, true), (129484800, true), (129515520, true), (129546240, true), (129576960, true), (129607680, true), (129638400, true), (129699840, true), (129761280, true), (129859584, true), (129957888, false), (130154496, false)] 130154496 = true := by decide
private theorem h72_c4 : checkCells p72 130154496 [(130351104, true), (130449408, true), (130547712, true), (130596864, true), (130646016, true), (130695168, true), (130744320, true), (130793472, false), (130842624, false), (130940928, false), (131006464, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_72 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((2129920 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((2342912 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((212992 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((425984 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((385024 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((770048 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h72_hdr h72_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h72_hdr h72_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h72_hdr h72_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h72_hdr h72_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h72_hdr h72_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h72_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (hc4)))))

private def p80 : LeafParams :=
  ⟨240123904, 2129920, 2555904, 638976, 851968, 385024, 770048, 282290, 645665, 25862, [(112721920, 119275520, 162701), (119275520, 124518400, 288299), (124518400, 127795200, 436325), (127795200, 129761280, 600983), (129761280, 130547712, 659317), (130547712, 130940928, 659317), (130940928, 131072000, 659317)]⟩
private theorem h80_hdr : checkLeafHeader p80 = true := by decide
private theorem h80_c0 : checkCells p80 (-131072000) [((-128990720), true), ((-126909440), false), ((-122746880), false), ((-114421760), false), ((-97771520), false), ((-64471040), false), (2129920, false), (2555904, false), (57638912, false), (85180416, false), (98951168, false), (105836544, false)] 105836544 = true := by decide
private theorem h80_c1 : checkCells p80 105836544 [(109279232, false), (111000576, false), (111861248, false), (112291584, true), (112721920, true), (115998720, false), (117637120, false), (118456320, false), (118661120, true), (118865920, true), (119275520, true), (120586240, true)] 120586240 = true := by decide
private theorem h80_c2 : checkCells p80 120586240 [(121896960, false), (123207680, false), (123535360, false), (123699200, false), (123863040, true), (124190720, true), (124518400, true), (125337600, true), (126156800, false), (126976000, false), (127180800, true), (127385600, true)] 127385600 = true := by decide
private theorem h80_c3 : checkCells p80 127385600 [(127590400, true), (127795200, true), (128040960, true), (128286720, false), (128778240, false), (129269760, true), (129392640, true), (129515520, true), (129576960, true), (129638400, true), (129669120, true), (129699840, true)] 129699840 = true := by decide
private theorem h80_c4 : checkCells p80 129699840 [(129730560, true), (129745920, true), (129761280, true), (129785856, true), (129810432, true), (129859584, true), (129957888, true), (130056192, true), (130154496, true), (130203648, true), (130252800, true), (130301952, true)] 130301952 = true := by decide
private theorem h80_c5 : checkCells p80 130301952 [(130351104, true), (130400256, true), (130449408, true), (130498560, true), (130547712, true), (130572288, true), (130596864, true), (130646016, true), (130744320, true), (130842624, true), (130940928, true), (131006464, true)] 131006464 = true := by decide
private theorem h80_c6 : checkCells p80 131006464 [(131072000, true)] 131072000 = true := by decide
theorem s2_leaf_80 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((2129920 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((2555904 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((638976 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((851968 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((385024 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((770048 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h80_hdr h80_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h80_hdr h80_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h80_hdr h80_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h80_hdr h80_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h80_hdr h80_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h80_hdr h80_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc6 := checkCells_cons_sound h80_hdr h80_c6 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h80_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (intervalNeg_trans hc5 (hc6)))))))

private def p90 : LeafParams :=
  ⟨240123904, 1703936, 2129920, 851968, 1277952, 0, 385024, 276129, 654605, 0, [(112721920, 119275520, 156917), (119275520, 124518400, 300892), (124518400, 127795200, 337885), (127795200, 129761280, 337885), (129761280, 130547712, 3586903), (130547712, 130940928, 3586903), (130940928, 131072000, 3586903)]⟩
private theorem h90_hdr : checkLeafHeader p90 = true := by decide
private theorem h90_c0 : checkCells p90 (-131072000) [((-122773504), true), ((-114475008), false), ((-97878016), false), ((-64684032), false), (1703936, false), (2129920, false), (57425920, false), (85073920, false), (98897920, false), (105809920, false), (109265920, false), (110993920, false)] 110993920 = true := by decide
private theorem h90_c1 : checkCells p90 110993920 [(112721920, false), (115998720, false), (117637120, false), (118456320, false), (119275520, false), (120586240, false), (121896960, false), (123207680, false), (123863040, false), (124518400, true), (125337600, true), (126156800, false)] 126156800 = true := by decide
private theorem h90_c2 : checkCells p90 126156800 [(126976000, false), (127795200, false), (128778240, false), (129269760, false), (129331200, false), (129392640, false), (129515520, false), (129761280, false), (130547712, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_90 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((1703936 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((2129920 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((851968 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((1277952 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((385024 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h90_hdr h90_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h90_hdr h90_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h90_hdr h90_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h90_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (hc2)))

private def p94 : LeafParams :=
  ⟨240123904, 2129920, 2555904, 851968, 1064960, 385024, 770048, 283040, 643978, 28648, [(112721920, 119275520, 160945), (119275520, 124518400, 284633), (124518400, 127795200, 420389), (127795200, 129761280, 550054), (129761280, 130547712, 614148), (130547712, 130940928, 614148), (130940928, 131072000, 614148)]⟩
private theorem h94_hdr : checkLeafHeader p94 = true := by decide
private theorem h94_c0 : checkCells p94 (-131072000) [((-128990720), true), ((-126909440), false), ((-122746880), false), ((-114421760), false), ((-97771520), false), ((-64471040), false), (2129920, false), (2555904, false), (57638912, false), (85180416, false), (98951168, false), (105836544, false)] 105836544 = true := by decide
private theorem h94_c1 : checkCells p94 105836544 [(109279232, false), (111000576, false), (112721920, true), (115998720, false), (117637120, false), (118456320, false), (118865920, true), (119275520, true), (120586240, true), (121896960, false), (123207680, false), (123535360, false)] 123535360 = true := by decide
private theorem h94_c2 : checkCells p94 123535360 [(123863040, true), (124190720, true), (124518400, true), (125337600, true), (126156800, false), (126976000, false), (127180800, true), (127385600, true), (127590400, true), (127795200, true), (128040960, true), (128286720, false)] 128286720 = true := by decide
private theorem h94_c3 : checkCells p94 128286720 [(128778240, false), (129024000, true), (129269760, true), (129392640, true), (129454080, true), (129484800, true), (129500160, true), (129515520, true), (129530880, true), (129546240, true), (129561600, true), (129576960, true)] 129576960 = true := by decide
private theorem h94_c4 : checkCells p94 129576960 [(129592320, true), (129607680, true), (129638400, true), (129669120, true), (129699840, true), (129730560, true), (129761280, true), (129810432, true), (129859584, true), (129957888, true), (130154496, true), (130351104, true)] 130351104 = true := by decide
private theorem h94_c5 : checkCells p94 130351104 [(130547712, true), (130646016, true), (130744320, false), (130940928, true), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_94 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((2129920 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((2555904 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((851968 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((1064960 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((385024 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((770048 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h94_hdr h94_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h94_hdr h94_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h94_hdr h94_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h94_hdr h94_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h94_hdr h94_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h94_hdr h94_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h94_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p128 : LeafParams :=
  ⟨240123904, 2555904, 2768896, 0, 212992, 577536, 770048, 282685, 647577, 16218, [(112721920, 119275520, 167905), (119275520, 124518400, 296255), (124518400, 127795200, 476170), (127795200, 129761280, 769146), (129761280, 130547712, 983271), (130547712, 130940928, 983271), (130940928, 131072000, 983271)]⟩
private theorem h128_hdr : checkLeafHeader p128 = true := by decide
private theorem h128_c0 : checkCells p128 (-131072000) [((-126896128), true), ((-122720256), false), ((-114368512), false), ((-97665024), false), ((-64258048), false), (2555904, false), (2768896, false), (57745408, false), (85233664, false), (98977792, false), (105849856, false), (109285888, false)] 109285888 = true := by decide
private theorem h128_c1 : checkCells p128 109285888 [(111003904, false), (112721920, true), (115998720, false), (117637120, false), (118456320, false), (118865920, true), (119275520, true), (120586240, false), (121896960, false), (123207680, false), (123535360, false), (123863040, true)] 123863040 = true := by decide
private theorem h128_c2 : checkCells p128 123863040 [(124190720, true), (124518400, false), (125337600, false), (126156800, false), (126976000, false), (127180800, true), (127385600, true), (127795200, true), (128286720, false), (128778240, false), (129269760, true), (129392640, true)] 129392640 = true := by decide
private theorem h128_c3 : checkCells p128 129392640 [(129515520, true), (129638400, true), (129699840, true), (129761280, true), (129859584, true), (129957888, false), (130154496, false), (130351104, true), (130449408, true), (130498560, false), (130547712, true), (130572288, true)] 130572288 = true := by decide
private theorem h128_c4 : checkCells p128 130572288 [(130596864, false), (130646016, false), (130744320, false), (130842624, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_128 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((2555904 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((2768896 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((212992 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((577536 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((770048 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h128_hdr h128_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h128_hdr h128_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h128_hdr h128_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h128_hdr h128_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h128_hdr h128_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h128_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (hc4)))))

private def p181 : LeafParams :=
  ⟨240123904, 3194880, 3248128, 0, 106496, 48128, 96256, 344277, 565830, 12318, [(104857600, 112721920, 155781), (112721920, 119275520, 256593), (119275520, 124518400, 386241), (124518400, 127795200, 544630), (127795200, 129761280, 843020), (129761280, 130547712, 1274591), (130547712, 130940928, 1509978), (130940928, 131072000, 1509978)]⟩
private theorem h181_hdr : checkLeafHeader p181 = true := by decide
private theorem h181_c0 : checkCells p181 (-131072000) [((-126876160), true), ((-122680320), false), ((-114288640), false), ((-97505280), false), ((-63938560), false), (3194880, false), (3248128, false), (54052864, false), (79455232, false), (92156416, false), (98507008, false), (101682304, false)] 101682304 = true := by decide
private theorem h181_c1 : checkCells p181 101682304 [(103269952, false), (104063776, true), (104460688, false), (104857600, false), (108789760, false), (110755840, true), (111738880, true), (112230400, false), (112721920, true), (113541120, false), (114360320, false), (115998720, false)] 115998720 = true := by decide
private theorem h181_c2 : checkCells p181 115998720 [(116817920, false), (117637120, false), (118456320, true), (118865920, false), (119275520, true), (119930880, false), (120586240, false), (121896960, false), (122552320, false), (123207680, false), (123535360, false), (123863040, false)] 123863040 = true := by decide
private theorem h181_c3 : checkCells p181 123863040 [(124190720, true), (124354560, false), (124518400, false), (124928000, false), (125337600, false), (126156800, false), (126566400, false), (126976000, false), (127385600, true), (127590400, false), (127692800, false), (127795200, false)] 127795200 = true := by decide
private theorem h181_c4 : checkCells p181 127795200 [(128040960, false), (128286720, false), (128778240, false), (129269760, false), (129515520, false), (129638400, false), (129699840, false), (129761280, false), (129957888, false), (130154496, false), (130351104, false), (130449408, false)] 130449408 = true := by decide
private theorem h181_c5 : checkCells p181 130449408 [(130498560, false), (130547712, true), (130596864, true), (130646016, false), (130744320, false), (130842624, false), (130940928, false), (131006464, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_181 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3194880 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3248128 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((106496 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((48128 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((96256 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h181_hdr h181_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h181_hdr h181_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h181_hdr h181_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h181_hdr h181_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h181_hdr h181_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h181_hdr h181_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h181_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p187 : LeafParams :=
  ⟨240123904, 3274752, 3288064, 0, 106496, 48128, 96256, 344424, 565769, 12314, [(104857600, 112721920, 155156), (112721920, 119275520, 256010), (119275520, 124518400, 386469), (124518400, 127795200, 544146), (127795200, 129761280, 842633), (129761280, 130547712, 1274095), (130547712, 130940928, 1509421), (130940928, 131072000, 1509421)]⟩
private theorem h187_hdr : checkLeafHeader p187 = true := by decide
private theorem h187_c0 : checkCells p187 (-131072000) [((-126873664), false), ((-122675328), false), ((-114278656), false), ((-97485312), false), ((-63898624), false), (3274752, false), (3288064, false), (54072832, false), (79465216, false), (92161408, false), (98509504, false), (101683552, false)] 101683552 = true := by decide
private theorem h187_c1 : checkCells p187 101683552 [(103270576, false), (104064088, false), (104460844, false), (104857600, false), (108789760, false), (110755840, true), (111738880, false), (112230400, false), (112721920, false), (113541120, false), (114360320, false), (115998720, false)] 115998720 = true := by decide
private theorem h187_c2 : checkCells p187 115998720 [(116817920, false), (117637120, false), (118456320, true), (118865920, false), (119275520, false), (119930880, false), (120586240, false), (121896960, false), (122552320, false), (123207680, false), (123863040, true), (124190720, false)] 124190720 = true := by decide
private theorem h187_c3 : checkCells p187 124190720 [(124354560, false), (124518400, false), (124928000, false), (125337600, false), (126156800, false), (126566400, false), (126976000, false), (127385600, true), (127590400, false), (127692800, false), (127795200, false), (128286720, true)] 128286720 = true := by decide
private theorem h187_c4 : checkCells p187 128286720 [(128778240, false), (129269760, false), (129515520, false), (129638400, false), (129699840, false), (129761280, false), (129957888, false), (130154496, false), (130351104, false), (130449408, false), (130498560, false), (130547712, true)] 130547712 = true := by decide
private theorem h187_c5 : checkCells p187 130547712 [(130596864, false), (130646016, false), (130744320, false), (130842624, false), (130940928, false), (131006464, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_187 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3274752 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3288064 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((106496 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((48128 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((96256 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h187_hdr h187_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h187_hdr h187_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h187_hdr h187_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h187_hdr h187_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h187_hdr h187_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h187_hdr h187_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h187_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p210 : LeafParams :=
  ⟨240123904, 3248128, 3274752, 106496, 212992, 0, 192512, 344881, 564627, 14627, [(104857600, 112721920, 154255), (112721920, 119275520, 253549), (119275520, 124518400, 382847), (124518400, 127795200, 532743), (127795200, 129761280, 832785), (129761280, 130547712, 1188381), (130547712, 130940928, 1419517), (130940928, 131072000, 1419517)]⟩
private theorem h210_hdr : checkLeafHeader p210 = true := by decide
private theorem h210_c0 : checkCells p210 (-131072000) [((-126874496), true), ((-122676992), false), ((-114281984), false), ((-97491968), false), ((-63911936), false), (3248128, false), (3274752, false), (54066176, false), (79461888, false), (92159744, false), (98508672, false), (101683136, false)] 101683136 = true := by decide
private theorem h210_c1 : checkCells p210 101683136 [(103270368, true), (103667176, true), (104063984, true), (104460792, true), (104659196, false), (104857600, false), (108789760, false), (109772800, false), (110755840, true), (111247360, true), (111738880, true), (112230400, true)] 112230400 = true := by decide
private theorem h210_c2 : checkCells p210 112230400 [(112476160, true), (112721920, true), (113541120, true), (114360320, false), (115998720, false), (116817920, false), (117637120, true), (118046720, true), (118456320, true), (118865920, true), (119070720, false), (119275520, true)] 119275520 = true := by decide
private theorem h210_c3 : checkCells p210 119275520 [(119930880, true), (120586240, false), (121896960, false), (122552320, false), (123207680, true), (123863040, true), (124190720, true), (124272640, false), (124354560, true), (124518400, true), (124928000, true), (125337600, false)] 125337600 = true := by decide
private theorem h210_c4 : checkCells p210 125337600 [(126156800, false), (126566400, false), (126976000, false), (127385600, true), (127590400, false), (127692800, true), (127795200, false), (128040960, false), (128286720, false), (128778240, false), (129269760, false), (129515520, false)] 129515520 = true := by decide
private theorem h210_c5 : checkCells p210 129515520 [(129638400, true), (129699840, true), (129761280, true), (129957888, true), (130154496, false), (130351104, false), (130400256, true), (130449408, true), (130473984, true), (130486272, true), (130498560, true), (130510848, true)] 130510848 = true := by decide
private theorem h210_c6 : checkCells p210 130510848 [(130523136, true), (130535424, true), (130547712, true), (130572288, true), (130596864, true), (130646016, true), (130695168, true), (130744320, true), (130793472, true), (130842624, true), (130867200, true), (130891776, true)] 130891776 = true := by decide
private theorem h210_c7 : checkCells p210 130891776 [(130916352, false), (130940928, false), (130957312, false), (130973696, false), (131006464, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_210 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3248128 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3274752 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((106496 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((212992 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((192512 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h210_hdr h210_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h210_hdr h210_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h210_hdr h210_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h210_hdr h210_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h210_hdr h210_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h210_hdr h210_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc6 := checkCells_cons_sound h210_hdr h210_c6 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc7 := checkCells_cons_sound h210_hdr h210_c7 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h210_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (intervalNeg_trans hc5 (intervalNeg_trans hc6 (hc7))))))))

private def p233 : LeafParams :=
  ⟨240123904, 2555904, 2768896, 425984, 638976, 0, 192512, 280967, 651223, 0, [(112721920, 119275520, 171903), (119275520, 124518400, 293588), (124518400, 127795200, 479878), (127795200, 129761280, 527177), (129761280, 130547712, 741706), (130547712, 130940928, 5779106), (130940928, 131072000, 5779106)]⟩
private theorem h233_hdr : checkLeafHeader p233 = true := by decide
private theorem h233_c0 : checkCells p233 (-131072000) [((-122720256), true), ((-114368512), false), ((-97665024), false), ((-64258048), false), (2555904, false), (2768896, false), (57745408, false), (85233664, false), (98977792, false), (105849856, false), (109285888, false), (111003904, false)] 111003904 = true := by decide
private theorem h233_c1 : checkCells p233 111003904 [(112721920, false), (115998720, false), (117637120, false), (118456320, false), (118865920, false), (119275520, false), (120586240, false), (121896960, false), (123207680, true), (123863040, false), (124190720, false), (124518400, false)] 124518400 = true := by decide
private theorem h233_c2 : checkCells p233 124518400 [(125337600, false), (126156800, false), (126976000, false), (127385600, false), (127590400, false), (127795200, false), (128040960, false), (128286720, false), (128778240, false), (129269760, false), (129761280, false), (130154496, false)] 130154496 = true := by decide
private theorem h233_c3 : checkCells p233 130154496 [(130351104, false), (130449408, false), (130547712, false), (130940928, false), (131006464, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_233 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((2555904 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((2768896 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((425984 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((638976 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((192512 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h233_hdr h233_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h233_hdr h233_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h233_hdr h233_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h233_hdr h233_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h233_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (hc3))))

private def p274 : LeafParams :=
  ⟨240123904, 2981888, 3407872, 1277952, 1703936, 770048, 1540096, 349550, 549711, 41466, [(104857600, 112721920, 145710), (112721920, 119275520, 239436), (119275520, 124518400, 346994), (124518400, 127795200, 462131), (127795200, 129761280, 525046), (129761280, 130547712, 525046), (130547712, 130940928, 525046), (130940928, 131072000, 525046)]⟩
private theorem h274_hdr : checkLeafHeader p274 = true := by decide
private theorem h274_c0 : checkCells p274 (-131072000) [((-126882816), true), ((-122693632), false), ((-114315264), false), ((-97558528), false), ((-64045056), false), (2981888, false), (3407872, false), (54132736, false), (79495168, false), (92176384, false), (98516992, false), (101687296, false)] 101687296 = true := by decide
private theorem h274_c1 : checkCells p274 101687296 [(103272448, false), (104065024, true), (104857600, true), (108789760, true), (110755840, false), (111738880, true), (112721920, true), (114360320, true), (115998720, false), (117637120, false), (118456320, true), (119275520, true)] 119275520 = true := by decide
private theorem h274_c2 : checkCells p274 119275520 [(120586240, true), (121896960, false), (122552320, false), (123207680, true), (123863040, true), (124518400, true), (125337600, true), (126156800, false), (126976000, true), (127385600, true), (127590400, true), (127795200, true)] 127795200 = true := by decide
private theorem h274_c3 : checkCells p274 127795200 [(127918080, true), (128040960, true), (128286720, true), (128778240, true), (129269760, true), (129515520, true), (129638400, true), (129761280, true), (129859584, true), (129957888, true), (130154496, true), (130351104, true)] 130351104 = true := by decide
private theorem h274_c4 : checkCells p274 130351104 [(130547712, true), (130744320, true), (130940928, true), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_274 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((2981888 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3407872 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((1277952 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((1703936 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((770048 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((1540096 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h274_hdr h274_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h274_hdr h274_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h274_hdr h274_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h274_hdr h274_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h274_hdr h274_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h274_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (hc4)))))

private def p292 : LeafParams :=
  ⟨240123904, 1703936, 2555904, 1703936, 2555904, 0, 770048, 339634, 564279, 0, [(104857600, 112721920, 144537), (112721920, 119275520, 244288), (119275520, 124518400, 275801), (124518400, 127795200, 275801), (127795200, 129761280, 917847), (129761280, 130547712, 4350554), (130547712, 130940928, 4350554), (130940928, 131072000, 4350554)]⟩
private theorem h292_hdr : checkLeafHeader p292 = true := by decide
private theorem h292_c0 : checkCells p292 (-131072000) [((-122773504), true), ((-114475008), false), ((-97878016), false), ((-64684032), false), (1703936, false), (2555904, false), (53706752, false), (79282176, false), (92069888, false), (98463744, false), (101660672, false), (103259136, false)] 103259136 = true := by decide
private theorem h292_c1 : checkCells p292 103259136 [(104857600, true), (108789760, false), (110755840, false), (111738880, false), (112721920, true), (114360320, true), (115998720, false), (117637120, false), (118456320, false), (118865920, true), (119275520, true), (119930880, true)] 119930880 = true := by decide
private theorem h292_c2 : checkCells p292 119930880 [(120586240, true), (121896960, true), (123207680, true), (124518400, true), (126156800, true), (126976000, false), (127795200, false), (128778240, false), (128901120, false), (128962560, false), (129024000, true), (129269760, false)] 129269760 = true := by decide
private theorem h292_c3 : checkCells p292 129269760 [(129761280, false), (130547712, false), (130940928, false), (131006464, false), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_292 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((1703936 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((2555904 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((1703936 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((2555904 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((770048 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h292_hdr h292_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h292_hdr h292_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h292_hdr h292_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h292_hdr h292_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h292_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (hc3))))

private def p337 : LeafParams :=
  ⟨240123904, 3421184, 3434496, 0, 106496, 0, 48128, 344742, 565936, 50, [(104857600, 112721920, 155121), (112721920, 119275520, 258286), (119275520, 124518400, 386641), (124518400, 127795200, 565404), (127795200, 129761280, 822404), (129761280, 130547712, 1329051), (130547712, 130940928, 1499371), (130940928, 131072000, 12641071)]⟩
private theorem h337_hdr : checkLeafHeader p337 = true := by decide
private theorem h337_c0 : checkCells p337 (-131072000) [((-126869088), false), ((-122666176), false), ((-114260352), false), ((-97448704), false), ((-63825408), false), (3421184, false), (3434496, false), (54146048, false), (79501824, false), (92179712, false), (98518656, false), (101688128, false)] 101688128 = true := by decide
private theorem h337_c1 : checkCells p337 101688128 [(103272864, false), (104857600, false), (108789760, false), (110755840, false), (111738880, false), (112230400, false), (112721920, false), (114360320, false), (115998720, false), (116817920, false), (117637120, false), (118456320, false)] 118456320 = true := by decide
private theorem h337_c2 : checkCells p337 118456320 [(118865920, false), (119275520, false), (119930880, false), (120586240, false), (121896960, false), (122552320, false), (123207680, false), (123863040, false), (124190720, false), (124518400, false), (124928000, false), (125337600, false)] 125337600 = true := by decide
private theorem h337_c3 : checkCells p337 125337600 [(126156800, false), (126976000, true), (127385600, false), (127590400, false), (127795200, false), (128040960, false), (128286720, false), (128778240, false), (129024000, false), (129269760, false), (129392640, false), (129515520, false)] 129515520 = true := by decide
private theorem h337_c4 : checkCells p337 129515520 [(129638400, false), (129699840, false), (129761280, false), (129957888, false), (130154496, false), (130351104, false), (130547712, false), (130744320, false), (130842624, false), (130891776, false), (130916352, false), (130940928, false)] 130940928 = true := by decide
private theorem h337_c5 : checkCells p337 130940928 [(131072000, false)] 131072000 = true := by decide
theorem s2_leaf_337 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3421184 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3434496 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((106496 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((48128 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h337_hdr h337_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h337_hdr h337_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h337_hdr h337_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h337_hdr h337_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h337_hdr h337_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h337_hdr h337_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h337_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p370 : LeafParams :=
  ⟨240123904, 3620864, 3833856, 212992, 425984, 0, 192512, 346751, 562572, 302, [(104857600, 112721920, 152092), (112721920, 119275520, 257645), (119275520, 124518400, 365906), (124518400, 127795200, 560178), (127795200, 129761280, 609627), (129761280, 130547712, 846507), (130547712, 130940928, 6375746), (130940928, 131072000, 6375746)]⟩
private theorem h370_hdr : checkLeafHeader p370 = true := by decide
private theorem h370_c0 : checkCells p370 (-131072000) [((-126862848), true), ((-122653696), false), ((-114235392), false), ((-97398784), false), ((-63725568), false), (3620864, false), (3833856, false), (54345728, false), (79601664, false), (92229632, false), (98543616, false), (101700608, false)] 101700608 = true := by decide
private theorem h370_c1 : checkCells p370 101700608 [(103279104, false), (104068352, false), (104462976, false), (104857600, true), (108789760, false), (110755840, true), (111738880, true), (112230400, false), (112721920, true), (113541120, false), (114360320, false), (115998720, false)] 115998720 = true := by decide
private theorem h370_c2 : checkCells p370 115998720 [(116817920, false), (117637120, false), (118456320, true), (118865920, true), (119070720, false), (119275520, false), (119930880, true), (120586240, false), (121896960, false), (122552320, false), (122880000, false), (123207680, true)] 123207680 = true := by decide
private theorem h370_c3 : checkCells p370 123207680 [(123535360, true), (123863040, true), (124190720, true), (124272640, false), (124354560, true), (124518400, false), (124928000, false), (125337600, false), (126156800, false), (126976000, false), (127385600, false), (127590400, false)] 127590400 = true := by decide
private theorem h370_c4 : checkCells p370 127590400 [(127692800, false), (127795200, true), (127918080, true), (128040960, false), (128286720, true), (128532480, true), (128778240, false), (129269760, true), (129761280, true), (130154496, false), (130351104, false), (130400256, true)] 130400256 = true := by decide
private theorem h370_c5 : checkCells p370 130400256 [(130449408, false), (130547712, false), (130940928, false), (131006464, false), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_370 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3620864 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3833856 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((212992 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((425984 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((192512 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h370_hdr h370_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h370_hdr h370_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h370_hdr h370_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h370_hdr h370_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h370_hdr h370_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h370_hdr h370_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h370_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p377 : LeafParams :=
  ⟨240123904, 3620864, 3833856, 212992, 425984, 385024, 770048, 348499, 558105, 21259, [(104857600, 112721920, 151105), (112721920, 119275520, 250937), (119275520, 124518400, 365896), (124518400, 127795200, 540147), (127795200, 129761280, 813549), (129761280, 130547712, 1018168), (130547712, 130940928, 1018168), (130940928, 131072000, 1018168)]⟩
private theorem h377_hdr : checkLeafHeader p377 = true := by decide
private theorem h377_c0 : checkCells p377 (-131072000) [((-126862848), true), ((-122653696), false), ((-114235392), false), ((-97398784), false), ((-63725568), false), (3620864, false), (3833856, false), (54345728, false), (79601664, false), (92229632, false), (98543616, false), (101700608, false)] 101700608 = true := by decide
private theorem h377_c1 : checkCells p377 101700608 [(103279104, false), (104068352, false), (104462976, true), (104857600, true), (108789760, false), (110755840, false), (111738880, false), (112230400, true), (112721920, true), (114360320, true), (115998720, false), (117637120, false)] 117637120 = true := by decide
private theorem h377_c2 : checkCells p377 117637120 [(118456320, false), (118865920, true), (119275520, true), (119930880, true), (120586240, false), (121896960, false), (123207680, false), (123535360, false), (123699200, false), (123863040, true), (124190720, true), (124518400, true)] 124518400 = true := by decide
private theorem h377_c3 : checkCells p377 124518400 [(125337600, true), (126156800, false), (126976000, false), (127180800, true), (127385600, true), (127590400, true), (127795200, false), (128286720, false), (128778240, false), (129024000, true), (129269760, true), (129392640, true)] 129392640 = true := by decide
private theorem h377_c4 : checkCells p377 129392640 [(129515520, true), (129576960, true), (129638400, true), (129699840, true), (129761280, true), (129859584, true), (129957888, false), (130154496, true), (130351104, true), (130449408, true), (130498560, true), (130547712, true)] 130547712 = true := by decide
private theorem h377_c5 : checkCells p377 130547712 [(130572288, true), (130596864, true), (130646016, true), (130695168, true), (130744320, true), (130793472, true), (130842624, true), (130891776, false), (130940928, false), (131006464, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_377 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3620864 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3833856 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((212992 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((425984 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((385024 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((770048 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h377_hdr h377_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h377_hdr h377_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h377_hdr h377_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h377_hdr h377_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h377_hdr h377_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h377_hdr h377_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h377_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p463 : LeafParams :=
  ⟨240123904, 4818944, 4845568, 0, 212992, 96256, 192512, 356596, 550976, 10651, [(104857600, 112721920, 172487), (112721920, 119275520, 257995), (119275520, 124518400, 369904), (124518400, 127795200, 569448), (127795200, 129761280, 695711), (129761280, 130547712, 1003688), (130547712, 130940928, 3259391), (130940928, 131072000, 3259391)]⟩
private theorem h463_hdr : checkLeafHeader p463 = true := by decide
private theorem h463_c0 : checkCells p463 (-131072000) [((-122578816), true), ((-114085632), false), ((-97099264), false), ((-63126528), false), (4818944, false), (4845568, false), (54851584, false), (79854592, false), (92356096, false), (98606848, false), (101732224, false), (103294912, false)] 103294912 = true := by decide
private theorem h463_c1 : checkCells p463 103294912 [(104076256, false), (104857600, true), (108789760, false), (110755840, false), (112721920, false), (114360320, false), (115998720, false), (117637120, true), (118456320, false), (118865920, false), (119275520, true), (119930880, false)] 119930880 = true := by decide
private theorem h463_c2 : checkCells p463 119930880 [(120586240, false), (121896960, false), (122552320, false), (123207680, false), (123863040, true), (124190720, false), (124518400, true), (125337600, true), (126156800, false), (126976000, false), (127385600, false), (127590400, false)] 127590400 = true := by decide
private theorem h463_c3 : checkCells p463 127590400 [(127795200, false), (128040960, false), (128286720, false), (128778240, false), (129269760, false), (129515520, false), (129638400, false), (129761280, false), (130154496, false), (130351104, false), (130449408, false), (130547712, false)] 130547712 = true := by decide
private theorem h463_c4 : checkCells p463 130547712 [(130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_463 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((4818944 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((4845568 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((212992 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((96256 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((192512 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h463_hdr h463_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h463_hdr h463_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h463_hdr h463_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h463_hdr h463_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h463_hdr h463_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h463_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (hc4)))))

private def p477 : LeafParams :=
  ⟨240123904, 4952064, 4978688, 0, 212992, 96256, 192512, 386836, 506803, 11412, [(91750400, 104857600, 60425), (104857600, 112721920, 214575), (112721920, 119275520, 286558), (119275520, 124518400, 398766), (124518400, 127795200, 601816), (127795200, 129761280, 737767), (129761280, 130547712, 1055112), (130547712, 130940928, 3327908), (130940928, 131072000, 3327908)]⟩
private theorem h477_hdr : checkLeafHeader p477 = true := by decide
private theorem h477_c0 : checkCells p477 (-131072000) [((-122570496), false), ((-114068992), false), ((-97065984), false), ((-63059968), false), (4952064, false), (4978688, false), (48364544, false), (70057472, false), (91750400, false), (98304000, false), (101580800, false), (103219200, false)] 103219200 = true := by decide
private theorem h477_c1 : checkCells p477 103219200 [(104038400, false), (104857600, false), (108789760, false), (110755840, false), (112721920, false), (114360320, false), (115998720, false), (117637120, true), (118456320, false), (118865920, false), (119275520, false), (119930880, false)] 119930880 = true := by decide
private theorem h477_c2 : checkCells p477 119930880 [(120586240, false), (121896960, false), (122552320, false), (123207680, false), (123863040, false), (124190720, false), (124518400, true), (125337600, true), (126156800, false), (126976000, false), (127385600, false), (127590400, false)] 127590400 = true := by decide
private theorem h477_c3 : checkCells p477 127590400 [(127795200, false), (128040960, false), (128286720, false), (128778240, false), (129269760, false), (129515520, false), (129761280, true), (130154496, false), (130351104, false), (130449408, false), (130547712, false), (130940928, false)] 130940928 = true := by decide
private theorem h477_c4 : checkCells p477 130940928 [(131072000, false)] 131072000 = true := by decide
theorem s2_leaf_477 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((4952064 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((4978688 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((212992 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((96256 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((192512 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h477_hdr h477_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h477_hdr h477_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h477_hdr h477_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h477_hdr h477_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h477_hdr h477_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h477_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (hc4)))))

private def p513 : LeafParams :=
  ⟨240123904, 4259840, 5111808, 1703936, 2555904, 0, 770048, 381491, 508490, 0, [(91750400, 104857600, 27684), (104857600, 112721920, 253840), (112721920, 119275520, 253840), (119275520, 124518400, 295773), (124518400, 127795200, 295773), (127795200, 129761280, 965456), (129761280, 130547712, 4562117), (130547712, 130940928, 4562117), (130940928, 131072000, 4562117)]⟩
private theorem h513_hdr : checkLeafHeader p513 = true := by decide
private theorem h513_c0 : checkCells p513 (-131072000) [((-114155520), true), ((-97239040), false), ((-63406080), false), (4259840, false), (5111808, false), (48431104, false), (70090752, false), (91750400, false), (98304000, false), (101580800, false), (103219200, false), (104857600, true)] 104857600 = true := by decide
private theorem h513_c1 : checkCells p513 104857600 [(108789760, false), (112721920, false), (115998720, false), (117637120, false), (119275520, true), (120586240, false), (121896960, false), (124518400, true), (126156800, false), (127795200, true), (128778240, false), (128901120, false)] 128901120 = true := by decide
private theorem h513_c2 : checkCells p513 128901120 [(129024000, true), (129269760, false), (129761280, false), (130547712, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_513 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((4259840 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((5111808 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((1703936 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((2555904 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((770048 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h513_hdr h513_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h513_hdr h513_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h513_hdr h513_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h513_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (hc2)))

private def p523 : LeafParams :=
  ⟨240123904, 5324800, 5537792, 212992, 425984, 0, 385024, 408944, 474120, 22574, [(91750400, 104857600, 89240), (104857600, 112721920, 260082), (112721920, 119275520, 294897), (119275520, 124518400, 421147), (124518400, 127795200, 585116), (127795200, 129761280, 854105), (129761280, 130547712, 1080239), (130547712, 130940928, 1080239), (130940928, 131072000, 1080239)]⟩
private theorem h523_hdr : checkLeafHeader p523 = true := by decide
private theorem h523_c0 : checkCells p523 (-131072000) [((-122547200), true), ((-114022400), false), ((-96972800), false), ((-62873600), false), (5324800, false), (5537792, false), (48644096, false), (70197248, false), (80973824, false), (91750400, false), (98304000, false), (99942400, false)] 99942400 = true := by decide
private theorem h523_c1 : checkCells p523 99942400 [(101580800, true), (103219200, true), (104038400, true), (104448000, false), (104857600, false), (108789760, true), (110755840, false), (112721920, false), (115998720, true), (117637120, false), (118456320, false), (119275520, true)] 119275520 = true := by decide
private theorem h523_c2 : checkCells p523 119275520 [(120586240, true), (121896960, false), (123207680, false), (123863040, false), (124518400, true), (125337600, true), (126156800, false), (126976000, false), (127385600, false), (127795200, true), (128286720, false), (128778240, false)] 128778240 = true := by decide
private theorem h523_c3 : checkCells p523 128778240 [(129269760, false), (129515520, false), (129761280, true), (129957888, true), (130154496, false), (130351104, false), (130547712, true), (130646016, false), (130744320, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_523 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((5324800 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((5537792 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((212992 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((425984 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((385024 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h523_hdr h523_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h523_hdr h523_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h523_hdr h523_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h523_hdr h523_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h523_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (hc3))))

private def p546 : LeafParams :=
  ⟨240123904, 3833856, 4259840, 0, 1703936, 3080192, 4620288, 364672, 523255, 53594, [(104857600, 112721920, 174015), (112721920, 119275520, 282323), (119275520, 124518400, 376906), (124518400, 127795200, 376906), (127795200, 129761280, 376906), (129761280, 130547712, 376906), (130547712, 130940928, 376906), (130940928, 131072000, 376906)]⟩
private theorem h546_hdr : checkLeafHeader p546 = true := by decide
private theorem h546_c0 : checkCells p546 (-131072000) [((-122640384), true), ((-114208768), false), ((-97345536), false), ((-63619072), false), (3833856, false), (4259840, false), (54558720, false), (79708160, false), (92282880, false), (98570240, false), (100142080, false), (101713920, true)] 101713920 = true := by decide
private theorem h546_c1 : checkCells p546 101713920 [(103285760, true), (104071680, true), (104857600, true), (106823680, true), (107806720, false), (108789760, true), (110755840, true), (112721920, true), (114360320, false), (115179520, true), (115998720, true), (117637120, true)] 117637120 = true := by decide
private theorem h546_c2 : checkCells p546 117637120 [(119275520, true), (120586240, true), (121896960, true), (123207680, true), (124518400, true), (125337600, true), (126156800, true), (126566400, true), (126976000, true), (127385600, true), (127590400, true), (127795200, true)] 127795200 = true := by decide
private theorem h546_c3 : checkCells p546 127795200 [(128040960, true), (128286720, true), (128532480, true), (128778240, true), (129269760, true), (129761280, false), (130547712, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_546 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3833856 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((4259840 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((1703936 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((3080192 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((4620288 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h546_hdr h546_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h546_hdr h546_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h546_hdr h546_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h546_hdr h546_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h546_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (hc3))))

private def p551 : LeafParams :=
  ⟨240123904, 5111808, 6815744, 1703936, 3407872, 3080192, 6160384, 398223, 467767, 66481, [(91750400, 104857600, 57445), (104857600, 112721920, 215389), (112721920, 119275520, 303049), (119275520, 124518400, 374541), (124518400, 127795200, 374541), (127795200, 129761280, 374541), (129761280, 130547712, 374541), (130547712, 130940928, 374541), (130940928, 131072000, 374541)]⟩
private theorem h551_hdr : checkLeafHeader p551 = true := by decide
private theorem h551_c0 : checkCells p551 (-131072000) [((-114049024), true), ((-97026048), false), ((-62980096), false), (5111808, false), (6815744, false), (49283072, false), (70516736, false), (91750400, false), (98304000, false), (104857600, true), (105840640, false), (106823680, true)] 106823680 = true := by decide
private theorem h551_c1 : checkCells p551 106823680 [(108789760, true), (112721920, true), (114360320, true), (115998720, true), (119275520, true), (121896960, true), (124518400, true), (126156800, true), (127795200, true), (128778240, true), (129761280, true), (130547712, true)] 130547712 = true := by decide
private theorem h551_c2 : checkCells p551 130547712 [(130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_551 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((5111808 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((6815744 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((1703936 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((3407872 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((3080192 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((6160384 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h551_hdr h551_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h551_hdr h551_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h551_hdr h551_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h551_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (hc2)))

private def p557 : LeafParams :=
  ⟨240123904, 5111808, 6815744, 5111808, 6815744, 0, 3080192, 404212, 460195, 0, [(91750400, 104857600, 40424), (104857600, 112721920, 60533), (112721920, 119275520, 60533), (119275520, 124518400, 481672), (124518400, 127795200, 2112495), (127795200, 129761280, 2112495), (129761280, 130547712, 2112495), (130547712, 130940928, 2112495), (130940928, 131072000, 2112495)]⟩
private theorem h557_hdr : checkLeafHeader p557 = true := by decide
private theorem h557_c0 : checkCells p557 (-131072000) [((-114049024), true), ((-97026048), false), ((-62980096), false), (5111808, false), (6815744, false), (49283072, false), (70516736, false), (91750400, false), (98304000, false), (104857600, true), (112721920, true), (115998720, false)] 115998720 = true := by decide
private theorem h557_c1 : checkCells p557 115998720 [(119275520, false), (120586240, false), (121241600, false), (121896960, true), (124518400, false), (127795200, false), (129761280, false), (130547712, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_557 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((5111808 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((6815744 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((5111808 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((6815744 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((3080192 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h557_hdr h557_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h557_hdr h557_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h557_hdr hbR (intervalNeg_trans hc0 (hc1))

private def p606 : LeafParams :=
  ⟨240123904, 27262976, 40894464, 0, 13631488, 0, 6160384, 422193, 457278, 8794, [(112721920, 119275520, 117008), (119275520, 124518400, 1176496), (124518400, 127795200, 1176496), (127795200, 129761280, 1176496), (129761280, 130547712, 1176496), (130547712, 130940928, 1176496), (130940928, 131072000, 1176496)]⟩
private theorem h606_hdr : checkLeafHeader p606 = true := by decide
private theorem h606_c0 : checkCells p606 (-131072000) [((-51904512), true), ((-12320768), false), (27262976, false), (40894464, false), (76808192, false), (112721920, false), (115998720, true), (119275520, false), (124518400, false), (127795200, false), (129761280, false), (130547712, false)] 130547712 = true := by decide
private theorem h606_c1 : checkCells p606 130547712 [(130940928, true), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_606 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((27262976 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((40894464 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((13631488 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((6160384 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h606_hdr h606_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h606_hdr h606_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h606_hdr hbR (intervalNeg_trans hc0 (hc1))

end Erdos1038.Stage2Cert18
