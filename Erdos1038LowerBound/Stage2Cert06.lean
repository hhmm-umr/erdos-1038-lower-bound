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
# Stage 2 Pure-Kernel Leaf Certificates — Shard 06

Verifies 26 Stage-2 leaves (1398 adaptive `t`-cells) using pure-kernel `by decide`.
-/

@[expose] public section

open scoped Real
open Polynomial Erdos1038.Canonical Erdos1038.CellEval

namespace Erdos1038.Stage2Cert06

private def p1 : LeafParams :=
  ⟨240123904, 425984, 851968, 0, 425984, 0, 770048, 208631, 741154, 19487, [(119275520, 124518400, 196019), (124518400, 127795200, 366167), (127795200, 129761280, 549308), (129761280, 130547712, 549308), (130547712, 130940928, 549308), (130940928, 131072000, 549308)]⟩
private theorem h1_hdr : checkLeafHeader p1 = true := by decide
private theorem h1_c0 : checkCells p1 (-131072000) [((-122853376), true), ((-114634752), false), ((-98197504), false), ((-65323008), false), (425984, false), (851968, false), (60063744, false), (89669632, false), (104472576, false), (111874048, false), (115574784, false), (117425152, false)] 117425152 = true := by decide
private theorem h1_c1 : checkCells p1 117425152 [(119275520, false), (121896960, false), (123207680, false), (124518400, true), (126156800, true), (126976000, false), (127795200, true), (128286720, false), (128778240, false), (129269760, false), (129761280, true), (129957888, false)] 129957888 = true := by decide
private theorem h1_c2 : checkCells p1 129957888 [(130154496, false), (130351104, false), (130547712, false), (130744320, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_1 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((425984 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((851968 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((425984 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((770048 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h1_hdr h1_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h1_hdr h1_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h1_hdr h1_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h1_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (hc2)))

private def p7 : LeafParams :=
  ⟨240123904, 851968, 1277952, 425984, 851968, 0, 770048, 214068, 734097, 22953, [(119275520, 124518400, 191405), (124518400, 127795200, 342910), (127795200, 129761280, 489935), (129761280, 130547712, 530352), (130547712, 130940928, 530352), (130940928, 131072000, 530352)]⟩
private theorem h7_hdr : checkLeafHeader p7 = true := by decide
private theorem h7_c0 : checkCells p7 (-131072000) [((-126949376), true), ((-122826752), false), ((-114581504), false), ((-98091008), false), ((-65110016), false), (851968, false), (1277952, false), (60276736, false), (89776128, false), (104525824, false), (111900672, false), (115588096, false)] 115588096 = true := by decide
private theorem h7_c1 : checkCells p7 115588096 [(117431808, false), (119275520, true), (121896960, false), (123207680, false), (123863040, true), (124190720, true), (124518400, true), (125337600, true), (126156800, false), (126976000, false), (127385600, true), (127590400, true)] 127590400 = true := by decide
private theorem h7_c2 : checkCells p7 127590400 [(127795200, true), (128286720, true), (128778240, false), (129269760, true), (129515520, true), (129638400, true), (129699840, true), (129761280, true), (129810432, true), (129859584, true), (129957888, true), (130056192, true)] 130056192 = true := by decide
private theorem h7_c3 : checkCells p7 130056192 [(130154496, true), (130252800, true), (130351104, true), (130400256, true), (130449408, true), (130498560, true), (130547712, true), (130596864, true), (130646016, true), (130744320, true), (130842624, false), (130940928, false)] 130940928 = true := by decide
private theorem h7_c4 : checkCells p7 130940928 [(131072000, false)] 131072000 = true := by decide
theorem s2_leaf_7 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((851968 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((1277952 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((425984 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((851968 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((770048 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h7_hdr h7_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h7_hdr h7_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h7_hdr h7_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h7_hdr h7_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h7_hdr h7_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h7_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (hc4)))))

private def p12 : LeafParams :=
  ⟨240123904, 1277952, 1703936, 425984, 851968, 0, 385024, 271729, 659782, 471, [(112721920, 119275520, 139746), (119275520, 124518400, 321683), (124518400, 127795200, 325259), (127795200, 129761280, 325259), (129761280, 130547712, 3515320), (130547712, 130940928, 3515320), (130940928, 131072000, 3515320)]⟩
private theorem h12_hdr : checkLeafHeader p12 = true := by decide
private theorem h12_c0 : checkCells p12 (-131072000) [((-126936064), true), ((-122800128), false), ((-114528256), false), ((-97984512), false), ((-64897024), false), (1277952, false), (1703936, false), (57212928, false), (84967424, false), (98844672, false), (105783296, false), (109252608, false)] 109252608 = true := by decide
private theorem h12_c1 : checkCells p12 109252608 [(110987264, false), (112721920, true), (115998720, true), (117637120, true), (118456320, false), (118865920, false), (119275520, true), (120586240, false), (121896960, false), (123207680, false), (123863040, false), (124518400, false)] 124518400 = true := by decide
private theorem h12_c2 : checkCells p12 124518400 [(125337600, true), (126156800, true), (126976000, true), (127795200, true), (128778240, false), (129269760, false), (129331200, false), (129361920, false), (129392640, true), (129515520, false), (129761280, false), (130547712, false)] 130547712 = true := by decide
private theorem h12_c3 : checkCells p12 130547712 [(130940928, false), (131006464, false), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_12 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((1277952 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((1703936 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((425984 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((851968 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((385024 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h12_hdr h12_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h12_hdr h12_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h12_hdr h12_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h12_hdr h12_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h12_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (hc3))))

private def p30 : LeafParams :=
  ⟨240123904, 1277952, 1703936, 0, 425984, 1540096, 2310144, 284165, 638920, 26220, [(112721920, 119275520, 175780), (119275520, 124518400, 332946), (124518400, 127795200, 516752), (127795200, 129761280, 626785), (129761280, 130547712, 626785), (130547712, 130940928, 626785), (130940928, 131072000, 626785)]⟩
private theorem h30_hdr : checkLeafHeader p30 = true := by decide
private theorem h30_c0 : checkCells p30 (-131072000) [((-122800128), true), ((-114528256), false), ((-97984512), false), ((-64897024), false), (1277952, false), (1703936, false), (57212928, false), (84967424, false), (98844672, false), (105783296, false), (109252608, false), (112721920, true)] 112721920 = true := by decide
private theorem h30_c1 : checkCells p30 112721920 [(115998720, false), (117637120, true), (119275520, true), (121896960, false), (123207680, true), (123863040, true), (124518400, false), (125337600, false), (126156800, true), (126976000, true), (127385600, true), (127590400, true)] 127590400 = true := by decide
private theorem h30_c2 : checkCells p30 127590400 [(127795200, true), (128040960, true), (128286720, false), (128778240, true), (129269760, true), (129515520, true), (129638400, true), (129761280, true), (129859584, true), (129957888, true), (130154496, false), (130547712, false)] 130547712 = true := by decide
private theorem h30_c3 : checkCells p30 130547712 [(130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_30 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((1277952 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((1703936 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((425984 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((1540096 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((2310144 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h30_hdr h30_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h30_hdr h30_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h30_hdr h30_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h30_hdr h30_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h30_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (hc3))))

private def p60 : LeafParams :=
  ⟨240123904, 2129920, 2342912, 0, 212992, 192512, 385024, 278442, 653405, 15789, [(112721920, 119275520, 166559), (119275520, 124518400, 301326), (124518400, 127795200, 460356), (127795200, 129761280, 730648), (129761280, 130547712, 951475), (130547712, 130940928, 951475), (130940928, 131072000, 951475)]⟩
private theorem h60_hdr : checkLeafHeader p60 = true := by decide
private theorem h60_c0 : checkCells p60 (-131072000) [((-126909440), true), ((-122746880), false), ((-114421760), false), ((-97771520), false), ((-64471040), false), (2129920, false), (2342912, false), (57532416, false), (85127168, false), (98924544, false), (105823232, false), (109272576, false)] 109272576 = true := by decide
private theorem h60_c1 : checkCells p60 109272576 [(110997248, false), (111859584, false), (112290752, false), (112721920, true), (115998720, false), (117637120, false), (118456320, false), (118865920, false), (119070720, true), (119275520, false), (120586240, true), (121896960, false)] 121896960 = true := by decide
private theorem h60_c2 : checkCells p60 121896960 [(123207680, false), (123863040, false), (124026880, false), (124190720, true), (124518400, true), (124928000, false), (125337600, false), (126156800, false), (126976000, false), (127385600, false), (127590400, true), (127795200, true)] 127795200 = true := by decide
private theorem h60_c3 : checkCells p60 127795200 [(128286720, false), (128778240, false), (129269760, false), (129392640, true), (129515520, true), (129576960, true), (129638400, true), (129699840, true), (129761280, true), (129859584, true), (129957888, false), (130154496, false)] 130154496 = true := by decide
private theorem h60_c4 : checkCells p60 130154496 [(130351104, true), (130449408, true), (130498560, false), (130547712, true), (130572288, false), (130596864, false), (130646016, false), (130744320, false), (130842624, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_60 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((2129920 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((2342912 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((212992 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((192512 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((385024 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h60_hdr h60_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h60_hdr h60_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h60_hdr h60_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h60_hdr h60_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h60_hdr h60_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h60_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (hc4)))))

private def p121 : LeafParams :=
  ⟨240123904, 2555904, 2768896, 212992, 425984, 192512, 385024, 281883, 649152, 18557, [(112721920, 119275520, 165043), (119275520, 124518400, 297615), (124518400, 127795200, 448435), (127795200, 129761280, 685438), (129761280, 130547712, 875890), (130547712, 130940928, 875890), (130940928, 131072000, 875890)]⟩
private theorem h121_hdr : checkLeafHeader p121 = true := by decide
private theorem h121_c0 : checkCells p121 (-131072000) [((-130028032), true), ((-128984064), false), ((-126896128), false), ((-122720256), false), ((-114368512), false), ((-97665024), false), ((-64258048), false), (2555904, false), (2768896, false), (57745408, false), (85233664, false), (98977792, false)] 98977792 = true := by decide
private theorem h121_c1 : checkCells p121 98977792 [(105849856, false), (109285888, false), (111003904, false), (111862912, false), (112292416, false), (112319260, false), (112346104, true), (112399792, true), (112507168, true), (112721920, true), (115998720, true), (117637120, true)] 117637120 = true := by decide
private theorem h121_c2 : checkCells p121 117637120 [(118456320, false), (118865920, false), (118878720, false), (118891520, true), (118917120, true), (118968320, true), (119070720, true), (119275520, true), (119930880, false), (120586240, false), (121896960, false), (123207680, true)] 123207680 = true := by decide
private theorem h121_c3 : checkCells p121 123207680 [(123863040, false), (124026880, false), (124108800, false), (124129280, false), (124149760, true), (124190720, true), (124354560, true), (124518400, true), (124928000, false), (125337600, false), (126156800, false), (126976000, false)] 126976000 = true := by decide
private theorem h121_c4 : checkCells p121 126976000 [(127385600, false), (127398400, false), (127411200, true), (127436800, true), (127488000, true), (127590400, true), (127795200, true), (128286720, true), (128778240, false), (129269760, false), (129392640, true), (129515520, true)] 129515520 = true := by decide
private theorem h121_c5 : checkCells p121 129515520 [(129546240, true), (129576960, true), (129607680, true), (129638400, true), (129669120, true), (129699840, true), (129730560, true), (129761280, true), (129810432, true), (129859584, false), (129957888, false), (130154496, false)] 130154496 = true := by decide
private theorem h121_c6 : checkCells p121 130154496 [(130351104, true), (130449408, true), (130498560, true), (130523136, true), (130547712, true), (130553856, true), (130560000, true), (130572288, true), (130584576, true), (130596864, true), (130609152, true), (130621440, true)] 130621440 = true := by decide
private theorem h121_c7 : checkCells p121 130621440 [(130633728, true), (130646016, true), (130652160, true), (130658304, true), (130664448, true), (130670592, true), (130676736, true), (130682880, true), (130689024, true), (130695168, true), (130701312, true), (130707456, true)] 130707456 = true := by decide
private theorem h121_c8 : checkCells p121 130707456 [(130719744, true), (130732032, true), (130744320, true), (130756608, true), (130768896, true), (130781184, true), (130793472, false), (130842624, false), (130891776, false), (130940928, false), (131006464, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_121 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((2555904 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((2768896 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((212992 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((425984 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((192512 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((385024 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h121_hdr h121_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h121_hdr h121_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h121_hdr h121_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h121_hdr h121_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h121_hdr h121_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h121_hdr h121_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc6 := checkCells_cons_sound h121_hdr h121_c6 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc7 := checkCells_cons_sound h121_hdr h121_c7 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc8 := checkCells_cons_sound h121_hdr h121_c8 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h121_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (intervalNeg_trans hc5 (intervalNeg_trans hc6 (intervalNeg_trans hc7 (hc8)))))))))

private def p133 : LeafParams :=
  ⟨240123904, 2555904, 2768896, 212992, 425984, 577536, 770048, 283164, 646411, 19030, [(112721920, 119275520, 166466), (119275520, 124518400, 294616), (124518400, 127795200, 462645), (127795200, 129761280, 708976), (129761280, 130547712, 908605), (130547712, 130940928, 908605), (130940928, 131072000, 908605)]⟩
private theorem h133_hdr : checkLeafHeader p133 = true := by decide
private theorem h133_c0 : checkCells p133 (-131072000) [((-126896128), true), ((-122720256), false), ((-114368512), false), ((-97665024), false), ((-64258048), false), (2555904, false), (2768896, false), (57745408, false), (85233664, false), (98977792, false), (105849856, false), (109285888, false)] 109285888 = true := by decide
private theorem h133_c1 : checkCells p133 109285888 [(111003904, false), (112721920, true), (115998720, false), (117637120, false), (118456320, false), (118865920, true), (119275520, false), (120586240, false), (121896960, false), (123207680, false), (123863040, true), (124190720, false)] 124190720 = true := by decide
private theorem h133_c2 : checkCells p133 124190720 [(124518400, false), (125337600, false), (126156800, false), (126976000, false), (127385600, true), (127795200, true), (128286720, false), (128778240, false), (129024000, false), (129269760, true), (129515520, true), (129638400, true)] 129638400 = true := by decide
private theorem h133_c3 : checkCells p133 129638400 [(129699840, true), (129761280, true), (129859584, true), (129957888, false), (130154496, false), (130351104, false), (130449408, false), (130547712, true), (130596864, false), (130646016, false), (130744320, false), (130842624, false)] 130842624 = true := by decide
private theorem h133_c4 : checkCells p133 130842624 [(130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_133 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((2555904 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((2768896 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((212992 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((425984 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((577536 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((770048 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h133_hdr h133_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h133_hdr h133_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h133_hdr h133_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h133_hdr h133_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h133_hdr h133_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h133_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (hc4)))))

private def p143 : LeafParams :=
  ⟨240123904, 3048448, 3061760, 0, 106496, 0, 48128, 343168, 567401, 50, [(104857600, 112721920, 156080), (112721920, 119275520, 259760), (119275520, 124518400, 384952), (124518400, 127795200, 566529), (127795200, 129761280, 822945), (129761280, 130547712, 1329517), (130547712, 130940928, 1499868), (130940928, 131072000, 12645581)]⟩
private theorem h143_hdr : checkLeafHeader p143 = true := by decide
private theorem h143_c0 : checkCells p143 (-131072000) [((-126880736), false), ((-122689472), false), ((-114306944), false), ((-97541888), false), ((-64011776), false), (3048448, false), (3061760, false), (53959680, false), (79408640, false), (92133120, false), (98495360, false), (101676480, false)] 101676480 = true := by decide
private theorem h143_c1 : checkCells p143 101676480 [(103267040, false), (104062320, false), (104459960, false), (104857600, false), (108789760, false), (110755840, false), (111738880, false), (112230400, false), (112721920, false), (114360320, false), (115998720, false), (116817920, false)] 116817920 = true := by decide
private theorem h143_c2 : checkCells p143 116817920 [(117637120, false), (118456320, false), (118865920, false), (119275520, false), (119930880, false), (120586240, false), (121896960, false), (122552320, false), (123207680, false), (123535360, false), (123863040, false), (124190720, false)] 124190720 = true := by decide
private theorem h143_c3 : checkCells p143 124190720 [(124518400, true), (124928000, false), (125337600, false), (126156800, false), (126566400, false), (126976000, false), (127385600, false), (127590400, false), (127692800, false), (127795200, false), (128040960, false), (128286720, false)] 128286720 = true := by decide
private theorem h143_c4 : checkCells p143 128286720 [(128778240, false), (129024000, false), (129269760, true), (129392640, true), (129515520, true), (129638400, true), (129699840, false), (129761280, false), (129957888, false), (130154496, false), (130351104, false), (130547712, false)] 130547712 = true := by decide
private theorem h143_c5 : checkCells p143 130547712 [(130744320, false), (130842624, false), (130891776, false), (130916352, true), (130940928, false), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_143 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3048448 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3061760 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((106496 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((48128 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h143_hdr h143_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h143_hdr h143_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h143_hdr h143_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h143_hdr h143_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h143_hdr h143_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h143_hdr h143_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h143_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p172 : LeafParams :=
  ⟨240123904, 3115008, 3141632, 106496, 212992, 96256, 192512, 344866, 564304, 14650, [(104857600, 112721920, 156582), (112721920, 119275520, 254805), (119275520, 124518400, 383916), (124518400, 127795200, 533862), (127795200, 129761280, 834244), (129761280, 130547712, 1190313), (130547712, 130940928, 1421765), (130940928, 131072000, 1421765)]⟩
private theorem h172_hdr : checkLeafHeader p172 = true := by decide
private theorem h172_c0 : checkCells p172 (-131072000) [((-126878656), false), ((-122685312), false), ((-114298624), false), ((-97525248), false), ((-63978496), false), (3115008, false), (3141632, false), (53999616, false), (79428608, false), (92143104, false), (98500352, false), (101678976, false)] 101678976 = true := by decide
private theorem h172_c1 : checkCells p172 101678976 [(103268288, true), (103665616, true), (104062944, true), (104460272, true), (104658936, false), (104857600, false), (108789760, false), (110755840, true), (111738880, true), (112230400, false), (112721920, true), (113541120, false)] 113541120 = true := by decide
private theorem h172_c2 : checkCells p172 113541120 [(114360320, false), (115998720, false), (116817920, false), (117637120, false), (118456320, false), (118865920, false), (119275520, true), (119930880, false), (120586240, false), (121896960, false), (123207680, true), (123863040, false)] 123863040 = true := by decide
private theorem h172_c3 : checkCells p172 123863040 [(124190720, false), (124354560, true), (124518400, false), (124928000, false), (125337600, false), (126156800, false), (126976000, true), (127385600, false), (127590400, false), (127795200, true), (128286720, false), (128778240, false)] 128778240 = true := by decide
private theorem h172_c4 : checkCells p172 128778240 [(129269760, false), (129515520, false), (129638400, false), (129761280, false), (129957888, false), (130154496, false), (130351104, false), (130449408, true), (130498560, false), (130547712, true), (130596864, true), (130646016, false)] 130646016 = true := by decide
private theorem h172_c5 : checkCells p172 130646016 [(130744320, false), (130842624, false), (130891776, false), (130940928, false), (131006464, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_172 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3115008 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3141632 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((106496 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((212992 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((96256 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((192512 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h172_hdr h172_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h172_hdr h172_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h172_hdr h172_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h172_hdr h172_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h172_hdr h172_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h172_hdr h172_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h172_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p186 : LeafParams :=
  ⟨240123904, 3274752, 3288064, 0, 106496, 0, 48128, 344162, 566460, 50, [(104857600, 112721920, 155596), (112721920, 119275520, 258886), (119275520, 124518400, 386083), (124518400, 127795200, 565867), (127795200, 129761280, 822667), (129761280, 130547712, 1329315), (130547712, 130940928, 1499656), (130940928, 131072000, 12643581)]⟩
private theorem h186_hdr : checkLeafHeader p186 = true := by decide
private theorem h186_c0 : checkCells p186 (-131072000) [((-126873664), false), ((-122675328), false), ((-114278656), false), ((-97485312), false), ((-63898624), false), (3274752, false), (3288064, false), (54072832, false), (79465216, false), (92161408, false), (98509504, false), (101683552, false)] 101683552 = true := by decide
private theorem h186_c1 : checkCells p186 101683552 [(103270576, false), (104064088, false), (104460844, false), (104857600, false), (108789760, false), (110755840, false), (111738880, false), (112230400, false), (112721920, false), (114360320, false), (115998720, false), (116817920, false)] 116817920 = true := by decide
private theorem h186_c2 : checkCells p186 116817920 [(117637120, false), (118456320, false), (118865920, false), (119275520, false), (119930880, false), (120586240, false), (121896960, false), (122552320, false), (123207680, false), (123863040, false), (124190720, false), (124518400, false)] 124518400 = true := by decide
private theorem h186_c3 : checkCells p186 124518400 [(124928000, false), (125337600, false), (126156800, false), (126566400, false), (126976000, false), (127385600, false), (127590400, false), (127795200, true), (128040960, false), (128286720, false), (128778240, false), (129024000, false)] 129024000 = true := by decide
private theorem h186_c4 : checkCells p186 129024000 [(129269760, false), (129392640, false), (129515520, false), (129638400, false), (129699840, false), (129761280, false), (129957888, false), (130154496, false), (130351104, false), (130547712, false), (130744320, false), (130842624, false)] 130842624 = true := by decide
private theorem h186_c5 : checkCells p186 130842624 [(130891776, false), (130916352, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_186 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3274752 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3288064 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((106496 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((48128 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h186_hdr h186_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h186_hdr h186_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h186_hdr h186_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h186_hdr h186_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h186_hdr h186_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h186_hdr h186_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h186_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p303 : LeafParams :=
  ⟨240123904, 1703936, 2555904, 2555904, 3407872, 1540096, 3080192, 349461, 539128, 59907, [(104857600, 112721920, 144534), (112721920, 119275520, 235131), (119275520, 124518400, 316883), (124518400, 127795200, 367997), (127795200, 129761280, 367997), (129761280, 130547712, 367997), (130547712, 130940928, 367997), (130940928, 131072000, 367997)]⟩
private theorem h303_hdr : checkLeafHeader p303 = true := by decide
private theorem h303_c0 : checkCells p303 (-131072000) [((-126922752), true), ((-122773504), false), ((-114475008), false), ((-97878016), false), ((-64684032), false), (1703936, false), (2555904, false), (53706752, false), (79282176, false), (92069888, false), (98463744, false), (101660672, false)] 101660672 = true := by decide
private theorem h303_c1 : checkCells p303 101660672 [(102459904, true), (103259136, true), (104058368, true), (104857600, true), (108789760, true), (109772800, true), (110755840, true), (111738880, true), (112721920, true), (114360320, true), (115998720, false), (116817920, true)] 116817920 = true := by decide
private theorem h303_c2 : checkCells p303 116817920 [(117637120, true), (118456320, true), (119275520, true), (120586240, true), (121241600, false), (121896960, true), (122552320, true), (123207680, true), (123535360, true), (123863040, true), (124026880, true), (124190720, true)] 124190720 = true := by decide
private theorem h303_c3 : checkCells p303 124190720 [(124354560, true), (124518400, true), (124723200, true), (124928000, true), (125337600, true), (126156800, true), (126976000, true), (127385600, true), (127590400, true), (127692800, true), (127795200, true), (127918080, true)] 127918080 = true := by decide
private theorem h303_c4 : checkCells p303 127918080 [(128040960, true), (128286720, true), (128532480, true), (128778240, true), (129024000, true), (129269760, true), (129515520, true), (129761280, true), (129957888, true), (130154496, true), (130547712, true), (130744320, true)] 130744320 = true := by decide
private theorem h303_c5 : checkCells p303 130744320 [(130940928, true), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_303 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((1703936 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((2555904 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((2555904 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((3407872 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((1540096 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((3080192 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h303_hdr h303_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h303_hdr h303_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h303_hdr h303_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h303_hdr h303_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h303_hdr h303_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h303_hdr h303_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h303_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p305 : LeafParams :=
  ⟨240123904, 2981888, 3407872, 1703936, 2555904, 1540096, 3080192, 355429, 535879, 52421, [(104857600, 112721920, 148077), (112721920, 119275520, 246002), (119275520, 124518400, 345771), (124518400, 127795200, 425094), (127795200, 129761280, 425094), (129761280, 130547712, 425094), (130547712, 130940928, 425094), (130940928, 131072000, 425094)]⟩
private theorem h305_hdr : checkLeafHeader p305 = true := by decide
private theorem h305_c0 : checkCells p305 (-131072000) [((-122693632), true), ((-114315264), false), ((-97558528), false), ((-64045056), false), (2981888, false), (3407872, false), (54132736, false), (79495168, false), (92176384, false), (98516992, false), (101687296, false), (104857600, true)] 104857600 = true := by decide
private theorem h305_c1 : checkCells p305 104857600 [(108789760, true), (110755840, true), (111738880, true), (112721920, true), (115998720, true), (117637120, true), (118456320, true), (119275520, true), (120586240, true), (121241600, false), (121896960, true), (123207680, true)] 123207680 = true := by decide
private theorem h305_c2 : checkCells p305 123207680 [(123863040, true), (124518400, true), (124928000, true), (125337600, true), (126156800, true), (126976000, true), (127385600, true), (127795200, true), (128040960, true), (128286720, true), (128778240, true), (129269760, true)] 129269760 = true := by decide
private theorem h305_c3 : checkCells p305 129269760 [(129515520, true), (129761280, true), (129957888, true), (130154496, true), (130547712, true), (130744320, true), (130940928, true), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_305 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((2981888 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3407872 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((1703936 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((2555904 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((1540096 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((3080192 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h305_hdr h305_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h305_hdr h305_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h305_hdr h305_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h305_hdr h305_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h305_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (hc3))))

private def p330 : LeafParams :=
  ⟨240123904, 0, 1703936, 3407872, 5111808, 3080192, 4620288, 345287, 533374, 74988, [(104857600, 112721920, 148708), (112721920, 119275520, 229823), (119275520, 124518400, 288187), (124518400, 127795200, 288187), (127795200, 129761280, 288187), (129761280, 130547712, 288187), (130547712, 130940928, 288187), (130940928, 131072000, 288187)]⟩
private theorem h330_hdr : checkLeafHeader p330 = true := by decide
private theorem h330_c0 : checkCells p330 (-131072000) [((-126976000), true), ((-122880000), true), ((-114688000), false), ((-98304000), false), ((-65536000), false), (0, false), (1703936, false), (53280768, false), (79069184, false), (91963392, false), (98410496, false), (101634048, true)] 101634048 = true := by decide
private theorem h330_c1 : checkCells p330 101634048 [(104857600, true), (106823680, true), (107806720, false), (108789760, true), (110755840, true), (112721920, true), (114360320, true), (115998720, true), (117637120, true), (118456320, true), (119275520, true), (120586240, true)] 120586240 = true := by decide
private theorem h330_c2 : checkCells p330 120586240 [(121896960, true), (123207680, true), (123863040, true), (124518400, true), (124928000, true), (125337600, true), (126156800, true), (126976000, true), (127385600, true), (127795200, true), (128040960, true), (128286720, true)] 128286720 = true := by decide
private theorem h330_c3 : checkCells p330 128286720 [(128778240, true), (129269760, true), (129761280, true), (130154496, true), (130547712, true), (130940928, true), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_330 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((1703936 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((3407872 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((5111808 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((3080192 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((4620288 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h330_hdr h330_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h330_hdr h330_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h330_hdr h330_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h330_hdr h330_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h330_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (hc3))))

private def p340 : LeafParams :=
  ⟨240123904, 3434496, 3447808, 0, 106496, 48128, 96256, 345924, 564015, 12340, [(104857600, 112721920, 156223), (112721920, 119275520, 260571), (119275520, 124518400, 379769), (124518400, 127795200, 554735), (127795200, 129761280, 816291), (129761280, 130547712, 1360197), (130547712, 130940928, 1463812), (130940928, 131072000, 1463812)]⟩
private theorem h340_hdr : checkLeafHeader p340 = true := by decide
private theorem h340_c0 : checkCells p340 (-131072000) [((-126868672), false), ((-122665344), false), ((-114258688), false), ((-97445376), false), ((-63818752), false), (3434496, false), (3447808, false), (54152704, false), (79505152, false), (92181376, false), (98519488, false), (101688544, false)] 101688544 = true := by decide
private theorem h340_c1 : checkCells p340 101688544 [(102480808, false), (103273072, false), (103669204, true), (104065336, true), (104461468, true), (104857600, true), (108789760, false), (110755840, true), (111738880, false), (112230400, false), (112721920, false), (114360320, true)] 114360320 = true := by decide
private theorem h340_c2 : checkCells p340 114360320 [(115998720, false), (116817920, false), (117637120, false), (118456320, true), (118865920, false), (119275520, true), (119930880, false), (120586240, false), (121896960, false), (122552320, false), (122880000, false), (123207680, true)] 123207680 = true := by decide
private theorem h340_c3 : checkCells p340 123207680 [(123371520, true), (123535360, true), (123617280, true), (123699200, true), (123740160, true), (123781120, true), (123863040, true), (123944960, true), (124026880, true), (124190720, true), (124354560, false), (124518400, true)] 124518400 = true := by decide
private theorem h340_c4 : checkCells p340 124518400 [(124928000, true), (125337600, false), (126156800, false), (126566400, false), (126976000, false), (127385600, true), (127590400, false), (127692800, false), (127795200, false), (128040960, false), (128286720, false), (128778240, false)] 128778240 = true := by decide
private theorem h340_c5 : checkCells p340 128778240 [(129269760, false), (129515520, false), (129638400, false), (129699840, false), (129761280, false), (129957888, false), (130154496, false), (130351104, false), (130449408, false), (130547712, false), (130646016, false), (130744320, false)] 130744320 = true := by decide
private theorem h340_c6 : checkCells p340 130744320 [(130842624, false), (130940928, false), (131006464, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_340 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3434496 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3447808 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((106496 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((48128 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((96256 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h340_hdr h340_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h340_hdr h340_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h340_hdr h340_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h340_hdr h340_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h340_hdr h340_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h340_hdr h340_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc6 := checkCells_cons_sound h340_hdr h340_c6 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h340_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (intervalNeg_trans hc5 (hc6)))))))

private def p346 : LeafParams :=
  ⟨240123904, 3474432, 3487744, 0, 106496, 48128, 96256, 346106, 563838, 12340, [(104857600, 112721920, 156145), (112721920, 119275520, 260546), (119275520, 124518400, 379758), (124518400, 127795200, 554736), (127795200, 129761280, 816289), (129761280, 130547712, 1360237), (130547712, 130940928, 1463816), (130940928, 131072000, 1463816)]⟩
private theorem h346_hdr : checkLeafHeader p346 = true := by decide
private theorem h346_c0 : checkCells p346 (-131072000) [((-126867424), false), ((-122662848), false), ((-114253696), false), ((-97435392), false), ((-63798784), false), (3474432, false), (3487744, false), (54172672, false), (79515136, false), (92186368, false), (98521984, false), (101689792, false)] 101689792 = true := by decide
private theorem h346_c1 : checkCells p346 101689792 [(103273696, true), (103669672, true), (104065648, true), (104461624, true), (104857600, true), (108789760, false), (110755840, false), (111738880, false), (112230400, false), (112721920, false), (114360320, true), (115998720, false)] 115998720 = true := by decide
private theorem h346_c2 : checkCells p346 115998720 [(116817920, false), (117637120, false), (118456320, true), (118865920, false), (119275520, false), (119930880, false), (120586240, false), (121896960, false), (122552320, false), (122880000, false), (123207680, true), (123371520, true)] 123371520 = true := by decide
private theorem h346_c3 : checkCells p346 123371520 [(123535360, true), (123617280, true), (123699200, true), (123781120, true), (123863040, true), (124026880, true), (124190720, true), (124354560, false), (124518400, true), (124928000, false), (125337600, false), (126156800, false)] 126156800 = true := by decide
private theorem h346_c4 : checkCells p346 126156800 [(126566400, false), (126976000, false), (127385600, true), (127590400, false), (127692800, false), (127795200, false), (128040960, false), (128286720, false), (128778240, false), (129269760, false), (129515520, false), (129638400, false)] 129638400 = true := by decide
private theorem h346_c5 : checkCells p346 129638400 [(129761280, true), (129957888, false), (130154496, false), (130351104, false), (130449408, false), (130547712, false), (130646016, false), (130744320, false), (130842624, false), (130940928, false), (131006464, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_346 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3474432 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3487744 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((106496 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((48128 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((96256 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h346_hdr h346_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h346_hdr h346_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h346_hdr h346_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h346_hdr h346_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h346_hdr h346_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h346_hdr h346_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h346_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p403 : LeafParams :=
  ⟨240123904, 4046848, 4259840, 0, 212992, 385024, 770048, 350580, 556588, 18153, [(104857600, 112721920, 152169), (112721920, 119275520, 253156), (119275520, 124518400, 368833), (124518400, 127795200, 556435), (127795200, 129761280, 876890), (129761280, 130547712, 1107337), (130547712, 130940928, 1107337), (130940928, 131072000, 1107337)]⟩
private theorem h403_hdr : checkLeafHeader p403 = true := by decide
private theorem h403_c0 : checkCells p403 (-131072000) [((-128960768), true), ((-126849536), false), ((-122627072), false), ((-114182144), false), ((-97292288), false), ((-63512576), false), (4046848, false), (4259840, false), (54558720, false), (79708160, false), (92282880, false), (98570240, false)] 98570240 = true := by decide
private theorem h403_c1 : checkCells p403 98570240 [(101713920, false), (103285760, false), (104071680, false), (104464640, true), (104857600, true), (108789760, false), (110755840, false), (111738880, false), (111861760, false), (111984640, true), (112230400, true), (112721920, true)] 112721920 = true := by decide
private theorem h403_c2 : checkCells p403 112721920 [(113541120, true), (114360320, false), (115998720, false), (117637120, false), (118456320, false), (118661120, true), (118865920, true), (119275520, true), (119930880, true), (120586240, false), (121896960, false), (123207680, false)] 123207680 = true := by decide
private theorem h403_c3 : checkCells p403 123207680 [(123535360, false), (123699200, false), (123863040, true), (124190720, true), (124518400, true), (125337600, true), (126156800, false), (126976000, false), (127078400, true), (127180800, true), (127385600, true), (127590400, true)] 127590400 = true := by decide
private theorem h403_c4 : checkCells p403 127590400 [(127795200, false), (128286720, false), (128778240, false), (129024000, true), (129269760, true), (129392640, true), (129515520, true), (129576960, true), (129607680, true), (129638400, true), (129669120, true), (129699840, true)] 129699840 = true := by decide
private theorem h403_c5 : checkCells p403 129699840 [(129730560, true), (129761280, true), (129810432, true), (129859584, true), (129957888, true), (130154496, true), (130252800, true), (130351104, true), (130400256, true), (130449408, true), (130473984, true), (130498560, true)] 130498560 = true := by decide
private theorem h403_c6 : checkCells p403 130498560 [(130523136, true), (130535424, true), (130547712, true), (130560000, true), (130572288, true), (130596864, true), (130621440, true), (130646016, true), (130670592, true), (130695168, true), (130744320, false), (130842624, false)] 130842624 = true := by decide
private theorem h403_c7 : checkCells p403 130842624 [(130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_403 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((4046848 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((4259840 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((212992 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((385024 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((770048 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h403_hdr h403_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h403_hdr h403_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h403_hdr h403_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h403_hdr h403_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h403_hdr h403_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h403_hdr h403_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc6 := checkCells_cons_sound h403_hdr h403_c6 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc7 := checkCells_cons_sound h403_hdr h403_c7 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h403_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (intervalNeg_trans hc5 (intervalNeg_trans hc6 (hc7))))))))

private def p413 : LeafParams :=
  ⟨240123904, 3407872, 3833856, 0, 425984, 1155072, 1540096, 349586, 554058, 25970, [(104857600, 112721920, 150351), (112721920, 119275520, 247863), (119275520, 124518400, 378852), (124518400, 127795200, 577884), (127795200, 129761280, 774836), (129761280, 130547712, 774836), (130547712, 130940928, 774836), (130940928, 131072000, 774836)]⟩
private theorem h413_hdr : checkLeafHeader p413 = true := by decide
private theorem h413_c0 : checkCells p413 (-131072000) [((-126869504), true), ((-122667008), false), ((-114262016), false), ((-97452032), false), ((-63832064), false), (3407872, false), (3833856, false), (54345728, false), (79601664, false), (92229632, false), (98543616, false), (101700608, false)] 101700608 = true := by decide
private theorem h413_c1 : checkCells p413 101700608 [(103279104, false), (104857600, true), (108789760, false), (110755840, false), (111738880, true), (112721920, true), (114360320, true), (115998720, false), (117637120, false), (118456320, true), (119275520, true), (120586240, false)] 120586240 = true := by decide
private theorem h413_c2 : checkCells p413 120586240 [(121896960, false), (122552320, false), (123207680, true), (123863040, true), (124518400, true), (125337600, false), (126156800, false), (126566400, true), (126976000, true), (127385600, true), (127590400, true), (127795200, true)] 127795200 = true := by decide
private theorem h413_c3 : checkCells p413 127795200 [(128040960, true), (128286720, false), (128778240, false), (129269760, true), (129515520, true), (129638400, true), (129761280, true), (129859584, true), (129957888, true), (130056192, true), (130154496, true), (130252800, false)] 130252800 = true := by decide
private theorem h413_c4 : checkCells p413 130252800 [(130351104, false), (130547712, false), (130744320, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_413 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3407872 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3833856 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((425984 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((1155072 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((1540096 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h413_hdr h413_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h413_hdr h413_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h413_hdr h413_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h413_hdr h413_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h413_hdr h413_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h413_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (hc4)))))

private def p445 : LeafParams :=
  ⟨240123904, 4259840, 4472832, 212992, 425984, 0, 192512, 350082, 559147, 305, [(104857600, 112721920, 152084), (112721920, 119275520, 257930), (119275520, 124518400, 366350), (124518400, 127795200, 560845), (127795200, 129761280, 610371), (129761280, 130547712, 847568), (130547712, 130940928, 6381969), (130940928, 131072000, 6381969)]⟩
private theorem h445_hdr : checkLeafHeader p445 = true := by decide
private theorem h445_c0 : checkCells p445 (-131072000) [((-126842880), true), ((-122613760), false), ((-114155520), false), ((-97239040), false), ((-63406080), false), (4259840, false), (4472832, false), (54665216, false), (79761408, false), (92309504, false), (98583552, false), (101720576, false)] 101720576 = true := by decide
private theorem h445_c1 : checkCells p445 101720576 [(103289088, false), (104857600, true), (108789760, false), (110755840, false), (111738880, false), (112230400, false), (112721920, false), (114360320, true), (115998720, false), (117637120, true), (118456320, false), (118865920, false)] 118865920 = true := by decide
private theorem h445_c2 : checkCells p445 118865920 [(119275520, true), (119930880, false), (120586240, false), (121896960, false), (122552320, false), (123207680, false), (123863040, false), (124190720, false), (124518400, true), (125337600, true), (126156800, false), (126976000, false)] 126976000 = true := by decide
private theorem h445_c3 : checkCells p445 126976000 [(127385600, false), (127590400, false), (127795200, true), (128040960, true), (128286720, false), (128778240, true), (129269760, false), (129761280, false), (130154496, false), (130351104, false), (130449408, true), (130547712, false)] 130547712 = true := by decide
private theorem h445_c4 : checkCells p445 130547712 [(130940928, false), (131006464, false), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_445 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((4259840 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((4472832 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((212992 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((425984 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((192512 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h445_hdr h445_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h445_hdr h445_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h445_hdr h445_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h445_hdr h445_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h445_hdr h445_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h445_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (hc4)))))

private def p448 : LeafParams :=
  ⟨240123904, 4579328, 4685824, 212992, 425984, 0, 385024, 357613, 548138, 20983, [(104857600, 112721920, 175647), (112721920, 119275520, 251915), (119275520, 124518400, 375122), (124518400, 127795200, 532770), (127795200, 129761280, 786900), (129761280, 130547712, 1000259), (130547712, 130940928, 1000259), (130940928, 131072000, 1000259)]⟩
private theorem h448_hdr : checkLeafHeader p448 = true := by decide
private theorem h448_c0 : checkCells p448 (-131072000) [((-126832896), true), ((-122593792), false), ((-114115584), false), ((-97159168), false), ((-63246336), false), (4579328, false), (4685824, false), (54771712, false), (79814656, false), (92336128, false), (98596864, false), (101727232, false)] 101727232 = true := by decide
private theorem h448_c1 : checkCells p448 101727232 [(102509824, false), (103292416, true), (104075008, true), (104466304, false), (104857600, true), (108789760, false), (110755840, false), (111738880, false), (112721920, false), (114360320, false), (115998720, false), (117637120, true)] 117637120 = true := by decide
private theorem h448_c2 : checkCells p448 117637120 [(118456320, true), (118865920, true), (119070720, true), (119275520, true), (119930880, true), (120586240, false), (121896960, false), (123207680, true), (123863040, false), (124026880, false), (124190720, true), (124354560, true)] 124354560 = true := by decide
private theorem h448_c3 : checkCells p448 124354560 [(124518400, true), (124928000, true), (125337600, false), (126156800, false), (126976000, false), (127385600, false), (127590400, true), (127795200, true), (128286720, true), (128778240, false), (129269760, false), (129515520, true)] 129515520 = true := by decide
private theorem h448_c4 : checkCells p448 129515520 [(129638400, true), (129699840, true), (129761280, true), (129859584, true), (129957888, false), (130154496, true), (130351104, true), (130449408, true), (130498560, true), (130547712, true), (130572288, true), (130596864, true)] 130596864 = true := by decide
private theorem h448_c5 : checkCells p448 130596864 [(130646016, true), (130695168, true), (130744320, true), (130793472, true), (130842624, true), (130891776, false), (130940928, false), (131006464, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_448 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((4579328 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((4685824 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((212992 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((425984 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((385024 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h448_hdr h448_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h448_hdr h448_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h448_hdr h448_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h448_hdr h448_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h448_hdr h448_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h448_hdr h448_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h448_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p480 : LeafParams :=
  ⟨240123904, 4952064, 5005312, 0, 212992, 192512, 385024, 386390, 507038, 18645, [(91750400, 104857600, 49937), (104857600, 112721920, 229970), (112721920, 119275520, 277324), (119275520, 124518400, 406342), (124518400, 127795200, 576458), (127795200, 129761280, 883181), (129761280, 130547712, 1135581), (130547712, 130940928, 1135581), (130940928, 131072000, 1135581)]⟩
private theorem h480_hdr : checkLeafHeader p480 = true := by decide
private theorem h480_c0 : checkCells p480 (-131072000) [((-122570496), true), ((-114068992), false), ((-97065984), false), ((-63059968), false), (4952064, false), (5005312, false), (48377856, false), (70064128, false), (91750400, false), (98304000, false), (101580800, false), (103219200, false)] 103219200 = true := by decide
private theorem h480_c1 : checkCells p480 103219200 [(104038400, false), (104448000, false), (104857600, false), (108789760, false), (110755840, false), (112721920, false), (115998720, true), (117637120, false), (118456320, false), (118865920, false), (119275520, false), (120586240, true)] 120586240 = true := by decide
private theorem h480_c2 : checkCells p480 120586240 [(121896960, false), (123207680, false), (123863040, false), (124190720, false), (124518400, false), (125337600, true), (126156800, false), (126976000, false), (127385600, false), (127795200, true), (128286720, false), (128778240, false)] 128778240 = true := by decide
private theorem h480_c3 : checkCells p480 128778240 [(129269760, false), (129515520, false), (129638400, false), (129761280, false), (129957888, true), (130154496, false), (130351104, false), (130547712, true), (130646016, false), (130744320, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_480 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((4952064 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((5005312 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((212992 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((192512 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((385024 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h480_hdr h480_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h480_hdr h480_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h480_hdr h480_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h480_hdr h480_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h480_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (hc3))))

private def p490 : LeafParams :=
  ⟨240123904, 4259840, 4685824, 0, 425984, 770048, 1155072, 353194, 551707, 25634, [(104857600, 112721920, 151036), (112721920, 119275520, 248898), (119275520, 124518400, 372648), (124518400, 127795200, 560424), (127795200, 129761280, 761662), (129761280, 130547712, 761662), (130547712, 130940928, 761662), (130940928, 131072000, 761662)]⟩
private theorem h490_hdr : checkLeafHeader p490 = true := by decide
private theorem h490_c0 : checkCells p490 (-131072000) [((-126842880), true), ((-122613760), false), ((-114155520), false), ((-97239040), false), ((-63406080), false), (4259840, false), (4685824, false), (54771712, false), (79814656, false), (92336128, false), (98596864, false), (101727232, false)] 101727232 = true := by decide
private theorem h490_c1 : checkCells p490 101727232 [(103292416, false), (104075008, true), (104857600, true), (108789760, false), (110755840, false), (111738880, true), (112230400, true), (112721920, true), (114360320, true), (115998720, false), (117637120, false), (118046720, false)] 118046720 = true := by decide
private theorem h490_c2 : checkCells p490 118046720 [(118456320, true), (118865920, true), (119275520, true), (120586240, true), (121896960, false), (123207680, false), (123535360, true), (123863040, true), (124518400, true), (125337600, false), (126156800, false), (126566400, false)] 126566400 = true := by decide
private theorem h490_c3 : checkCells p490 126566400 [(126976000, true), (127180800, true), (127385600, true), (127590400, true), (127795200, true), (128040960, true), (128286720, false), (128778240, false), (129269760, true), (129515520, true), (129638400, true), (129761280, true)] 129761280 = true := by decide
private theorem h490_c4 : checkCells p490 129761280 [(129810432, true), (129859584, true), (129957888, true), (130056192, true), (130154496, true), (130252800, true), (130351104, false), (130547712, false), (130744320, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_490 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((4259840 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((4685824 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((425984 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((770048 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((1155072 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h490_hdr h490_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h490_hdr h490_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h490_hdr h490_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h490_hdr h490_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h490_hdr h490_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h490_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (hc4)))))

private def p502 : LeafParams :=
  ⟨240123904, 3833856, 4046848, 0, 851968, 1540096, 2310144, 355727, 543397, 36844, [(104857600, 112721920, 149397), (112721920, 119275520, 254391), (119275520, 124518400, 389088), (124518400, 127795200, 535702), (127795200, 129761280, 535702), (129761280, 130547712, 535702), (130547712, 130940928, 535702), (130940928, 131072000, 535702)]⟩
private theorem h502_hdr : checkLeafHeader p502 = true := by decide
private theorem h502_c0 : checkCells p502 (-131072000) [((-126856192), true), ((-122640384), false), ((-114208768), false), ((-97345536), false), ((-63619072), false), (3833856, false), (4046848, false), (54452224, false), (79654912, false), (92256256, false), (98556928, false), (101707264, false)] 101707264 = true := by decide
private theorem h502_c1 : checkCells p502 101707264 [(102494848, false), (103282432, true), (103676224, true), (104070016, true), (104857600, true), (108789760, true), (109772800, false), (110264320, false), (110755840, true), (111738880, true), (112721920, true), (114360320, true)] 114360320 = true := by decide
private theorem h502_c2 : checkCells p502 114360320 [(115998720, false), (116817920, false), (117227520, true), (117637120, true), (118456320, true), (119275520, true), (120586240, true), (121896960, false), (122224640, true), (122552320, true), (122880000, true), (123207680, true)] 123207680 = true := by decide
private theorem h502_c3 : checkCells p502 123207680 [(123535360, true), (123863040, true), (124190720, true), (124518400, true), (125337600, true), (126156800, false), (126976000, true), (127385600, true), (127795200, true), (128040960, true), (128286720, true), (128532480, true)] 128532480 = true := by decide
private theorem h502_c4 : checkCells p502 128532480 [(128655360, true), (128778240, true), (128839680, true), (128901120, true), (128962560, true), (129024000, true), (129085440, true), (129146880, true), (129208320, true), (129269760, true), (129331200, true), (129392640, true)] 129392640 = true := by decide
private theorem h502_c5 : checkCells p502 129392640 [(129454080, true), (129515520, true), (129638400, true), (129761280, true), (129859584, true), (129957888, false), (130154496, false), (130547712, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_502 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3833856 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((4046848 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((851968 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((1540096 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((2310144 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h502_hdr h502_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h502_hdr h502_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h502_hdr h502_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h502_hdr h502_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h502_hdr h502_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h502_hdr h502_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h502_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p517 : LeafParams :=
  ⟨240123904, 3407872, 4259840, 2555904, 3407872, 1540096, 3080192, 374470, 505556, 61597, [(91750400, 104857600, 33715), (104857600, 112721920, 166989), (112721920, 119275520, 252032), (119275520, 124518400, 332066), (124518400, 127795200, 382052), (127795200, 129761280, 382052), (129761280, 130547712, 382052), (130547712, 130940928, 382052), (130940928, 131072000, 382052)]⟩
private theorem h517_hdr : checkLeafHeader p517 = true := by decide
private theorem h517_c0 : checkCells p517 (-131072000) [((-122667008), true), ((-114262016), false), ((-97452032), false), ((-63832064), false), (3407872, false), (4259840, false), (48005120, false), (69877760, false), (91750400, false), (98304000, false), (101580800, false), (104857600, true)] 104857600 = true := by decide
private theorem h517_c1 : checkCells p517 104857600 [(108789760, true), (110755840, true), (112721920, true), (115998720, true), (117637120, true), (119275520, true), (120586240, true), (121896960, true), (123207680, true), (123863040, true), (124518400, true), (125337600, true)] 125337600 = true := by decide
private theorem h517_c2 : checkCells p517 125337600 [(126156800, true), (126976000, true), (127795200, true), (128286720, true), (128778240, true), (129761280, true), (130154496, true), (130547712, true), (130940928, true), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_517 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3407872 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((4259840 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((2555904 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((3407872 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((1540096 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((3080192 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h517_hdr h517_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h517_hdr h517_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h517_hdr h517_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h517_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (hc2)))

private def p575 : LeafParams :=
  ⟨240123904, 6815744, 8519680, 1703936, 3407872, 0, 1540096, 408196, 469000, 2896, [(91750400, 104857600, 81676), (104857600, 112721920, 184476), (112721920, 119275520, 189459), (119275520, 124518400, 189459), (124518400, 127795200, 571468), (127795200, 129761280, 2773359), (129761280, 130547712, 2773359), (130547712, 130940928, 2773359), (130940928, 131072000, 2773359)]⟩
private theorem h575_hdr : checkLeafHeader p575 = true := by decide
private theorem h575_c0 : checkCells p575 (-131072000) [((-113836032), true), ((-96600064), false), ((-62128128), false), ((-27656192), false), (6815744, false), (8519680, false), (50135040, false), (70942720, false), (91750400, false), (98304000, false), (101580800, false), (104857600, true)] 104857600 = true := by decide
private theorem h575_c1 : checkCells p575 104857600 [(108789760, true), (110755840, false), (112721920, true), (114360320, true), (115998720, false), (119275520, true), (121896960, false), (124518400, false), (126156800, false), (126976000, true), (127795200, false), (129761280, false)] 129761280 = true := by decide
private theorem h575_c2 : checkCells p575 129761280 [(130547712, false), (130940928, false), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_575 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((6815744 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((8519680 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((1703936 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((3407872 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((1540096 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h575_hdr h575_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h575_hdr h575_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h575_hdr h575_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h575_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (hc2)))

private def p599 : LeafParams :=
  ⟨240123904, 17039360, 20447232, 0, 3407872, 0, 6160384, 404408, 485508, 74353, [(104857600, 112721920, 78241), (112721920, 119275520, 203843), (119275520, 124518400, 231611), (124518400, 127795200, 231611), (127795200, 129761280, 231611), (129761280, 130547712, 231611), (130547712, 130940928, 231611), (130940928, 131072000, 231611)]⟩
private theorem h599_hdr : checkLeafHeader p599 = true := by decide
private theorem h599_c0 : checkCells p599 (-131072000) [((-94044160), true), ((-57016320), false), ((-19988480), false), (17039360, false), (20447232, false), (62652416, false), (83755008, false), (104857600, true), (112721920, true), (115998720, true), (119275520, true), (121896960, true)] 121896960 = true := by decide
private theorem h599_c1 : checkCells p599 121896960 [(124518400, true), (126156800, true), (127795200, true), (128778240, true), (129761280, false), (130547712, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_599 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((17039360 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((20447232 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((3407872 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((6160384 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h599_hdr h599_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h599_hdr h599_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h599_hdr hbR (intervalNeg_trans hc0 (hc1))

private def p614 : LeafParams :=
  ⟨240123904, 13631488, 20447232, 81788928, 95420416, 0, 6160384, 665337, 85085, 0, [(52428800, 73400320, 108213), (73400320, 91750400, 108213), (91750400, 104857600, 108213), (104857600, 112721920, 108213), (112721920, 119275520, 1118453), (119275520, 124518400, 1598630), (124518400, 127795200, 1598630), (127795200, 129761280, 1598630), (129761280, 130547712, 1598630), (130547712, 130940928, 1598630), (130940928, 131072000, 1598630)]⟩
private theorem h614_hdr : checkLeafHeader p614 = true := by decide
private theorem h614_c0 : checkCells p614 (-131072000) [((-58720256), false), (13631488, false), (20447232, false), (52428800, false), (73400320, false), (91750400, false), (104857600, false), (112721920, true), (119275520, false), (124518400, false), (127795200, false), (129761280, false)] 129761280 = true := by decide
private theorem h614_c1 : checkCells p614 129761280 [(130547712, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_614 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((13631488 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((20447232 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((81788928 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((95420416 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((6160384 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h614_hdr h614_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h614_hdr h614_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h614_hdr hbR (intervalNeg_trans hc0 (hc1))

end Erdos1038.Stage2Cert06
