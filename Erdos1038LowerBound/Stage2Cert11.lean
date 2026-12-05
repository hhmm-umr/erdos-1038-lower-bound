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
# Stage 2 Pure-Kernel Leaf Certificates — Shard 11

Verifies 27 Stage-2 leaves (1401 adaptive `t`-cells) using pure-kernel `by decide`.
-/

@[expose] public section

open scoped Real
open Polynomial Erdos1038.Canonical Erdos1038.CellEval

namespace Erdos1038.Stage2Cert11

private def p20 : LeafParams :=
  ⟨240123904, 1277952, 1703936, 851968, 1277952, 0, 385024, 273219, 657564, 0, [(112721920, 119275520, 156772), (119275520, 124518400, 300660), (124518400, 127795200, 337637), (127795200, 129761280, 337637), (129761280, 130547712, 3584676), (130547712, 130940928, 3584676), (130940928, 131072000, 3584676)]⟩
private theorem h20_hdr : checkLeafHeader p20 = true := by decide
private theorem h20_c0 : checkCells p20 (-131072000) [((-122800128), true), ((-114528256), false), ((-97984512), false), ((-64897024), false), (1277952, false), (1703936, false), (57212928, false), (84967424, false), (98844672, false), (105783296, false), (109252608, false), (110987264, false)] 110987264 = true := by decide
private theorem h20_c1 : checkCells p20 110987264 [(112721920, false), (115998720, false), (117637120, false), (119275520, true), (121896960, false), (123207680, false), (123863040, false), (124518400, false), (125337600, false), (126156800, false), (126976000, false), (127795200, false)] 127795200 = true := by decide
private theorem h20_c2 : checkCells p20 127795200 [(128778240, false), (129269760, false), (129331200, false), (129392640, false), (129515520, false), (129761280, false), (130547712, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_20 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((1277952 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((1703936 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((851968 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((1277952 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((385024 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h20_hdr h20_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h20_hdr h20_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h20_hdr h20_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h20_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (hc2)))

private def p35 : LeafParams :=
  ⟨240123904, 0, 851968, 1703936, 2555904, 0, 770048, 206496, 741177, 0, [(119275520, 124518400, 124897), (124518400, 127795200, 124897), (127795200, 129761280, 705200), (129761280, 130547712, 3363087), (130547712, 130940928, 3363087), (130940928, 131072000, 3363087)]⟩
private theorem h35_hdr : checkLeafHeader p35 = true := by decide
private theorem h35_c0 : checkCells p35 (-131072000) [((-122880000), false), ((-114688000), false), ((-98304000), false), ((-65536000), false), (0, false), (851968, false), (60063744, false), (89669632, false), (104472576, false), (111874048, false), (115574784, false), (119275520, true)] 119275520 = true := by decide
private theorem h35_c1 : checkCells p35 119275520 [(121896960, false), (124518400, false), (126156800, false), (126976000, false), (127795200, false), (128778240, false), (128901120, false), (129024000, false), (129269760, false), (129761280, false), (130547712, false), (130940928, false)] 130940928 = true := by decide
private theorem h35_c2 : checkCells p35 130940928 [(131072000, false)] 131072000 = true := by decide
theorem s2_leaf_35 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((851968 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((1703936 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((2555904 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((770048 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h35_hdr h35_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h35_hdr h35_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h35_hdr h35_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h35_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (hc2)))

private def p38 : LeafParams :=
  ⟨240123904, 851968, 1703936, 1703936, 2555904, 0, 770048, 276458, 649823, 0, [(112721920, 119275520, 167020), (119275520, 124518400, 213964), (124518400, 127795200, 213964), (127795200, 129761280, 823618), (129761280, 130547712, 3910615), (130547712, 130940928, 3910615), (130940928, 131072000, 3910615)]⟩
private theorem h38_hdr : checkLeafHeader p38 = true := by decide
private theorem h38_c0 : checkCells p38 (-131072000) [((-122826752), true), ((-114581504), false), ((-98091008), false), ((-65110016), false), (851968, false), (1703936, false), (57212928, false), (84967424, false), (98844672, false), (105783296, false), (109252608, false), (112721920, true)] 112721920 = true := by decide
private theorem h38_c1 : checkCells p38 112721920 [(115998720, false), (117637120, false), (118456320, false), (119275520, false), (120586240, true), (121896960, false), (123207680, false), (124518400, false), (126156800, false), (126976000, false), (127795200, false), (128778240, false)] 128778240 = true := by decide
private theorem h38_c2 : checkCells p38 128778240 [(128901120, false), (128962560, false), (129024000, false), (129269760, false), (129761280, false), (130547712, false), (130940928, false), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_38 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((851968 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((1703936 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((1703936 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((2555904 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((770048 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h38_hdr h38_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h38_hdr h38_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h38_hdr h38_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h38_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (hc2)))

private def p48 : LeafParams :=
  ⟨240123904, 1703936, 1916928, 212992, 425984, 0, 385024, 276464, 654691, 18532, [(112721920, 119275520, 164748), (119275520, 124518400, 296972), (124518400, 127795200, 448562), (127795200, 129761280, 681462), (129761280, 130547712, 876090), (130547712, 130940928, 876090), (130940928, 131072000, 876090)]⟩
private theorem h48_hdr : checkLeafHeader p48 = true := by decide
private theorem h48_c0 : checkCells p48 (-131072000) [((-126922752), true), ((-122773504), false), ((-114475008), false), ((-97878016), false), ((-64684032), false), (1703936, false), (1916928, false), (57319424, false), (85020672, false), (98871296, false), (105796608, false), (109259264, false)] 109259264 = true := by decide
private theorem h48_c1 : checkCells p48 109259264 [(110990592, false), (112721920, true), (115998720, false), (117637120, true), (118456320, false), (118865920, false), (119275520, true), (120586240, true), (121896960, false), (123207680, false), (123863040, false), (124190720, true)] 124190720 = true := by decide
private theorem h48_c2 : checkCells p48 124190720 [(124518400, true), (125337600, true), (126156800, false), (126976000, false), (127385600, false), (127590400, true), (127795200, true), (128286720, true), (128778240, false), (129269760, false), (129515520, true), (129638400, true)] 129638400 = true := by decide
private theorem h48_c3 : checkCells p48 129638400 [(129761280, true), (129859584, true), (129957888, false), (130154496, false), (130351104, true), (130449408, true), (130547712, true), (130596864, true), (130646016, true), (130695168, true), (130744320, false), (130793472, false)] 130793472 = true := by decide
private theorem h48_c4 : checkCells p48 130793472 [(130842624, false), (130940928, false), (131006464, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_48 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((1703936 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((1916928 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((212992 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((425984 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((385024 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h48_hdr h48_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h48_hdr h48_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h48_hdr h48_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h48_hdr h48_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h48_hdr h48_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h48_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (hc4)))))

private def p79 : LeafParams :=
  ⟨240123904, 2342912, 2555904, 425984, 638976, 385024, 770048, 282700, 646105, 22641, [(112721920, 119275520, 164578), (119275520, 124518400, 291948), (124518400, 127795200, 450674), (127795200, 129761280, 651067), (129761280, 130547712, 761439), (130547712, 130940928, 761439), (130940928, 131072000, 761439)]⟩
private theorem h79_hdr : checkLeafHeader p79 = true := by decide
private theorem h79_c0 : checkCells p79 (-131072000) [((-126902784), true), ((-122733568), false), ((-114395136), false), ((-97718272), false), ((-64364544), false), (2342912, false), (2555904, false), (57638912, false), (85180416, false), (98951168, false), (105836544, false), (109279232, false)] 109279232 = true := by decide
private theorem h79_c1 : checkCells p79 109279232 [(111000576, false), (112721920, true), (115998720, false), (117637120, false), (118456320, false), (118865920, true), (119275520, true), (120586240, true), (121896960, false), (123207680, false), (123535360, false), (123863040, true)] 123863040 = true := by decide
private theorem h79_c2 : checkCells p79 123863040 [(124190720, true), (124518400, true), (125337600, false), (126156800, false), (126976000, false), (127385600, true), (127590400, true), (127795200, true), (128286720, true), (128778240, false), (129269760, true), (129515520, true)] 129515520 = true := by decide
private theorem h79_c3 : checkCells p79 129515520 [(129638400, true), (129699840, true), (129761280, true), (129810432, true), (129859584, true), (129957888, true), (130154496, true), (130351104, true), (130449408, true), (130498560, true), (130547712, true), (130596864, true)] 130596864 = true := by decide
private theorem h79_c4 : checkCells p79 130596864 [(130646016, true), (130744320, true), (130842624, true), (130940928, false), (131006464, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_79 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((2342912 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((2555904 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((425984 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((638976 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((385024 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((770048 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h79_hdr h79_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h79_hdr h79_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h79_hdr h79_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h79_hdr h79_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h79_hdr h79_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h79_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (hc4)))))

private def p88 : LeafParams :=
  ⟨240123904, 2129920, 2555904, 425984, 851968, 770048, 1155072, 284124, 642387, 26920, [(112721920, 119275520, 163598), (119275520, 124518400, 291369), (124518400, 127795200, 450430), (127795200, 129761280, 618959), (129761280, 130547712, 618959), (130547712, 130940928, 618959), (130940928, 131072000, 618959)]⟩
private theorem h88_hdr : checkLeafHeader p88 = true := by decide
private theorem h88_c0 : checkCells p88 (-131072000) [((-130031360), true), ((-128990720), false), ((-126909440), false), ((-122746880), false), ((-114421760), false), ((-97771520), false), ((-64471040), false), (2129920, false), (2555904, false), (57638912, false), (85180416, false), (98951168, false)] 98951168 = true := by decide
private theorem h88_c1 : checkCells p88 98951168 [(105836544, false), (109279232, false), (111000576, false), (111430912, false), (111646080, true), (111861248, true), (112076416, true), (112291584, true), (112721920, true), (115998720, false), (117637120, false), (118046720, false)] 118046720 = true := by decide
private theorem h88_c2 : checkCells p88 118046720 [(118149120, true), (118251520, true), (118456320, true), (118865920, true), (119275520, true), (120586240, true), (121896960, false), (123207680, false), (123289600, false), (123371520, true), (123535360, true), (123863040, true)] 123863040 = true := by decide
private theorem h88_c3 : checkCells p88 123863040 [(124190720, true), (124518400, true), (125337600, true), (126156800, false), (126566400, false), (126771200, true), (126873600, true), (126924800, true), (126976000, true), (127027200, true), (127078400, true), (127129600, true)] 127129600 = true := by decide
private theorem h88_c4 : checkCells p88 127129600 [(127180800, true), (127283200, true), (127385600, true), (127590400, true), (127795200, true), (128040960, true), (128286720, false), (128778240, false), (129269760, false), (129515520, true), (129638400, true), (129761280, true)] 129761280 = true := by decide
private theorem h88_c5 : checkCells p88 129761280 [(129859584, true), (129957888, true), (130056192, true), (130105344, true), (130154496, true), (130179072, true), (130203648, true), (130228224, true), (130252800, true), (130265088, true), (130277376, true), (130289664, true)] 130289664 = true := by decide
private theorem h88_c6 : checkCells p88 130289664 [(130301952, true), (130314240, true), (130326528, true), (130338816, true), (130351104, true), (130363392, true), (130375680, true), (130387968, true), (130400256, true), (130412544, true), (130424832, true), (130437120, true)] 130437120 = true := by decide
private theorem h88_c7 : checkCells p88 130437120 [(130449408, true), (130461696, true), (130473984, true), (130498560, true), (130523136, true), (130547712, true), (130560000, true), (130572288, true), (130596864, true), (130621440, true), (130646016, true), (130695168, false)] 130695168 = true := by decide
private theorem h88_c8 : checkCells p88 130695168 [(130744320, false), (130842624, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_88 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((2129920 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((2555904 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((425984 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((851968 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((770048 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((1155072 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h88_hdr h88_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h88_hdr h88_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h88_hdr h88_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h88_hdr h88_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h88_hdr h88_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h88_hdr h88_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc6 := checkCells_cons_sound h88_hdr h88_c6 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc7 := checkCells_cons_sound h88_hdr h88_c7 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc8 := checkCells_cons_sound h88_hdr h88_c8 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h88_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (intervalNeg_trans hc5 (intervalNeg_trans hc6 (intervalNeg_trans hc7 (hc8)))))))))

private def p137 : LeafParams :=
  ⟨240123904, 3008512, 3021824, 0, 106496, 0, 48128, 342987, 567576, 50, [(104857600, 112721920, 156153), (112721920, 119275520, 259891), (119275520, 124518400, 384775), (124518400, 127795200, 566625), (127795200, 129761280, 822980), (129761280, 130547712, 1329535), (130547712, 130940928, 1499886), (130940928, 131072000, 12645782)]⟩
private theorem h137_hdr : checkLeafHeader p137 = true := by decide
private theorem h137_c0 : checkCells p137 (-131072000) [((-126881984), false), ((-122691968), false), ((-114311936), false), ((-97551872), false), ((-64031744), false), (3008512, false), (3021824, false), (53939712, false), (79398656, false), (92128128, false), (98492864, false), (101675232, false)] 101675232 = true := by decide
private theorem h137_c1 : checkCells p137 101675232 [(103266416, false), (103664212, false), (104062008, false), (104459804, false), (104857600, false), (108789760, false), (110755840, false), (111738880, false), (112230400, false), (112721920, false), (114360320, false), (115998720, false)] 115998720 = true := by decide
private theorem h137_c2 : checkCells p137 115998720 [(116817920, false), (117637120, false), (118456320, false), (118865920, false), (119275520, false), (119930880, false), (120586240, false), (121896960, false), (122552320, false), (123207680, false), (123535360, false), (123863040, false)] 123863040 = true := by decide
private theorem h137_c3 : checkCells p137 123863040 [(124190720, false), (124518400, true), (124928000, false), (125337600, false), (126156800, false), (126566400, false), (126976000, false), (127385600, true), (127590400, false), (127692800, false), (127795200, false), (128040960, false)] 128040960 = true := by decide
private theorem h137_c4 : checkCells p137 128040960 [(128286720, false), (128778240, false), (129024000, false), (129269760, true), (129392640, true), (129515520, true), (129638400, true), (129699840, false), (129761280, false), (129957888, false), (130154496, false), (130351104, false)] 130351104 = true := by decide
private theorem h137_c5 : checkCells p137 130351104 [(130547712, false), (130744320, false), (130842624, false), (130891776, false), (130916352, true), (130940928, false), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_137 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3008512 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3021824 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((106496 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((48128 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h137_hdr h137_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h137_hdr h137_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h137_hdr h137_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h137_hdr h137_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h137_hdr h137_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h137_hdr h137_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h137_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p155 : LeafParams :=
  ⟨240123904, 3101696, 3115008, 0, 106496, 48128, 96256, 343689, 566454, 12315, [(104857600, 112721920, 155625), (112721920, 119275520, 256440), (119275520, 124518400, 386159), (124518400, 127795200, 544445), (127795200, 129761280, 842787), (129761280, 130547712, 1274257), (130547712, 130940928, 1509590), (130940928, 131072000, 1509590)]⟩
private theorem h155_hdr : checkLeafHeader p155 = true := by decide
private theorem h155_c0 : checkCells p155 (-131072000) [((-126879072), false), ((-122686144), false), ((-114300288), false), ((-97528576), false), ((-63985152), false), (3101696, false), (3115008, false), (53986304, false), (79421952, false), (92139776, false), (98498688, false), (101678144, false)] 101678144 = true := by decide
private theorem h155_c1 : checkCells p155 101678144 [(103267872, false), (104062736, true), (104460168, false), (104857600, false), (108789760, false), (110755840, true), (111738880, true), (112230400, false), (112721920, true), (113541120, false), (114360320, false), (115998720, false)] 115998720 = true := by decide
private theorem h155_c2 : checkCells p155 115998720 [(116817920, false), (117637120, false), (118456320, true), (118865920, false), (119275520, false), (119930880, false), (120586240, false), (121896960, false), (122552320, false), (123207680, false), (123535360, false), (123863040, false)] 123863040 = true := by decide
private theorem h155_c3 : checkCells p155 123863040 [(124190720, true), (124354560, false), (124518400, false), (124928000, false), (125337600, false), (126156800, false), (126566400, false), (126976000, false), (127385600, true), (127590400, false), (127692800, false), (127795200, false)] 127795200 = true := by decide
private theorem h155_c4 : checkCells p155 127795200 [(128040960, false), (128286720, false), (128778240, false), (129269760, false), (129515520, false), (129638400, false), (129699840, false), (129761280, false), (129957888, false), (130154496, false), (130351104, false), (130449408, false)] 130449408 = true := by decide
private theorem h155_c5 : checkCells p155 130449408 [(130498560, false), (130547712, true), (130596864, true), (130646016, false), (130744320, false), (130842624, false), (130940928, false), (131006464, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_155 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3101696 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3115008 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((106496 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((48128 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((96256 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h155_hdr h155_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h155_hdr h155_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h155_hdr h155_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h155_hdr h155_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h155_hdr h155_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h155_hdr h155_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h155_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p192 : LeafParams :=
  ⟨240123904, 3301376, 3314688, 0, 106496, 48128, 96256, 344535, 565666, 12313, [(104857600, 112721920, 155077), (112721920, 119275520, 255958), (119275520, 124518400, 386483), (124518400, 127795200, 544114), (127795200, 129761280, 842611), (129761280, 130547712, 1274071), (130547712, 130940928, 1509396), (130940928, 131072000, 1509396)]⟩
private theorem h192_hdr : checkLeafHeader p192 = true := by decide
private theorem h192_c0 : checkCells p192 (-131072000) [((-126872832), false), ((-122673664), false), ((-114275328), false), ((-97478656), false), ((-63885312), false), (3301376, false), (3314688, false), (54086144, false), (79471872, false), (92164736, false), (98511168, false), (101684384, false)] 101684384 = true := by decide
private theorem h192_c1 : checkCells p192 101684384 [(103270992, false), (104064296, false), (104460948, false), (104857600, false), (108789760, false), (110755840, true), (111738880, false), (112230400, false), (112721920, false), (113541120, false), (114360320, false), (115998720, false)] 115998720 = true := by decide
private theorem h192_c2 : checkCells p192 115998720 [(116817920, false), (117637120, false), (118456320, true), (118865920, false), (119275520, false), (119930880, false), (120586240, false), (121896960, false), (122552320, false), (123207680, false), (123863040, true), (124190720, false)] 124190720 = true := by decide
private theorem h192_c3 : checkCells p192 124190720 [(124354560, false), (124518400, false), (124928000, false), (125337600, false), (126156800, false), (126566400, false), (126976000, false), (127385600, true), (127590400, false), (127692800, false), (127795200, false), (128286720, true)] 128286720 = true := by decide
private theorem h192_c4 : checkCells p192 128286720 [(128778240, false), (129269760, false), (129515520, false), (129638400, false), (129761280, true), (129957888, false), (130154496, false), (130351104, false), (130449408, false), (130498560, false), (130547712, true), (130596864, false)] 130596864 = true := by decide
private theorem h192_c5 : checkCells p192 130596864 [(130646016, false), (130744320, false), (130842624, false), (130940928, false), (131006464, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_192 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3301376 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3314688 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((106496 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((48128 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((96256 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h192_hdr h192_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h192_hdr h192_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h192_hdr h192_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h192_hdr h192_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h192_hdr h192_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h192_hdr h192_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h192_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p205 : LeafParams :=
  ⟨240123904, 3394560, 3407872, 0, 106496, 0, 48128, 344674, 565980, 50, [(104857600, 112721920, 155316), (112721920, 119275520, 258356), (119275520, 124518400, 386767), (124518400, 127795200, 565456), (127795200, 129761280, 822485), (129761280, 130547712, 1329170), (130547712, 130940928, 1499499), (130940928, 131072000, 12642184)]⟩
private theorem h205_hdr : checkLeafHeader p205 = true := by decide
private theorem h205_c0 : checkCells p205 (-131072000) [((-126869920), false), ((-122667840), false), ((-114263680), false), ((-97455360), false), ((-63838720), false), (3394560, false), (3407872, false), (54132736, false), (79495168, false), (92176384, false), (98516992, false), (101687296, false)] 101687296 = true := by decide
private theorem h205_c1 : checkCells p205 101687296 [(103272448, false), (104857600, false), (108789760, false), (110755840, false), (111738880, false), (112230400, false), (112721920, false), (114360320, false), (115998720, false), (116817920, false), (117637120, false), (118456320, false)] 118456320 = true := by decide
private theorem h205_c2 : checkCells p205 118456320 [(118865920, false), (119275520, false), (119930880, false), (120586240, false), (121896960, false), (122552320, false), (123207680, false), (123863040, false), (124190720, false), (124518400, false), (124928000, false), (125337600, false)] 125337600 = true := by decide
private theorem h205_c3 : checkCells p205 125337600 [(126156800, false), (126976000, true), (127385600, false), (127590400, false), (127795200, false), (128040960, false), (128286720, false), (128778240, false), (129024000, false), (129269760, false), (129392640, false), (129515520, false)] 129515520 = true := by decide
private theorem h205_c4 : checkCells p205 129515520 [(129638400, false), (129699840, false), (129761280, false), (129957888, false), (130154496, false), (130351104, false), (130547712, false), (130744320, false), (130842624, false), (130891776, false), (130916352, false), (130940928, false)] 130940928 = true := by decide
private theorem h205_c5 : checkCells p205 130940928 [(131072000, false)] 131072000 = true := by decide
theorem s2_leaf_205 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3394560 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3407872 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((106496 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((48128 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h205_hdr h205_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h205_hdr h205_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h205_hdr h205_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h205_hdr h205_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h205_hdr h205_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h205_hdr h205_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h205_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p213 : LeafParams :=
  ⟨240123904, 3354624, 3407872, 106496, 212992, 0, 192512, 345427, 564081, 14629, [(104857600, 112721920, 154156), (112721920, 119275520, 253536), (119275520, 124518400, 382869), (124518400, 127795200, 532788), (127795200, 129761280, 832864), (129761280, 130547712, 1188496), (130547712, 130940928, 1419657), (130940928, 131072000, 1419657)]⟩
private theorem h213_hdr : checkLeafHeader p213 = true := by decide
private theorem h213_c0 : checkCells p213 (-131072000) [((-126871168), true), ((-122670336), false), ((-114268672), false), ((-97465344), false), ((-63858688), false), (3354624, false), (3407872, false), (54132736, false), (79495168, false), (92176384, false), (98516992, false), (101687296, false)] 101687296 = true := by decide
private theorem h213_c1 : checkCells p213 101687296 [(103272448, false), (103668736, false), (104065024, false), (104461312, false), (104857600, true), (108789760, false), (109772800, false), (110755840, true), (111247360, true), (111738880, true), (112230400, true), (112476160, true)] 112476160 = true := by decide
private theorem h213_c2 : checkCells p213 112476160 [(112721920, true), (113541120, true), (114360320, false), (115998720, false), (116817920, false), (117637120, true), (118046720, true), (118456320, true), (118865920, true), (119070720, false), (119275520, true), (119930880, true)] 119930880 = true := by decide
private theorem h213_c3 : checkCells p213 119930880 [(120586240, false), (121896960, false), (122552320, false), (123207680, false), (123863040, true), (124190720, true), (124272640, false), (124354560, true), (124518400, true), (124928000, true), (125337600, false), (126156800, false)] 126156800 = true := by decide
private theorem h213_c4 : checkCells p213 126156800 [(126566400, false), (126976000, false), (127385600, false), (127590400, false), (127692800, true), (127795200, false), (128040960, false), (128286720, false), (128778240, false), (129269760, false), (129515520, false), (129638400, true)] 129638400 = true := by decide
private theorem h213_c5 : checkCells p213 129638400 [(129699840, true), (129761280, false), (129957888, true), (130154496, false), (130351104, false), (130400256, true), (130449408, true), (130473984, true), (130498560, true), (130510848, true), (130523136, true), (130535424, true)] 130535424 = true := by decide
private theorem h213_c6 : checkCells p213 130535424 [(130547712, true), (130572288, true), (130596864, true), (130646016, true), (130695168, true), (130744320, true), (130793472, true), (130842624, true), (130867200, true), (130891776, true), (130916352, false), (130940928, false)] 130940928 = true := by decide
private theorem h213_c7 : checkCells p213 130940928 [(130957312, false), (130973696, false), (131006464, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_213 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3354624 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3407872 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((106496 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((212992 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((192512 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h213_hdr h213_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h213_hdr h213_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h213_hdr h213_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h213_hdr h213_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h213_hdr h213_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h213_hdr h213_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc6 := checkCells_cons_sound h213_hdr h213_c6 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc7 := checkCells_cons_sound h213_hdr h213_c7 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h213_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (intervalNeg_trans hc5 (intervalNeg_trans hc6 (hc7))))))))

private def p234 : LeafParams :=
  ⟨240123904, 2555904, 2768896, 425984, 638976, 192512, 385024, 281655, 649006, 408, [(112721920, 119275520, 157145), (119275520, 124518400, 301929), (124518400, 127795200, 340826), (127795200, 129761280, 340826), (129761280, 130547712, 3536386), (130547712, 130940928, 3536386), (130940928, 131072000, 3536386)]⟩
private theorem h234_hdr : checkLeafHeader p234 = true := by decide
private theorem h234_c0 : checkCells p234 (-131072000) [((-126896128), true), ((-122720256), false), ((-114368512), false), ((-97665024), false), ((-64258048), false), (2555904, false), (2768896, false), (57745408, false), (85233664, false), (98977792, false), (105849856, false), (109285888, false)] 109285888 = true := by decide
private theorem h234_c1 : checkCells p234 109285888 [(111003904, false), (111862912, false), (112292416, false), (112721920, true), (115998720, false), (117637120, false), (118456320, false), (118865920, false), (119275520, true), (120586240, false), (121896960, false), (123207680, false)] 123207680 = true := by decide
private theorem h234_c2 : checkCells p234 123207680 [(123863040, false), (124190720, true), (124354560, false), (124518400, true), (124723200, true), (124928000, false), (125337600, false), (125747200, false), (126156800, false), (126566400, false), (126976000, false), (127795200, false)] 127795200 = true := by decide
private theorem h234_c3 : checkCells p234 127795200 [(128778240, false), (129269760, false), (129331200, false), (129361920, false), (129392640, false), (129515520, false), (129761280, false), (130547712, false), (130940928, false), (131006464, false), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_234 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((2555904 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((2768896 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((425984 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((638976 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((192512 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((385024 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h234_hdr h234_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h234_hdr h234_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h234_hdr h234_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h234_hdr h234_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h234_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (hc3))))

private def p262 : LeafParams :=
  ⟨240123904, 2981888, 3407872, 425984, 851968, 1155072, 1540096, 347745, 554645, 30403, [(104857600, 112721920, 149193), (112721920, 119275520, 245080), (119275520, 124518400, 366851), (124518400, 127795200, 540396), (127795200, 129761280, 712732), (129761280, 130547712, 712732), (130547712, 130940928, 712732), (130940928, 131072000, 712732)]⟩
private theorem h262_hdr : checkLeafHeader p262 = true := by decide
private theorem h262_c0 : checkCells p262 (-131072000) [((-122693632), true), ((-114315264), false), ((-97558528), false), ((-64045056), false), (2981888, false), (3407872, false), (54132736, false), (79495168, false), (92176384, false), (98516992, false), (101687296, false), (104857600, true)] 104857600 = true := by decide
private theorem h262_c1 : checkCells p262 104857600 [(108789760, false), (110755840, false), (111738880, true), (112721920, true), (114360320, false), (115998720, false), (117637120, false), (118456320, true), (119275520, true), (120586240, false), (121896960, false), (122552320, false)] 122552320 = true := by decide
private theorem h262_c2 : checkCells p262 122552320 [(123207680, true), (123863040, true), (124518400, true), (125337600, false), (126156800, false), (126976000, true), (127385600, true), (127795200, true), (128286720, true), (128778240, false), (129269760, false), (129515520, false)] 129515520 = true := by decide
private theorem h262_c3 : checkCells p262 129515520 [(129761280, true), (129957888, true), (130154496, false), (130351104, false), (130547712, true), (130646016, false), (130744320, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_262 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((2981888 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3407872 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((425984 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((851968 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((1155072 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((1540096 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h262_hdr h262_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h262_hdr h262_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h262_hdr h262_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h262_hdr h262_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h262_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (hc3))))

private def p267 : LeafParams :=
  ⟨240123904, 2981888, 3407872, 851968, 1277952, 385024, 770048, 346674, 557069, 1008, [(104857600, 112721920, 145072), (112721920, 119275520, 245822), (119275520, 124518400, 279304), (124518400, 127795200, 279304), (127795200, 129761280, 914940), (129761280, 130547712, 4237466), (130547712, 130940928, 4237466), (130940928, 131072000, 4237466)]⟩
private theorem h267_hdr : checkLeafHeader p267 = true := by decide
private theorem h267_c0 : checkCells p267 (-131072000) [((-128977408), true), ((-126882816), false), ((-122693632), false), ((-114315264), false), ((-97558528), false), ((-64045056), false), (2981888, false), (3407872, false), (54132736, false), (79495168, false), (92176384, false), (98516992, false)] 98516992 = true := by decide
private theorem h267_c1 : checkCells p267 98516992 [(101687296, false), (103272448, false), (104065024, false), (104461312, true), (104857600, true), (108789760, false), (110755840, false), (111738880, false), (111861760, false), (111984640, true), (112230400, true), (112721920, true)] 112721920 = true := by decide
private theorem h267_c2 : checkCells p267 112721920 [(114360320, true), (115998720, false), (117637120, true), (118456320, true), (118661120, true), (118763520, true), (118865920, true), (118968320, true), (119070720, true), (119173120, true), (119224320, true), (119275520, true)] 119275520 = true := by decide
private theorem h267_c3 : checkCells p267 119275520 [(119357440, true), (119439360, true), (119603200, true), (119930880, true), (120258560, true), (120586240, true), (120913920, true), (121241600, true), (121569280, true), (121896960, true), (122224640, true), (122552320, true)] 122552320 = true := by decide
private theorem h267_c4 : checkCells p267 122552320 [(123207680, true), (123863040, false), (124518400, false), (125337600, false), (126156800, false), (126976000, false), (127795200, false), (128778240, false), (128901120, false), (128962560, false), (128977920, false), (128985600, false)] 128985600 = true := by decide
private theorem h267_c5 : checkCells p267 128985600 [(128989440, false), (128993280, true), (129024000, true), (129269760, true), (129761280, false), (130547712, false), (130940928, false), (131006464, false), (131039232, false), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_267 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((2981888 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3407872 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((851968 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((1277952 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((385024 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((770048 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h267_hdr h267_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h267_hdr h267_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h267_hdr h267_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h267_hdr h267_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h267_hdr h267_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h267_hdr h267_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h267_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p318 : LeafParams :=
  ⟨240123904, 1703936, 3407872, 0, 1703936, 4620288, 6160384, 355496, 528501, 54410, [(104857600, 112721920, 200633), (112721920, 119275520, 301998), (119275520, 124518400, 382829), (124518400, 127795200, 382829), (127795200, 129761280, 382829), (129761280, 130547712, 382829), (130547712, 130940928, 382829), (130940928, 131072000, 382829)]⟩
private theorem h318_hdr : checkLeafHeader p318 = true := by decide
private theorem h318_c0 : checkCells p318 (-131072000) [((-122773504), true), ((-114475008), false), ((-97878016), false), ((-64684032), false), (1703936, false), (3407872, false), (54132736, false), (79495168, false), (92176384, false), (98516992, false), (104857600, true), (105840640, false)] 105840640 = true := by decide
private theorem h318_c1 : checkCells p318 105840640 [(106332160, false), (106823680, true), (108789760, true), (112721920, true), (112926720, false), (113131520, true), (113541120, true), (114360320, true), (115998720, true), (117637120, true), (119275520, true), (121896960, true)] 121896960 = true := by decide
private theorem h318_c2 : checkCells p318 121896960 [(123207680, false), (124518400, true), (125337600, true), (126156800, true), (126976000, true), (127385600, true), (127795200, true), (128040960, true), (128286720, true), (128778240, true), (129269760, false), (129761280, false)] 129761280 = true := by decide
private theorem h318_c3 : checkCells p318 129761280 [(130547712, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_318 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((1703936 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3407872 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((1703936 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((4620288 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((6160384 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h318_hdr h318_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h318_hdr h318_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h318_hdr h318_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h318_hdr h318_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h318_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (hc3))))

private def p372 : LeafParams :=
  ⟨240123904, 3407872, 3620864, 0, 212992, 385024, 577536, 346465, 561540, 17914, [(104857600, 112721920, 152058), (112721920, 119275520, 253504), (119275520, 124518400, 371554), (124518400, 127795200, 547016), (127795200, 129761280, 856803), (129761280, 130547712, 1089231), (130547712, 130940928, 1089231), (130940928, 131072000, 1089231)]⟩
private theorem h372_hdr : checkLeafHeader p372 = true := by decide
private theorem h372_c0 : checkCells p372 (-131072000) [((-128970752), true), ((-126869504), false), ((-122667008), false), ((-114262016), false), ((-97452032), false), ((-63832064), false), (3407872, false), (3620864, false), (54239232, false), (79548416, false), (92203008, false), (98530304, false)] 98530304 = true := by decide
private theorem h372_c1 : checkCells p372 98530304 [(101693952, false), (103275776, false), (104066688, false), (104264416, false), (104462144, true), (104857600, true), (108789760, false), (110755840, false), (111738880, false), (111984640, false), (112230400, true), (112476160, true)] 112476160 = true := by decide
private theorem h372_c2 : checkCells p372 112476160 [(112721920, true), (113541120, false), (114360320, false), (115998720, false), (117637120, false), (118456320, false), (118661120, false), (118865920, true), (119275520, true), (119930880, true), (120586240, false), (121896960, false)] 121896960 = true := by decide
private theorem h372_c3 : checkCells p372 121896960 [(123207680, false), (123863040, false), (124026880, true), (124190720, true), (124518400, true), (125337600, true), (126156800, false), (126976000, false), (127180800, false), (127385600, true), (127590400, true), (127795200, false)] 127795200 = true := by decide
private theorem h372_c4 : checkCells p372 127795200 [(128286720, false), (128778240, false), (129024000, false), (129269760, true), (129392640, true), (129515520, true), (129576960, true), (129638400, true), (129699840, true), (129761280, true), (129810432, true), (129859584, false)] 129859584 = true := by decide
private theorem h372_c5 : checkCells p372 129859584 [(129957888, false), (130154496, true), (130351104, true), (130400256, true), (130449408, true), (130473984, true), (130498560, true), (130523136, true), (130547712, true), (130560000, true), (130572288, true), (130596864, true)] 130596864 = true := by decide
private theorem h372_c6 : checkCells p372 130596864 [(130621440, false), (130646016, false), (130695168, false), (130744320, false), (130842624, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_372 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3407872 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3620864 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((212992 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((385024 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((577536 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h372_hdr h372_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h372_hdr h372_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h372_hdr h372_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h372_hdr h372_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h372_hdr h372_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h372_hdr h372_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc6 := checkCells_cons_sound h372_hdr h372_c6 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h372_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (intervalNeg_trans hc5 (hc6)))))))

private def p380 : LeafParams :=
  ⟨240123904, 3407872, 3620864, 638976, 851968, 0, 385024, 347441, 559652, 0, [(104857600, 112721920, 154310), (112721920, 119275520, 243656), (119275520, 124518400, 374794), (124518400, 127795200, 404783), (127795200, 129761280, 404783), (129761280, 130547712, 4028300), (130547712, 130940928, 4028300), (130940928, 131072000, 4028300)]⟩
private theorem h380_hdr : checkLeafHeader p380 = true := by decide
private theorem h380_c0 : checkCells p380 (-131072000) [((-126869504), true), ((-122667008), false), ((-114262016), false), ((-97452032), false), ((-63832064), false), (3407872, false), (3620864, false), (54239232, false), (79548416, false), (92203008, false), (98530304, false), (101693952, false)] 101693952 = true := by decide
private theorem h380_c1 : checkCells p380 101693952 [(103275776, false), (104066688, false), (104857600, true), (108789760, false), (110755840, false), (111738880, false), (112230400, false), (112721920, true), (113541120, false), (114360320, false), (115998720, false), (117637120, true)] 117637120 = true := by decide
private theorem h380_c2 : checkCells p380 117637120 [(118456320, false), (118865920, false), (119275520, true), (120586240, true), (121896960, false), (123207680, false), (123863040, false), (124190720, false), (124518400, true), (124723200, true), (124928000, false), (125337600, false)] 125337600 = true := by decide
private theorem h380_c3 : checkCells p380 125337600 [(126156800, true), (126976000, true), (127795200, false), (128778240, false), (129269760, false), (129331200, false), (129392640, true), (129515520, false), (129761280, false), (130547712, false), (130940928, false), (131006464, false)] 131006464 = true := by decide
private theorem h380_c4 : checkCells p380 131006464 [(131072000, false)] 131072000 = true := by decide
theorem s2_leaf_380 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3407872 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3620864 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((638976 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((851968 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((385024 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h380_hdr h380_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h380_hdr h380_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h380_hdr h380_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h380_hdr h380_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h380_hdr h380_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h380_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (hc4)))))

private def p385 : LeafParams :=
  ⟨240123904, 3407872, 3620864, 638976, 851968, 385024, 770048, 348065, 556925, 28897, [(104857600, 112721920, 149350), (112721920, 119275520, 245897), (119275520, 124518400, 358853), (124518400, 127795200, 510594), (127795200, 129761280, 685396), (129761280, 130547712, 745706), (130547712, 130940928, 745706), (130940928, 131072000, 745706)]⟩
private theorem h385_hdr : checkLeafHeader p385 = true := by decide
private theorem h385_c0 : checkCells p385 (-131072000) [((-126869504), true), ((-122667008), false), ((-114262016), false), ((-97452032), false), ((-63832064), false), (3407872, false), (3620864, false), (54239232, false), (79548416, false), (92203008, false), (98530304, false), (101693952, false)] 101693952 = true := by decide
private theorem h385_c1 : checkCells p385 101693952 [(103275776, false), (104857600, true), (108789760, false), (110755840, false), (111738880, false), (112721920, true), (114360320, true), (115998720, false), (117637120, false), (118456320, false), (118865920, true), (119275520, true)] 119275520 = true := by decide
private theorem h385_c2 : checkCells p385 119275520 [(120586240, true), (121896960, false), (123207680, false), (123863040, true), (124190720, true), (124518400, true), (125337600, true), (126156800, false), (126976000, false), (127385600, true), (127795200, true), (128286720, true)] 128286720 = true := by decide
private theorem h385_c3 : checkCells p385 128286720 [(128778240, false), (129269760, true), (129515520, true), (129638400, true), (129761280, true), (129859584, true), (129957888, true), (130154496, true), (130351104, true), (130547712, true), (130646016, true), (130744320, false)] 130744320 = true := by decide
private theorem h385_c4 : checkCells p385 130744320 [(130940928, true), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_385 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3407872 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3620864 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((638976 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((851968 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((385024 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((770048 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h385_hdr h385_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h385_hdr h385_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h385_hdr h385_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h385_hdr h385_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h385_hdr h385_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h385_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (hc4)))))

private def p397 : LeafParams :=
  ⟨240123904, 3833856, 4046848, 212992, 425984, 0, 192512, 348859, 560046, 304, [(104857600, 112721920, 154696), (112721920, 119275520, 259170), (119275520, 124518400, 367295), (124518400, 127795200, 561677), (127795200, 129761280, 611309), (129761280, 130547712, 848451), (130547712, 130940928, 6389170), (130940928, 131072000, 6389170)]⟩
private theorem h397_hdr : checkLeafHeader p397 = true := by decide
private theorem h397_c0 : checkCells p397 (-131072000) [((-126856192), true), ((-122640384), false), ((-114208768), false), ((-97345536), false), ((-63619072), false), (3833856, false), (4046848, false), (54452224, false), (79654912, false), (92256256, false), (98556928, false), (101707264, false)] 101707264 = true := by decide
private theorem h397_c1 : checkCells p397 101707264 [(102494848, false), (103282432, false), (103676224, false), (104070016, false), (104463808, false), (104660704, false), (104857600, false), (108789760, false), (110755840, true), (111738880, false), (112230400, false), (112721920, true)] 112721920 = true := by decide
private theorem h397_c2 : checkCells p397 112721920 [(113541120, false), (114360320, false), (115998720, false), (116817920, false), (117637120, false), (118456320, true), (118865920, false), (119070720, false), (119275520, false), (119930880, true), (120586240, false), (121896960, false)] 121896960 = true := by decide
private theorem h397_c3 : checkCells p397 121896960 [(122552320, false), (123207680, true), (123863040, true), (124190720, false), (124354560, true), (124518400, false), (124928000, false), (125337600, false), (126156800, false), (126976000, false), (127385600, false), (127590400, false)] 127590400 = true := by decide
private theorem h397_c4 : checkCells p397 127590400 [(127692800, false), (127795200, true), (127918080, true), (128040960, false), (128286720, false), (128778240, true), (129269760, true), (129761280, true), (130154496, false), (130351104, false), (130400256, true), (130449408, false)] 130449408 = true := by decide
private theorem h397_c5 : checkCells p397 130449408 [(130547712, false), (130940928, false), (131006464, false), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_397 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3833856 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((4046848 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((212992 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((425984 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((192512 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h397_hdr h397_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h397_hdr h397_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h397_hdr h397_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h397_hdr h397_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h397_hdr h397_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h397_hdr h397_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h397_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p447 : LeafParams :=
  ⟨240123904, 4472832, 4579328, 212992, 425984, 0, 385024, 357525, 548045, 20993, [(104857600, 112721920, 178057), (112721920, 119275520, 251865), (119275520, 124518400, 375378), (124518400, 127795200, 533096), (127795200, 129761280, 787322), (129761280, 130547712, 1000759), (130547712, 130940928, 1000759), (130940928, 131072000, 1000759)]⟩
private theorem h447_hdr : checkLeafHeader p447 = true := by decide
private theorem h447_c0 : checkCells p447 (-131072000) [((-126836224), true), ((-122600448), false), ((-114128896), false), ((-97185792), false), ((-63299584), false), (4472832, false), (4579328, false), (54718464, false), (79788032, false), (92322816, false), (98590208, false), (101723904, false)] 101723904 = true := by decide
private theorem h447_c1 : checkCells p447 101723904 [(102507328, false), (102899040, true), (103290752, true), (103682464, true), (104074176, true), (104465888, false), (104857600, true), (108789760, false), (110755840, false), (111738880, false), (112721920, false), (114360320, false)] 114360320 = true := by decide
private theorem h447_c2 : checkCells p447 114360320 [(115998720, false), (117637120, true), (118456320, true), (118865920, true), (119070720, true), (119275520, true), (119930880, true), (120586240, false), (121896960, false), (123207680, true), (123863040, false), (124026880, false)] 124026880 = true := by decide
private theorem h447_c3 : checkCells p447 124026880 [(124190720, true), (124354560, true), (124518400, true), (124928000, true), (125337600, false), (126156800, false), (126976000, false), (127385600, false), (127590400, true), (127795200, true), (128286720, true), (128778240, false)] 128778240 = true := by decide
private theorem h447_c4 : checkCells p447 128778240 [(129269760, false), (129392640, true), (129515520, true), (129576960, true), (129638400, true), (129699840, true), (129761280, true), (129859584, true), (129957888, false), (130154496, true), (130351104, true), (130449408, true)] 130449408 = true := by decide
private theorem h447_c5 : checkCells p447 130449408 [(130498560, true), (130547712, true), (130572288, true), (130596864, true), (130646016, true), (130695168, true), (130719744, true), (130744320, true), (130793472, true), (130842624, true), (130891776, true), (130940928, false)] 130940928 = true := by decide
private theorem h447_c6 : checkCells p447 130940928 [(131006464, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_447 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((4472832 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((4579328 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((212992 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((425984 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((385024 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h447_hdr h447_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h447_hdr h447_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h447_hdr h447_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h447_hdr h447_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h447_hdr h447_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h447_hdr h447_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc6 := checkCells_cons_sound h447_hdr h447_c6 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h447_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (intervalNeg_trans hc5 (hc6)))))))

private def p470 : LeafParams :=
  ⟨240123904, 4792320, 4898816, 212992, 425984, 0, 385024, 357819, 548280, 20964, [(104857600, 112721920, 171171), (112721920, 119275520, 251917), (119275520, 124518400, 374600), (124518400, 127795200, 532125), (127795200, 129761280, 786072), (129761280, 130547712, 999281), (130547712, 130940928, 999281), (130940928, 131072000, 999281)]⟩
private theorem h470_hdr : checkLeafHeader p470 = true := by decide
private theorem h470_c0 : checkCells p470 (-131072000) [((-126826240), true), ((-122580480), false), ((-114088960), false), ((-97105920), false), ((-63139840), false), (4792320, false), (4898816, false), (54878208, false), (79867904, false), (92362752, false), (98610176, false), (101733888, false)] 101733888 = true := by decide
private theorem h470_c1 : checkCells p470 101733888 [(103295744, true), (104076672, false), (104467136, false), (104857600, true), (108789760, false), (110755840, false), (111738880, false), (112721920, false), (114360320, false), (115998720, false), (117637120, true), (118456320, true)] 118456320 = true := by decide
private theorem h470_c2 : checkCells p470 118456320 [(118865920, false), (119275520, true), (119930880, true), (120586240, false), (121896960, false), (123207680, true), (123863040, false), (124190720, true), (124518400, true), (124928000, true), (125337600, false), (126156800, false)] 126156800 = true := by decide
private theorem h470_c3 : checkCells p470 126156800 [(126976000, false), (127385600, false), (127590400, true), (127795200, true), (128286720, true), (128778240, false), (129269760, false), (129515520, true), (129638400, true), (129761280, true), (129859584, true), (129957888, false)] 129957888 = true := by decide
private theorem h470_c4 : checkCells p470 129957888 [(130154496, false), (130351104, true), (130449408, true), (130547712, true), (130596864, true), (130646016, true), (130695168, true), (130744320, true), (130793472, false), (130842624, false), (130940928, false), (131006464, false)] 131006464 = true := by decide
private theorem h470_c5 : checkCells p470 131006464 [(131072000, false)] 131072000 = true := by decide
theorem s2_leaf_470 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((4792320 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((4898816 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((212992 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((425984 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((385024 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h470_hdr h470_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h470_hdr h470_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h470_hdr h470_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h470_hdr h470_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h470_hdr h470_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h470_hdr h470_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h470_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p503 : LeafParams :=
  ⟨240123904, 4046848, 4259840, 0, 851968, 1540096, 2310144, 356794, 542288, 36860, [(104857600, 112721920, 149424), (112721920, 119275520, 254508), (119275520, 124518400, 389265), (124518400, 127795200, 535936), (127795200, 129761280, 535936), (129761280, 130547712, 535936), (130547712, 130940928, 535936), (130940928, 131072000, 535936)]⟩
private theorem h503_hdr : checkLeafHeader p503 = true := by decide
private theorem h503_c0 : checkCells p503 (-131072000) [((-126849536), true), ((-122627072), false), ((-114182144), false), ((-97292288), false), ((-63512576), false), (4046848, false), (4259840, false), (54558720, false), (79708160, false), (92282880, false), (98570240, false), (101713920, false)] 101713920 = true := by decide
private theorem h503_c1 : checkCells p503 101713920 [(103285760, true), (104071680, true), (104857600, true), (108789760, true), (109772800, false), (110755840, true), (111738880, true), (112721920, true), (114360320, true), (115998720, false), (116817920, false), (117637120, true)] 117637120 = true := by decide
private theorem h503_c2 : checkCells p503 117637120 [(118456320, true), (119275520, true), (120586240, true), (121896960, false), (122552320, true), (123207680, true), (123863040, true), (124190720, true), (124518400, true), (125337600, true), (126156800, false), (126976000, true)] 126976000 = true := by decide
private theorem h503_c3 : checkCells p503 126976000 [(127385600, true), (127795200, true), (128040960, true), (128286720, true), (128532480, true), (128778240, true), (128901120, true), (129024000, true), (129146880, true), (129269760, true), (129392640, true), (129515520, true)] 129515520 = true := by decide
private theorem h503_c4 : checkCells p503 129515520 [(129638400, true), (129761280, true), (129859584, true), (129957888, false), (130154496, false), (130547712, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_503 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((4046848 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((4259840 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((851968 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((1540096 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((2310144 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h503_hdr h503_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h503_hdr h503_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h503_hdr h503_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h503_hdr h503_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h503_hdr h503_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h503_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (hc4)))))

private def p511 : LeafParams :=
  ⟨240123904, 3407872, 4259840, 1703936, 2555904, 770048, 1540096, 380315, 503337, 2225, [(91750400, 104857600, 56534), (104857600, 112721920, 169245), (112721920, 119275520, 176799), (119275520, 124518400, 176799), (124518400, 127795200, 558265), (127795200, 129761280, 2737871), (129761280, 130547712, 2737871), (130547712, 130940928, 2737871), (130940928, 131072000, 2737871)]⟩
private theorem h511_hdr : checkLeafHeader p511 = true := by decide
private theorem h511_c0 : checkCells p511 (-131072000) [((-126869504), true), ((-122667008), true), ((-114262016), false), ((-97452032), false), ((-63832064), false), (3407872, false), (4259840, false), (48005120, false), (69877760, false), (91750400, false), (98304000, false), (101580800, false)] 101580800 = true := by decide
private theorem h511_c1 : checkCells p511 101580800 [(103219200, false), (104857600, true), (108789760, true), (110755840, true), (111738880, true), (112230400, true), (112721920, true), (113541120, true), (114360320, true), (115998720, true), (117637120, true), (119275520, false)] 119275520 = true := by decide
private theorem h511_c2 : checkCells p511 119275520 [(121896960, false), (124518400, true), (126156800, false), (126208000, false), (126233600, false), (126259200, true), (126361600, true), (126566400, false), (126976000, false), (127795200, false), (129761280, false), (130547712, false)] 130547712 = true := by decide
private theorem h511_c3 : checkCells p511 130547712 [(130940928, false), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_511 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3407872 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((4259840 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((1703936 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((2555904 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((770048 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((1540096 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h511_hdr h511_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h511_hdr h511_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h511_hdr h511_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h511_hdr h511_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h511_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (hc3))))

private def p528 : LeafParams :=
  ⟨240123904, 5111808, 5537792, 425984, 851968, 385024, 770048, 410032, 469426, 32134, [(91750400, 104857600, 83935), (104857600, 112721920, 280842), (112721920, 119275520, 280842), (119275520, 124518400, 405962), (124518400, 127795200, 563546), (127795200, 129761280, 735347), (129761280, 130547712, 776396), (130547712, 130940928, 776396), (130940928, 131072000, 776396)]⟩
private theorem h528_hdr : checkLeafHeader p528 = true := by decide
private theorem h528_c0 : checkCells p528 (-131072000) [((-122560512), true), ((-114049024), false), ((-97026048), false), ((-62980096), false), (5111808, false), (5537792, false), (48644096, false), (70197248, false), (80973824, false), (91750400, false), (98304000, false), (101580800, true)] 101580800 = true := by decide
private theorem h528_c1 : checkCells p528 101580800 [(103219200, false), (104038400, false), (104857600, true), (108789760, false), (112721920, false), (115998720, false), (117637120, false), (118456320, false), (119275520, true), (120586240, true), (121896960, false), (123207680, false)] 123207680 = true := by decide
private theorem h528_c2 : checkCells p528 123207680 [(123863040, true), (124518400, true), (125337600, false), (126156800, false), (126976000, false), (127385600, false), (127795200, true), (128286720, true), (128778240, false), (129269760, false), (129515520, false), (129761280, true)] 129761280 = true := by decide
private theorem h528_c3 : checkCells p528 129761280 [(129957888, true), (130154496, false), (130351104, false), (130547712, false), (130744320, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_528 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((5111808 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((5537792 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((425984 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((851968 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((385024 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((770048 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h528_hdr h528_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h528_hdr h528_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h528_hdr h528_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h528_hdr h528_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h528_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (hc3))))

private def p559 : LeafParams :=
  ⟨240123904, 3407872, 5111808, 5111808, 6815744, 3080192, 6160384, 393821, 459496, 91667, [(91750400, 104857600, 68068), (104857600, 112721920, 190749), (112721920, 119275520, 242731), (119275520, 124518400, 273650), (124518400, 127795200, 273650), (127795200, 129761280, 273650), (129761280, 130547712, 273650), (130547712, 130940928, 273650), (130940928, 131072000, 273650)]⟩
private theorem h559_hdr : checkLeafHeader p559 = true := by decide
private theorem h559_c0 : checkCells p559 (-131072000) [((-114262016), true), ((-97452032), false), ((-63832064), false), (3407872, false), (5111808, false), (48431104, false), (70090752, false), (91750400, false), (98304000, false), (104857600, true), (106823680, true), (108789760, true)] 108789760 = true := by decide
private theorem h559_c1 : checkCells p559 108789760 [(112721920, true), (115998720, true), (119275520, true), (121896960, true), (124518400, true), (126156800, true), (127795200, true), (129761280, true), (130547712, true), (130940928, false), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_559 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3407872 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((5111808 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((5111808 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((6815744 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((3080192 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((6160384 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h559_hdr h559_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h559_hdr h559_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h559_hdr hbR (intervalNeg_trans hc0 (hc1))

private def p603 : LeafParams :=
  ⟨240123904, 20447232, 27262976, 6815744, 13631488, 0, 6160384, 373191, 499456, 127353, []⟩
private theorem h603_hdr : checkLeafHeader p603 = true := by decide
private theorem h603_c0 : checkCells p603 (-131072000) [((-93192192), true), ((-55312384), true), ((-17432576), false), (20447232, false), (27262976, false), (79167488, false), (105119744, false), (118095872, false), (124583936, true), (127827968, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_603 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((20447232 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((27262976 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((6815744 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((13631488 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((6160384 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h603_hdr h603_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h603_hdr hbR (hc0)

private def p618 : LeafParams :=
  ⟨240123904, 40894464, 47710208, 61341696, 68157440, 0, 6160384, 287642, 712358, 0, []⟩
private theorem h618_hdr : checkLeafHeader p618 = true := by decide
private theorem h618_c0 : checkCells p618 (-131072000) [((-45088768), false), (40894464, false), (47710208, false), (89391104, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_618 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((40894464 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((47710208 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((61341696 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((68157440 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((6160384 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h618_hdr h618_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h618_hdr hbR (hc0)

end Erdos1038.Stage2Cert11
