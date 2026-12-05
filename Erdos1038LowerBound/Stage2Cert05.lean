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
# Stage 2 Pure-Kernel Leaf Certificates — Shard 05

Verifies 27 Stage-2 leaves (1401 adaptive `t`-cells) using pure-kernel `by decide`.
-/

@[expose] public section

open scoped Real
open Polynomial Erdos1038.Canonical Erdos1038.CellEval

namespace Erdos1038.Stage2Cert05

private def p81 : LeafParams :=
  ⟨240123904, 1703936, 2129920, 0, 425984, 770048, 1155072, 280239, 647788, 22919, [(112721920, 119275520, 165369), (119275520, 124518400, 300223), (124518400, 127795200, 481062), (127795200, 129761280, 670008), (129761280, 130547712, 670008), (130547712, 130940928, 670008), (130940928, 131072000, 670008)]⟩
private theorem h81_hdr : checkLeafHeader p81 = true := by decide
private theorem h81_c0 : checkCells p81 (-131072000) [((-130034688), true), ((-128997376), false), ((-126922752), false), ((-122773504), false), ((-114475008), false), ((-97878016), false), ((-64684032), false), (1703936, false), (2129920, false), (57425920, false), (85073920, false), (98897920, false)] 98897920 = true := by decide
private theorem h81_c1 : checkCells p81 98897920 [(105809920, false), (109265920, false), (110993920, false), (111425920, false), (111641920, true), (111857920, true), (112073920, true), (112289920, true), (112721920, true), (115998720, false), (117637120, false), (118046720, false)] 118046720 = true := by decide
private theorem h81_c2 : checkCells p81 118046720 [(118097920, false), (118149120, true), (118251520, true), (118456320, true), (118865920, true), (119275520, true), (120586240, true), (121896960, false), (123207680, false), (123289600, false), (123330560, false), (123371520, true)] 123371520 = true := by decide
private theorem h81_c3 : checkCells p81 123371520 [(123535360, true), (123863040, true), (124190720, true), (124518400, true), (125337600, false), (126156800, false), (126566400, false), (126771200, true), (126873600, true), (126976000, true), (127027200, true), (127078400, true)] 127078400 = true := by decide
private theorem h81_c4 : checkCells p81 127078400 [(127129600, true), (127180800, true), (127232000, true), (127283200, true), (127385600, true), (127488000, true), (127590400, true), (127795200, true), (128040960, true), (128286720, false), (128778240, false), (129269760, true)] 129269760 = true := by decide
private theorem h81_c5 : checkCells p81 129269760 [(129515520, true), (129638400, true), (129699840, true), (129761280, true), (129785856, true), (129810432, true), (129859584, true), (129884160, true), (129908736, true), (129933312, true), (129945600, true), (129957888, true)] 129957888 = true := by decide
private theorem h81_c6 : checkCells p81 129957888 [(129970176, true), (129982464, true), (129994752, true), (130000896, true), (130007040, true), (130013184, true), (130019328, true), (130025472, true), (130031616, true), (130037760, true), (130043904, true), (130050048, true)] 130050048 = true := by decide
private theorem h81_c7 : checkCells p81 130050048 [(130056192, true), (130062336, true), (130068480, true), (130074624, true), (130080768, true), (130086912, true), (130093056, true), (130105344, true), (130117632, true), (130129920, true), (130142208, true), (130154496, true)] 130154496 = true := by decide
private theorem h81_c8 : checkCells p81 130154496 [(130166784, true), (130179072, true), (130203648, true), (130228224, true), (130252800, true), (130277376, true), (130301952, true), (130351104, false), (130449408, false), (130547712, false), (130744320, false), (130940928, false)] 130940928 = true := by decide
private theorem h81_c9 : checkCells p81 130940928 [(131072000, false)] 131072000 = true := by decide
theorem s2_leaf_81 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((1703936 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((2129920 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((425984 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((770048 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((1155072 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h81_hdr h81_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h81_hdr h81_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h81_hdr h81_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h81_hdr h81_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h81_hdr h81_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h81_hdr h81_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc6 := checkCells_cons_sound h81_hdr h81_c6 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc7 := checkCells_cons_sound h81_hdr h81_c7 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc8 := checkCells_cons_sound h81_hdr h81_c8 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc9 := checkCells_cons_sound h81_hdr h81_c9 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h81_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (intervalNeg_trans hc5 (intervalNeg_trans hc6 (intervalNeg_trans hc7 (intervalNeg_trans hc8 (hc9))))))))))

private def p112 : LeafParams :=
  ⟨240123904, 2928640, 2981888, 0, 106496, 0, 96256, 281579, 651896, 10965, [(112721920, 119275520, 168375), (119275520, 124518400, 309546), (124518400, 127795200, 463320), (127795200, 129761280, 737436), (129761280, 130547712, 1126396), (130547712, 130940928, 1338886), (130940928, 131072000, 1338886)]⟩
private theorem h112_hdr : checkLeafHeader p112 = true := by decide
private theorem h112_c0 : checkCells p112 (-131072000) [((-128978240), true), ((-126884480), false), ((-122696960), false), ((-114321920), false), ((-97571840), false), ((-64071680), false), (2928640, false), (2981888, false), (57851904, false), (85286912, false), (99004416, false), (105863168, false)] 105863168 = true := by decide
private theorem h112_c1 : checkCells p112 105863168 [(109292544, false), (111007232, false), (111435904, false), (111864576, true), (112293248, true), (112507584, false), (112721920, false), (115998720, false), (116817920, false), (117637120, true), (118046720, true), (118456320, true)] 118456320 = true := by decide
private theorem h112_c2 : checkCells p112 118456320 [(118865920, true), (119070720, false), (119275520, false), (120586240, true), (121896960, false), (122552320, false), (123207680, true), (123535360, true), (123699200, true), (123863040, true), (124026880, true), (124190720, true)] 124190720 = true := by decide
private theorem h112_c3 : checkCells p112 124190720 [(124354560, true), (124518400, true), (124928000, true), (125337600, false), (126156800, false), (126566400, false), (126976000, true), (127180800, true), (127385600, true), (127590400, true), (127692800, false), (127795200, false)] 127795200 = true := by decide
private theorem h112_c4 : checkCells p112 127795200 [(128040960, false), (128286720, false), (128778240, false), (129269760, false), (129515520, false), (129638400, false), (129669120, true), (129699840, true), (129761280, true), (129859584, false), (129957888, false), (130154496, false)] 130154496 = true := by decide
private theorem h112_c5 : checkCells p112 130154496 [(130351104, false), (130449408, false), (130498560, true), (130523136, true), (130547712, true), (130572288, true), (130596864, false), (130646016, false), (130695168, false), (130744320, false), (130793472, false), (130842624, false)] 130842624 = true := by decide
private theorem h112_c6 : checkCells p112 130842624 [(130891776, false), (130940928, false), (131006464, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_112 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((2928640 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((2981888 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((106496 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((96256 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h112_hdr h112_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h112_hdr h112_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h112_hdr h112_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h112_hdr h112_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h112_hdr h112_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h112_hdr h112_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc6 := checkCells_cons_sound h112_hdr h112_c6 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h112_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (intervalNeg_trans hc5 (hc6)))))))

private def p127 : LeafParams :=
  ⟨240123904, 2555904, 2768896, 0, 212992, 481280, 577536, 281841, 649174, 16003, [(112721920, 119275520, 167964), (119275520, 124518400, 298522), (124518400, 127795200, 467453), (127795200, 129761280, 753829), (129761280, 130547712, 964860), (130547712, 130940928, 964860), (130940928, 131072000, 964860)]⟩
private theorem h127_hdr : checkLeafHeader p127 = true := by decide
private theorem h127_c0 : checkCells p127 (-131072000) [((-126896128), true), ((-122720256), false), ((-114368512), false), ((-97665024), false), ((-64258048), false), (2555904, false), (2768896, false), (57745408, false), (85233664, false), (98977792, false), (105849856, false), (109285888, false)] 109285888 = true := by decide
private theorem h127_c1 : checkCells p127 109285888 [(111003904, false), (112721920, true), (115998720, false), (117637120, false), (118456320, false), (118865920, true), (119275520, true), (120586240, false), (121896960, false), (123207680, false), (123863040, false), (124190720, true)] 124190720 = true := by decide
private theorem h127_c2 : checkCells p127 124190720 [(124518400, false), (125337600, false), (126156800, false), (126976000, false), (127180800, false), (127385600, true), (127590400, false), (127795200, false), (128286720, false), (128778240, false), (129269760, true), (129515520, true)] 129515520 = true := by decide
private theorem h127_c3 : checkCells p127 129515520 [(129638400, true), (129761280, true), (129859584, true), (129957888, false), (130154496, false), (130351104, false), (130449408, false), (130498560, false), (130547712, false), (130596864, false), (130646016, false), (130744320, false)] 130744320 = true := by decide
private theorem h127_c4 : checkCells p127 130744320 [(130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_127 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((2555904 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((2768896 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((212992 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((481280 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((577536 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h127_hdr h127_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h127_hdr h127_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h127_hdr h127_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h127_hdr h127_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h127_hdr h127_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h127_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (hc4)))))

private def p144 : LeafParams :=
  ⟨240123904, 3048448, 3061760, 0, 106496, 48128, 96256, 343460, 566668, 12315, [(104857600, 112721920, 155764), (112721920, 119275520, 256569), (119275520, 124518400, 386062), (124518400, 127795200, 544534), (127795200, 129761280, 842832), (129761280, 130547712, 1274303), (130547712, 130940928, 1509637), (130940928, 131072000, 1509637)]⟩
private theorem h144_hdr : checkLeafHeader p144 = true := by decide
private theorem h144_c0 : checkCells p144 (-131072000) [((-126880736), false), ((-122689472), false), ((-114306944), false), ((-97541888), false), ((-64011776), false), (3048448, false), (3061760, false), (53959680, false), (79408640, false), (92133120, false), (98495360, false), (101676480, false)] 101676480 = true := by decide
private theorem h144_c1 : checkCells p144 101676480 [(103267040, false), (104062320, true), (104459960, false), (104857600, false), (108789760, false), (110755840, true), (111738880, true), (112230400, false), (112721920, true), (113541120, false), (114360320, false), (115998720, false)] 115998720 = true := by decide
private theorem h144_c2 : checkCells p144 115998720 [(116817920, false), (117637120, false), (118456320, true), (118865920, false), (119275520, true), (119930880, false), (120586240, false), (121896960, false), (122552320, false), (123207680, false), (123535360, false), (123863040, false)] 123863040 = true := by decide
private theorem h144_c3 : checkCells p144 123863040 [(124190720, true), (124354560, false), (124518400, false), (124928000, false), (125337600, false), (126156800, false), (126566400, false), (126976000, false), (127385600, true), (127590400, false), (127692800, false), (127795200, false)] 127795200 = true := by decide
private theorem h144_c4 : checkCells p144 127795200 [(128040960, false), (128286720, false), (128778240, false), (129269760, false), (129515520, false), (129638400, false), (129699840, false), (129761280, false), (129957888, false), (130154496, false), (130351104, false), (130449408, false)] 130449408 = true := by decide
private theorem h144_c5 : checkCells p144 130449408 [(130498560, false), (130547712, true), (130596864, true), (130646016, false), (130744320, false), (130842624, false), (130940928, false), (131006464, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_144 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3048448 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3061760 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((106496 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((48128 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((96256 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h144_hdr h144_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h144_hdr h144_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h144_hdr h144_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h144_hdr h144_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h144_hdr h144_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h144_hdr h144_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h144_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p150 : LeafParams :=
  ⟨240123904, 2981888, 3088384, 106496, 212992, 0, 96256, 343017, 567074, 149, [(104857600, 112721920, 155067), (112721920, 119275520, 256260), (119275520, 124518400, 384499), (124518400, 127795200, 543633), (127795200, 129761280, 816348), (129761280, 130547712, 816348), (130547712, 130940928, 2687548), (130940928, 131072000, 13466323)]⟩
private theorem h150_hdr : checkLeafHeader p150 = true := by decide
private theorem h150_c0 : checkCells p150 (-131072000) [((-126882816), true), ((-122693632), false), ((-114315264), false), ((-97558528), false), ((-64045056), false), (2981888, false), (3088384, false), (53972992, false), (79415296, false), (92136448, false), (98497024, false), (101677312, false)] 101677312 = true := by decide
private theorem h150_c1 : checkCells p150 101677312 [(103267456, false), (104062528, false), (104460064, false), (104857600, false), (108789760, false), (110755840, true), (111738880, true), (112230400, false), (112721920, false), (113541120, false), (114360320, false), (115998720, false)] 115998720 = true := by decide
private theorem h150_c2 : checkCells p150 115998720 [(116817920, false), (117637120, false), (118456320, false), (118865920, false), (119275520, false), (119930880, false), (120586240, false), (121896960, false), (122552320, false), (123207680, false), (123535360, false), (123863040, false)] 123863040 = true := by decide
private theorem h150_c3 : checkCells p150 123863040 [(124190720, false), (124354560, false), (124518400, false), (124928000, false), (125337600, false), (126156800, false), (126566400, false), (126976000, false), (127385600, true), (127590400, false), (127692800, false), (127795200, false)] 127795200 = true := by decide
private theorem h150_c4 : checkCells p150 127795200 [(128040960, false), (128286720, false), (128778240, false), (129269760, false), (129515520, false), (129638400, false), (129699840, false), (129761280, false), (129810432, false), (129859584, false), (129957888, false), (130154496, false)] 130154496 = true := by decide
private theorem h150_c5 : checkCells p150 130154496 [(130351104, false), (130449408, false), (130547712, false), (130744320, false), (130842624, false), (130867200, true), (130891776, false), (130940928, false), (131006464, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_150 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((2981888 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3088384 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((106496 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((212992 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((96256 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h150_hdr h150_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h150_hdr h150_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h150_hdr h150_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h150_hdr h150_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h150_hdr h150_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h150_hdr h150_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h150_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p177 : LeafParams :=
  ⟨240123904, 2981888, 3088384, 106496, 212992, 192512, 385024, 343857, 564916, 14930, [(104857600, 112721920, 153860), (112721920, 119275520, 253022), (119275520, 124518400, 377939), (124518400, 127795200, 535887), (127795200, 129761280, 844034), (129761280, 130547712, 1236532), (130547712, 130940928, 1455015), (130940928, 131072000, 1455015)]⟩
private theorem h177_hdr : checkLeafHeader p177 = true := by decide
private theorem h177_c0 : checkCells p177 (-131072000) [((-126882816), true), ((-122693632), false), ((-114315264), false), ((-97558528), false), ((-64045056), false), (2981888, false), (3088384, false), (53972992, false), (79415296, false), (92136448, false), (98497024, false), (101677312, false)] 101677312 = true := by decide
private theorem h177_c1 : checkCells p177 101677312 [(103267456, false), (104062528, false), (104460064, false), (104857600, true), (108789760, false), (110755840, true), (111738880, false), (112230400, false), (112476160, true), (112721920, true), (113541120, false), (114360320, false)] 114360320 = true := by decide
private theorem h177_c2 : checkCells p177 114360320 [(115998720, false), (117637120, true), (118456320, false), (118865920, false), (119070720, true), (119275520, false), (119930880, false), (120586240, false), (121896960, false), (123207680, false), (123863040, false), (124026880, false)] 124026880 = true := by decide
private theorem h177_c3 : checkCells p177 124026880 [(124190720, true), (124354560, true), (124518400, false), (124928000, false), (125337600, false), (126156800, false), (126976000, false), (127385600, false), (127590400, true), (127795200, false), (128286720, false), (128778240, false)] 128778240 = true := by decide
private theorem h177_c4 : checkCells p177 128778240 [(129269760, false), (129515520, true), (129638400, true), (129761280, true), (129957888, false), (130154496, false), (130351104, true), (130449408, true), (130498560, true), (130523136, true), (130547712, true), (130572288, true)] 130572288 = true := by decide
private theorem h177_c5 : checkCells p177 130572288 [(130596864, false), (130646016, false), (130744320, true), (130793472, true), (130842624, true), (130867200, false), (130891776, false), (130916352, false), (130940928, false), (130973696, false), (131006464, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_177 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((2981888 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3088384 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((106496 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((212992 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((192512 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((385024 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h177_hdr h177_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h177_hdr h177_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h177_hdr h177_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h177_hdr h177_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h177_hdr h177_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h177_hdr h177_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h177_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p184 : LeafParams :=
  ⟨240123904, 3261440, 3274752, 0, 106496, 0, 48128, 344104, 566515, 50, [(104857600, 112721920, 155624), (112721920, 119275520, 258943), (119275520, 124518400, 386005), (124518400, 127795200, 565911), (127795200, 129761280, 822685), (129761280, 130547712, 1329328), (130547712, 130940928, 1499670), (130940928, 131072000, 12643714)]⟩
private theorem h184_hdr : checkLeafHeader p184 = true := by decide
private theorem h184_c0 : checkCells p184 (-131072000) [((-126874080), false), ((-122676160), false), ((-114280320), false), ((-97488640), false), ((-63905280), false), (3261440, false), (3274752, false), (54066176, false), (79461888, false), (92159744, false), (98508672, false), (101683136, false)] 101683136 = true := by decide
private theorem h184_c1 : checkCells p184 101683136 [(103270368, false), (104063984, false), (104460792, false), (104857600, false), (108789760, false), (110755840, false), (111738880, false), (112230400, false), (112721920, false), (114360320, false), (115998720, false), (116817920, false)] 116817920 = true := by decide
private theorem h184_c2 : checkCells p184 116817920 [(117637120, false), (118456320, false), (118865920, false), (119275520, false), (119930880, false), (120586240, false), (121896960, false), (122552320, false), (123207680, false), (123863040, false), (124190720, false), (124518400, false)] 124518400 = true := by decide
private theorem h184_c3 : checkCells p184 124518400 [(124928000, false), (125337600, false), (126156800, false), (126566400, false), (126976000, false), (127385600, false), (127590400, false), (127795200, true), (128040960, false), (128286720, false), (128778240, false), (129024000, false)] 129024000 = true := by decide
private theorem h184_c4 : checkCells p184 129024000 [(129269760, false), (129392640, false), (129515520, false), (129638400, false), (129699840, false), (129761280, false), (129957888, false), (130154496, false), (130351104, false), (130547712, false), (130744320, false), (130842624, false)] 130842624 = true := by decide
private theorem h184_c5 : checkCells p184 130842624 [(130891776, false), (130916352, false), (130940928, false), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_184 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3261440 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3274752 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((106496 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((48128 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h184_hdr h184_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h184_hdr h184_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h184_hdr h184_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h184_hdr h184_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h184_hdr h184_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h184_hdr h184_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h184_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p200 : LeafParams :=
  ⟨240123904, 3354624, 3367936, 0, 106496, 48128, 96256, 344753, 565466, 12313, [(104857600, 112721920, 154909), (112721920, 119275520, 255848), (119275520, 124518400, 386506), (124518400, 127795200, 544042), (127795200, 129761280, 842562), (129761280, 130547712, 1274014), (130547712, 130940928, 1509334), (130940928, 131072000, 1509334)]⟩
private theorem h200_hdr : checkLeafHeader p200 = true := by decide
private theorem h200_c0 : checkCells p200 (-131072000) [((-126871168), false), ((-122670336), false), ((-114268672), false), ((-97465344), false), ((-63858688), false), (3354624, false), (3367936, false), (54112768, false), (79485184, false), (92171392, false), (98514496, false), (101686048, false)] 101686048 = true := by decide
private theorem h200_c1 : checkCells p200 101686048 [(103271824, false), (104064712, false), (104461156, false), (104857600, false), (108789760, false), (110755840, true), (111738880, false), (112230400, false), (112721920, false), (113541120, false), (114360320, false), (115998720, false)] 115998720 = true := by decide
private theorem h200_c2 : checkCells p200 115998720 [(116817920, false), (117637120, false), (118456320, false), (118865920, false), (119275520, false), (119930880, false), (120586240, false), (121896960, false), (122552320, false), (123207680, false), (123863040, true), (124190720, false)] 124190720 = true := by decide
private theorem h200_c3 : checkCells p200 124190720 [(124354560, false), (124518400, false), (124928000, false), (125337600, false), (126156800, false), (126566400, false), (126976000, false), (127385600, false), (127590400, false), (127795200, true), (128286720, true), (128778240, false)] 128778240 = true := by decide
private theorem h200_c4 : checkCells p200 128778240 [(129269760, false), (129515520, false), (129638400, false), (129761280, true), (129957888, false), (130154496, false), (130351104, false), (130449408, false), (130498560, false), (130547712, true), (130596864, false), (130646016, false)] 130646016 = true := by decide
private theorem h200_c5 : checkCells p200 130646016 [(130744320, false), (130842624, false), (130940928, false), (131006464, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_200 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3354624 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3367936 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((106496 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((48128 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((96256 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h200_hdr h200_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h200_hdr h200_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h200_hdr h200_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h200_hdr h200_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h200_hdr h200_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h200_hdr h200_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h200_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p201 : LeafParams :=
  ⟨240123904, 3367936, 3381248, 0, 106496, 0, 48128, 344562, 566084, 50, [(104857600, 112721920, 155381), (112721920, 119275520, 258480), (119275520, 124518400, 386607), (124518400, 127795200, 565553), (127795200, 129761280, 822529), (129761280, 130547712, 1329206), (130547712, 130940928, 1499539), (130940928, 131072000, 12642532)]⟩
private theorem h201_hdr : checkLeafHeader p201 = true := by decide
private theorem h201_c0 : checkCells p201 (-131072000) [((-126870752), false), ((-122669504), false), ((-114267008), false), ((-97462016), false), ((-63852032), false), (3367936, false), (3381248, false), (54119424, false), (79488512, false), (92173056, false), (98515328, false), (101686464, false)] 101686464 = true := by decide
private theorem h201_c1 : checkCells p201 101686464 [(103272032, false), (104857600, true), (108789760, false), (110755840, false), (111738880, false), (112230400, false), (112721920, false), (114360320, false), (115998720, false), (116817920, false), (117637120, false), (118456320, false)] 118456320 = true := by decide
private theorem h201_c2 : checkCells p201 118456320 [(118865920, false), (119275520, false), (119930880, false), (120586240, false), (121896960, false), (122552320, false), (123207680, false), (123863040, false), (124190720, false), (124518400, false), (124928000, false), (125337600, false)] 125337600 = true := by decide
private theorem h201_c3 : checkCells p201 125337600 [(126156800, false), (126566400, false), (126976000, false), (127385600, false), (127590400, false), (127795200, false), (128040960, false), (128286720, false), (128778240, false), (129024000, false), (129269760, false), (129392640, false)] 129392640 = true := by decide
private theorem h201_c4 : checkCells p201 129392640 [(129515520, false), (129638400, false), (129699840, false), (129761280, false), (129957888, false), (130154496, false), (130351104, false), (130547712, false), (130744320, false), (130842624, false), (130891776, false), (130916352, false)] 130916352 = true := by decide
private theorem h201_c5 : checkCells p201 130916352 [(130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_201 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3367936 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3381248 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((106496 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((48128 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h201_hdr h201_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h201_hdr h201_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h201_hdr h201_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h201_hdr h201_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h201_hdr h201_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h201_hdr h201_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h201_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p220 : LeafParams :=
  ⟨240123904, 3194880, 3407872, 212992, 425984, 0, 192512, 344322, 565128, 299, [(104857600, 112721920, 151653), (112721920, 119275520, 257215), (119275520, 124518400, 365413), (124518400, 127795200, 559520), (127795200, 129761280, 608918), (129761280, 130547712, 845543), (130547712, 130940928, 6369842), (130940928, 131072000, 6369842)]⟩
private theorem h220_hdr : checkLeafHeader p220 = true := by decide
private theorem h220_c0 : checkCells p220 (-131072000) [((-126876160), true), ((-122680320), false), ((-114288640), false), ((-97505280), false), ((-63938560), false), (3194880, false), (3407872, false), (54132736, false), (79495168, false), (92176384, false), (98516992, false), (101687296, false)] 101687296 = true := by decide
private theorem h220_c1 : checkCells p220 101687296 [(103272448, false), (104065024, false), (104461312, false), (104857600, true), (108789760, false), (109772800, false), (110755840, true), (111247360, true), (111738880, true), (112230400, true), (112476160, false), (112721920, false)] 112721920 = true := by decide
private theorem h220_c2 : checkCells p220 112721920 [(113541120, false), (114360320, false), (115998720, false), (116817920, false), (117637120, true), (118046720, true), (118456320, true), (118865920, true), (119070720, false), (119275520, true), (119603200, false), (119930880, false)] 119930880 = true := by decide
private theorem h220_c3 : checkCells p220 119930880 [(120586240, false), (121896960, false), (122552320, true), (122880000, true), (123043840, true), (123207680, true), (123289600, true), (123371520, true), (123453440, true), (123535360, true), (123699200, true), (123863040, true)] 123863040 = true := by decide
private theorem h220_c4 : checkCells p220 123863040 [(124190720, true), (124272640, false), (124354560, true), (124518400, true), (124928000, false), (125337600, false), (126156800, false), (126976000, false), (127385600, false), (127590400, false), (127692800, true), (127744000, true)] 127744000 = true := by decide
private theorem h220_c5 : checkCells p220 127744000 [(127795200, true), (127856640, true), (127918080, true), (128040960, true), (128286720, true), (128532480, true), (128778240, true), (129024000, false), (129269760, false), (129515520, false), (129761280, false), (130154496, false)] 130154496 = true := by decide
private theorem h220_c6 : checkCells p220 130154496 [(130351104, false), (130354176, false), (130357248, true), (130363392, true), (130375680, false), (130400256, false), (130449408, false), (130547712, false), (130940928, false), (131006464, false), (131039232, false), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_220 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3194880 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3407872 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((212992 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((425984 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((192512 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h220_hdr h220_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h220_hdr h220_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h220_hdr h220_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h220_hdr h220_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h220_hdr h220_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h220_hdr h220_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc6 := checkCells_cons_sound h220_hdr h220_c6 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h220_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (intervalNeg_trans hc5 (hc6)))))))

private def p237 : LeafParams :=
  ⟨240123904, 2555904, 2981888, 638976, 851968, 0, 385024, 342886, 564401, 0, [(104857600, 112721920, 153890), (112721920, 119275520, 243063), (119275520, 124518400, 373991), (124518400, 127795200, 403951), (127795200, 129761280, 403951), (129761280, 130547712, 4020951), (130547712, 130940928, 4020951), (130940928, 131072000, 4020951)]⟩
private theorem h237_hdr : checkLeafHeader p237 = true := by decide
private theorem h237_c0 : checkCells p237 (-131072000) [((-128984064), true), ((-126896128), false), ((-122720256), false), ((-114368512), false), ((-97665024), false), ((-64258048), false), (2555904, false), (2981888, false), (53919744, false), (79388672, false), (92123136, false), (98490368, false)] 98490368 = true := by decide
private theorem h237_c1 : checkCells p237 98490368 [(101673984, false), (103265792, false), (104061696, false), (104459648, false), (104658624, true), (104857600, true), (108789760, true), (110755840, true), (111738880, true), (112230400, true), (112476160, true), (112721920, true)] 112721920 = true := by decide
private theorem h237_c2 : checkCells p237 112721920 [(113541120, true), (114360320, false), (115998720, false), (116817920, false), (117637120, true), (118456320, true), (118865920, false), (119070720, true), (119275520, true), (119930880, true), (120586240, false), (121896960, false)] 121896960 = true := by decide
private theorem h237_c3 : checkCells p237 121896960 [(123207680, true), (123863040, true), (124026880, true), (124190720, true), (124354560, true), (124436480, true), (124477440, true), (124518400, true), (124569600, true), (124620800, true), (124723200, true), (124928000, true)] 124928000 = true := by decide
private theorem h237_c4 : checkCells p237 124928000 [(125132800, true), (125337600, true), (125542400, true), (125747200, true), (126156800, true), (126566400, true), (126976000, false), (127795200, false), (128778240, false), (129269760, false), (129331200, false), (129361920, false)] 129361920 = true := by decide
private theorem h237_c5 : checkCells p237 129361920 [(129392640, false), (129515520, false), (129761280, false), (130547712, false), (130940928, false), (131006464, false), (131039232, false), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_237 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((2555904 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((2981888 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((638976 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((851968 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((385024 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h237_hdr h237_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h237_hdr h237_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h237_hdr h237_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h237_hdr h237_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h237_hdr h237_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc5 := checkCells_cons_sound h237_hdr h237_c5 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h237_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (intervalNeg_trans hc4 (hc5))))))

private def p259 : LeafParams :=
  ⟨240123904, 2555904, 2981888, 638976, 851968, 770048, 1155072, 344142, 559766, 29215, [(104857600, 112721920, 149114), (112721920, 119275520, 244799), (119275520, 124518400, 359321), (124518400, 127795200, 527229), (127795200, 129761280, 725478), (129761280, 130547712, 725478), (130547712, 130940928, 725478), (130940928, 131072000, 725478)]⟩
private theorem h259_hdr : checkLeafHeader p259 = true := by decide
private theorem h259_c0 : checkCells p259 (-131072000) [((-126896128), true), ((-122720256), false), ((-114368512), false), ((-97665024), false), ((-64258048), false), (2555904, false), (2981888, false), (53919744, false), (79388672, false), (92123136, false), (98490368, false), (101673984, false)] 101673984 = true := by decide
private theorem h259_c1 : checkCells p259 101673984 [(103265792, false), (104857600, true), (108789760, false), (110755840, false), (111738880, true), (112721920, true), (114360320, true), (115998720, false), (117637120, false), (118456320, true), (119275520, true), (120586240, false)] 120586240 = true := by decide
private theorem h259_c2 : checkCells p259 120586240 [(121896960, false), (123207680, false), (123863040, true), (124518400, true), (125337600, false), (126156800, false), (126976000, true), (127385600, true), (127795200, true), (128286720, false), (128778240, false), (129269760, false)] 129269760 = true := by decide
private theorem h259_c3 : checkCells p259 129269760 [(129515520, false), (129761280, true), (129957888, true), (130154496, true), (130351104, true), (130547712, true), (130646016, true), (130744320, false), (130940928, true), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_259 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((2555904 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((2981888 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((638976 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((851968 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((770048 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((1155072 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h259_hdr h259_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h259_hdr h259_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h259_hdr h259_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h259_hdr h259_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h259_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (hc3))))

private def p301 : LeafParams :=
  ⟨240123904, 1703936, 2555904, 1703936, 2555904, 1540096, 2310144, 346013, 547888, 51585, [(104857600, 112721920, 143220), (112721920, 119275520, 236040), (119275520, 124518400, 333091), (124518400, 127795200, 415898), (127795200, 129761280, 415898), (129761280, 130547712, 415898), (130547712, 130940928, 415898), (130940928, 131072000, 415898)]⟩
private theorem h301_hdr : checkLeafHeader p301 = true := by decide
private theorem h301_c0 : checkCells p301 (-131072000) [((-126922752), true), ((-122773504), false), ((-114475008), false), ((-97878016), false), ((-64684032), false), (1703936, false), (2555904, false), (53706752, false), (79282176, false), (92069888, false), (98463744, false), (101660672, false)] 101660672 = true := by decide
private theorem h301_c1 : checkCells p301 101660672 [(103259136, true), (104058368, true), (104857600, true), (108789760, true), (109772800, false), (110755840, true), (111738880, true), (112721920, true), (114360320, true), (115998720, false), (116817920, false), (117637120, true)] 117637120 = true := by decide
private theorem h301_c2 : checkCells p301 117637120 [(118456320, true), (119275520, true), (120586240, true), (121896960, false), (122552320, true), (123207680, true), (123863040, true), (124190720, true), (124518400, true), (124928000, true), (125337600, true), (126156800, true)] 126156800 = true := by decide
private theorem h301_c3 : checkCells p301 126156800 [(126976000, true), (127385600, true), (127795200, true), (128040960, true), (128286720, true), (128532480, true), (128778240, true), (129024000, true), (129269760, true), (129515520, true), (129638400, true), (129761280, true)] 129761280 = true := by decide
private theorem h301_c4 : checkCells p301 129761280 [(129859584, true), (129957888, true), (130154496, true), (130351104, true), (130547712, true), (130744320, true), (130940928, true), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_301 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((1703936 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((2555904 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((1703936 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((2555904 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((1540096 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((2310144 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h301_hdr h301_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h301_hdr h301_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h301_hdr h301_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h301_hdr h301_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h301_hdr h301_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h301_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (hc4)))))

private def p308 : LeafParams :=
  ⟨240123904, 851968, 1703936, 0, 851968, 3080192, 4620288, 287853, 627646, 39387, [(112721920, 119275520, 218053), (119275520, 124518400, 340084), (124518400, 127795200, 412153), (127795200, 129761280, 412153), (129761280, 130547712, 412153), (130547712, 130940928, 412153), (130940928, 131072000, 412153)]⟩
private theorem h308_hdr : checkLeafHeader p308 = true := by decide
private theorem h308_c0 : checkCells p308 (-131072000) [((-122826752), true), ((-114581504), false), ((-98091008), false), ((-65110016), false), (851968, false), (1703936, false), (57212928, false), (84967424, false), (98844672, false), (105783296, false), (109252608, true), (110987264, true)] 110987264 = true := by decide
private theorem h308_c1 : checkCells p308 110987264 [(111854592, true), (112721920, true), (114360320, false), (115179520, true), (115998720, true), (117637120, true), (119275520, true), (119603200, false), (119930880, true), (120586240, true), (121896960, true), (123207680, true)] 123207680 = true := by decide
private theorem h308_c2 : checkCells p308 123207680 [(123863040, true), (124190720, true), (124518400, true), (124928000, true), (125337600, true), (126156800, true), (126976000, true), (127385600, true), (127795200, true), (127918080, true), (128040960, true), (128286720, true)] 128286720 = true := by decide
private theorem h308_c3 : checkCells p308 128286720 [(128778240, true), (129269760, true), (129761280, false), (130547712, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_308 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((851968 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((1703936 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((851968 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((3080192 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((4620288 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h308_hdr h308_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h308_hdr h308_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h308_hdr h308_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h308_hdr h308_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h308_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (hc3))))

private def p406 : LeafParams :=
  ⟨240123904, 4046848, 4259840, 425984, 638976, 0, 385024, 351136, 555867, 510, [(104857600, 112721920, 154606), (112721920, 119275520, 244155), (119275520, 124518400, 375704), (124518400, 127795200, 408497), (127795200, 129761280, 408497), (129761280, 130547712, 3963464), (130547712, 130940928, 3963464), (130940928, 131072000, 3963464)]⟩
private theorem h406_hdr : checkLeafHeader p406 = true := by decide
private theorem h406_c0 : checkCells p406 (-131072000) [((-126849536), true), ((-122627072), false), ((-114182144), false), ((-97292288), false), ((-63512576), false), (4046848, false), (4259840, false), (54558720, false), (79708160, false), (92282880, false), (98570240, false), (101713920, false)] 101713920 = true := by decide
private theorem h406_c1 : checkCells p406 101713920 [(103285760, false), (104071680, false), (104464640, false), (104857600, true), (108789760, false), (110755840, true), (111738880, true), (112230400, false), (112476160, true), (112721920, true), (113541120, true), (114360320, false)] 114360320 = true := by decide
private theorem h406_c2 : checkCells p406 114360320 [(115998720, false), (116817920, false), (117637120, true), (118456320, true), (118865920, false), (119070720, true), (119275520, true), (119930880, false), (120586240, false), (121896960, false), (123207680, true), (123863040, true)] 123863040 = true := by decide
private theorem h406_c3 : checkCells p406 123863040 [(124190720, true), (124354560, true), (124436480, true), (124518400, true), (124620800, true), (124723200, true), (124928000, true), (125337600, true), (125747200, true), (126156800, true), (126566400, true), (126976000, false)] 126976000 = true := by decide
private theorem h406_c4 : checkCells p406 126976000 [(127795200, true), (128778240, false), (129269760, false), (129331200, false), (129361920, false), (129392640, false), (129515520, false), (129761280, false), (130547712, false), (130940928, false), (131006464, false), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_406 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((4046848 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((4259840 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((425984 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((638976 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((385024 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h406_hdr h406_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h406_hdr h406_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h406_hdr h406_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h406_hdr h406_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h406_hdr h406_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h406_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (hc4)))))

private def p410 : LeafParams :=
  ⟨240123904, 3407872, 3620864, 0, 212992, 770048, 1155072, 347951, 557830, 21328, [(104857600, 112721920, 151758), (112721920, 119275520, 249281), (119275520, 124518400, 372318), (124518400, 127795200, 587056), (127795200, 129761280, 870097), (129761280, 130547712, 870097), (130547712, 130940928, 870097), (130940928, 131072000, 870097)]⟩
private theorem h410_hdr : checkLeafHeader p410 = true := by decide
private theorem h410_c0 : checkCells p410 (-131072000) [((-126869504), true), ((-122667008), false), ((-114262016), false), ((-97452032), false), ((-63832064), false), (3407872, false), (3620864, false), (54239232, false), (79548416, false), (92203008, false), (98530304, false), (101693952, false)] 101693952 = true := by decide
private theorem h410_c1 : checkCells p410 101693952 [(103275776, false), (104857600, true), (108789760, false), (110755840, false), (111738880, true), (112230400, true), (112721920, true), (114360320, true), (115998720, false), (117637120, false), (118046720, false), (118456320, true)] 118456320 = true := by decide
private theorem h410_c2 : checkCells p410 118456320 [(119275520, true), (120586240, true), (121896960, false), (123207680, false), (123535360, true), (123863040, true), (124518400, true), (125337600, false), (126156800, false), (126566400, false), (126976000, true), (127385600, true)] 127385600 = true := by decide
private theorem h410_c3 : checkCells p410 127385600 [(127795200, true), (128286720, false), (128778240, false), (129269760, false), (129515520, false), (129638400, false), (129761280, true), (129859584, true), (129957888, true), (130056192, true), (130154496, true), (130252800, true)] 130252800 = true := by decide
private theorem h410_c4 : checkCells p410 130252800 [(130351104, true), (130449408, true), (130547712, false), (130646016, false), (130744320, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_410 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3407872 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3620864 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((212992 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((770048 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((1155072 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h410_hdr h410_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h410_hdr h410_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h410_hdr h410_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h410_hdr h410_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h410_hdr h410_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h410_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (hc4)))))

private def p441 : LeafParams :=
  ⟨240123904, 4632576, 4659200, 0, 212992, 96256, 192512, 352291, 556827, 10622, [(104857600, 112721920, 153117), (112721920, 119275520, 258650), (119275520, 124518400, 367383), (124518400, 127795200, 565674), (127795200, 129761280, 692147), (129761280, 130547712, 998272), (130547712, 130940928, 3232726), (130940928, 131072000, 3232726)]⟩
private theorem h441_hdr : checkLeafHeader p441 = true := by decide
private theorem h441_c0 : checkCells p441 (-131072000) [((-122590464), true), ((-114108928), false), ((-97145856), false), ((-63219712), false), (4632576, false), (4659200, false), (54758400, false), (79808000, false), (92332800, false), (98595200, false), (101726400, false), (103292000, false)] 103292000 = true := by decide
private theorem h441_c1 : checkCells p441 103292000 [(104857600, true), (108789760, false), (110755840, false), (111738880, false), (112230400, false), (112721920, false), (114360320, true), (115998720, false), (117637120, true), (118456320, false), (118865920, false), (119275520, true)] 119275520 = true := by decide
private theorem h441_c2 : checkCells p441 119275520 [(119930880, false), (120586240, false), (121896960, false), (122552320, false), (123207680, true), (123863040, true), (124190720, false), (124518400, true), (125337600, true), (126156800, false), (126976000, false), (127385600, false)] 127385600 = true := by decide
private theorem h441_c3 : checkCells p441 127385600 [(127590400, false), (127795200, true), (128040960, true), (128286720, false), (128778240, true), (129269760, true), (129515520, false), (129638400, true), (129761280, false), (130154496, false), (130351104, false), (130449408, false)] 130449408 = true := by decide
private theorem h441_c4 : checkCells p441 130449408 [(130547712, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_441 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((4632576 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((4659200 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((212992 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((96256 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((192512 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h441_hdr h441_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h441_hdr h441_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h441_hdr h441_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h441_hdr h441_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h441_hdr h441_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h441_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (hc4)))))

private def p474 : LeafParams :=
  ⟨240123904, 4925440, 4952064, 0, 212992, 96256, 192512, 359176, 547446, 10832, [(104857600, 112721920, 184740), (112721920, 119275520, 257231), (119275520, 124518400, 371732), (124518400, 127795200, 570830), (127795200, 129761280, 701025), (129761280, 130547712, 1008196), (130547712, 130940928, 3224096), (130940928, 131072000, 3224096)]⟩
private theorem h474_hdr : checkLeafHeader p474 = true := by decide
private theorem h474_c0 : checkCells p474 (-131072000) [((-122572160), false), ((-114072320), false), ((-97072640), false), ((-63073280), false), (4925440, false), (4952064, false), (54904832, false), (79881216, false), (92369408, false), (98613504, false), (101735552, false), (104857600, true)] 104857600 = true := by decide
private theorem h474_c1 : checkCells p474 104857600 [(108789760, false), (110755840, false), (112721920, false), (115998720, true), (117637120, false), (118456320, false), (118865920, false), (119275520, false), (119930880, false), (120586240, false), (121896960, false), (122552320, false)] 122552320 = true := by decide
private theorem h474_c2 : checkCells p474 122552320 [(123207680, false), (123863040, false), (124190720, false), (124518400, true), (125337600, true), (126156800, false), (126976000, false), (127385600, false), (127590400, false), (127795200, false), (128040960, false), (128286720, false)] 128286720 = true := by decide
private theorem h474_c3 : checkCells p474 128286720 [(128778240, false), (129269760, false), (129515520, false), (129761280, true), (130154496, false), (130351104, false), (130449408, false), (130547712, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_474 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((4925440 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((4952064 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((212992 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((96256 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((192512 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h474_hdr h474_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h474_hdr h474_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h474_hdr h474_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h474_hdr h474_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h474_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (hc3))))

private def p497 : LeafParams :=
  ⟨240123904, 4259840, 5111808, 1277952, 1703936, 0, 770048, 382754, 506993, 0, [(91750400, 104857600, 29131), (104857600, 112721920, 254321), (112721920, 119275520, 254321), (119275520, 124518400, 296108), (124518400, 127795200, 296108), (127795200, 129761280, 965705), (129761280, 130547712, 4563197), (130547712, 130940928, 4563197), (130940928, 131072000, 4563197)]⟩
private theorem h497_hdr : checkLeafHeader p497 = true := by decide
private theorem h497_c0 : checkCells p497 (-131072000) [((-122613760), true), ((-114155520), false), ((-97239040), false), ((-63406080), false), (4259840, false), (5111808, false), (48431104, false), (70090752, false), (91750400, false), (98304000, false), (101580800, false), (103219200, false)] 103219200 = true := by decide
private theorem h497_c1 : checkCells p497 103219200 [(104038400, false), (104857600, true), (108789760, false), (112721920, false), (115998720, false), (117637120, false), (118456320, false), (119275520, true), (119930880, true), (120586240, false), (121896960, true), (123207680, true)] 123207680 = true := by decide
private theorem h497_c2 : checkCells p497 123207680 [(124518400, true), (126156800, false), (126976000, false), (127795200, false), (128778240, false), (128901120, false), (128962560, false), (129024000, true), (129269760, false), (129761280, false), (130547712, false), (130940928, false)] 130940928 = true := by decide
private theorem h497_c3 : checkCells p497 130940928 [(131072000, true)] 131072000 = true := by decide
theorem s2_leaf_497 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((4259840 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((5111808 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((1277952 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((1703936 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((770048 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h497_hdr h497_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h497_hdr h497_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h497_hdr h497_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h497_hdr h497_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h497_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (hc3))))

private def p508 : LeafParams :=
  ⟨240123904, 4259840, 5111808, 0, 851968, 2310144, 3080192, 378856, 508003, 38653, [(91750400, 104857600, 39671), (104857600, 112721920, 177904), (112721920, 119275520, 286135), (119275520, 124518400, 427735), (124518400, 127795200, 568615), (127795200, 129761280, 568615), (129761280, 130547712, 568615), (130547712, 130940928, 568615), (130940928, 131072000, 568615)]⟩
private theorem h508_hdr : checkLeafHeader p508 = true := by decide
private theorem h508_c0 : checkCells p508 (-131072000) [((-122613760), true), ((-114155520), false), ((-97239040), false), ((-63406080), false), (4259840, false), (5111808, false), (48431104, false), (70090752, false), (91750400, false), (98304000, false), (101580800, false), (104857600, true)] 104857600 = true := by decide
private theorem h508_c1 : checkCells p508 104857600 [(108789760, false), (110755840, true), (112721920, true), (115998720, false), (117637120, true), (119275520, true), (120586240, false), (121896960, true), (123207680, true), (124518400, true), (125337600, false), (126156800, false)] 126156800 = true := by decide
private theorem h508_c2 : checkCells p508 126156800 [(126976000, false), (127795200, true), (128286720, true), (128778240, false), (129269760, false), (129761280, false), (130154496, false), (130547712, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_508 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((4259840 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((5111808 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((851968 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((2310144 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((3080192 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h508_hdr h508_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h508_hdr h508_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h508_hdr h508_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h508_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (hc2)))

private def p542 : LeafParams :=
  ⟨240123904, 5111808, 6815744, 1703936, 3407872, 1540096, 3080192, 402439, 467572, 65019, [(91750400, 104857600, 75855), (104857600, 112721920, 189243), (112721920, 119275520, 268255), (119275520, 124518400, 340760), (124518400, 127795200, 379741), (127795200, 129761280, 379741), (129761280, 130547712, 379741), (130547712, 130940928, 379741), (130940928, 131072000, 379741)]⟩
private theorem h542_hdr : checkLeafHeader p542 = true := by decide
private theorem h542_c0 : checkCells p542 (-131072000) [((-122560512), true), ((-114049024), true), ((-97026048), false), ((-62980096), false), (5111808, false), (6815744, false), (49283072, false), (70516736, false), (91750400, false), (98304000, false), (101580800, false), (103219200, true)] 103219200 = true := by decide
private theorem h542_c1 : checkCells p542 103219200 [(104857600, true), (108789760, true), (110755840, true), (112721920, true), (114360320, true), (115998720, false), (117637120, true), (119275520, true), (120586240, true), (121896960, true), (123207680, true), (123863040, true)] 123863040 = true := by decide
private theorem h542_c2 : checkCells p542 123863040 [(124518400, true), (124928000, true), (125337600, true), (126156800, true), (126976000, true), (127385600, true), (127795200, true), (128040960, true), (128286720, true), (128778240, true), (129269760, true), (129761280, true)] 129761280 = true := by decide
private theorem h542_c3 : checkCells p542 129761280 [(130154496, true), (130547712, true), (130940928, true), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_542 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((5111808 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((6815744 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((1703936 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((3407872 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((1540096 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((3080192 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h542_hdr h542_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h542_hdr h542_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h542_hdr h542_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h542_hdr h542_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h542_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (hc3))))

private def p569 : LeafParams :=
  ⟨240123904, 6815744, 7667712, 0, 851968, 0, 770048, 412891, 468504, 37941, [(91750400, 104857600, 69662), (104857600, 112721920, 271760), (112721920, 119275520, 271760), (119275520, 124518400, 398353), (124518400, 127795200, 524304), (127795200, 129761280, 581137), (129761280, 130547712, 604587), (130547712, 130940928, 604587), (130940928, 131072000, 604587)]⟩
private theorem h569_hdr : checkLeafHeader p569 = true := by decide
private theorem h569_c0 : checkCells p569 (-131072000) [((-122454016), true), ((-113836032), true), ((-96600064), false), ((-62128128), false), ((-27656192), false), (6815744, false), (7667712, false), (49709056, false), (70729728, false), (81240064, false), (91750400, false), (98304000, false)] 98304000 = true := by decide
private theorem h569_c1 : checkCells p569 98304000 [(101580800, true), (103219200, true), (104038400, true), (104857600, true), (108789760, true), (112721920, true), (115998720, true), (117637120, true), (118456320, true), (118865920, true), (119275520, true), (120586240, true)] 120586240 = true := by decide
private theorem h569_c2 : checkCells p569 120586240 [(121896960, false), (123207680, true), (123863040, true), (124190720, true), (124518400, true), (124928000, true), (125337600, false), (126156800, true), (126976000, true), (127385600, true), (127590400, true), (127795200, true)] 127795200 = true := by decide
private theorem h569_c3 : checkCells p569 127795200 [(127918080, true), (128040960, true), (128286720, true), (128532480, true), (128778240, true), (129024000, true), (129269760, true), (129515520, true), (129761280, true), (129957888, false), (130154496, false), (130547712, false)] 130547712 = true := by decide
private theorem h569_c4 : checkCells p569 130547712 [(130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_569 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((6815744 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((7667712 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((851968 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((770048 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h569_hdr h569_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h569_hdr h569_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h569_hdr h569_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc3 := checkCells_cons_sound h569_hdr h569_c3 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc4 := checkCells_cons_sound h569_hdr h569_c4 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h569_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (intervalNeg_trans hc2 (intervalNeg_trans hc3 (hc4)))))

private def p573 : LeafParams :=
  ⟨240123904, 7667712, 8519680, 851968, 1703936, 0, 1540096, 407692, 473689, 45128, [(91750400, 104857600, 74222), (104857600, 112721920, 189225), (112721920, 119275520, 275502), (119275520, 124518400, 380522), (124518400, 127795200, 489606), (127795200, 129761280, 539158), (129761280, 130547712, 539158), (130547712, 130940928, 539158), (130940928, 131072000, 539158)]⟩
private theorem h573_hdr : checkLeafHeader p573 = true := by decide
private theorem h573_c0 : checkCells p573 (-131072000) [((-113729536), true), ((-96387072), false), ((-61702144), false), ((-27017216), false), (7667712, false), (8519680, false), (50135040, false), (70942720, false), (91750400, false), (98304000, false), (101580800, false), (104857600, true)] 104857600 = true := by decide
private theorem h573_c1 : checkCells p573 104857600 [(108789760, true), (110755840, false), (112721920, true), (115998720, true), (117637120, false), (119275520, true), (121896960, true), (123207680, true), (124518400, true), (126156800, true), (126976000, true), (127795200, true)] 127795200 = true := by decide
private theorem h573_c2 : checkCells p573 127795200 [(128286720, true), (128778240, true), (129761280, true), (130154496, true), (130547712, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_573 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((7667712 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((8519680 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((851968 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((1703936 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((1540096 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h573_hdr h573_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h573_hdr h573_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h573_hdr h573_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h573_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (hc2)))

private def p587 : LeafParams :=
  ⟨240123904, 10223616, 13631488, 1703936, 3407872, 0, 3080192, 405980, 473745, 63674, [(91750400, 104857600, 26170), (104857600, 112721920, 166078), (112721920, 119275520, 251357), (119275520, 124518400, 326890), (124518400, 127795200, 367523), (127795200, 129761280, 367523), (129761280, 130547712, 367523), (130547712, 130940928, 367523), (130940928, 131072000, 367523)]⟩
private theorem h587_hdr : checkLeafHeader p587 = true := by decide
private theorem h587_c0 : checkCells p587 (-131072000) [((-113410048), true), ((-95748096), true), ((-60424192), false), ((-25100288), false), (10223616, false), (13631488, false), (52690944, false), (72220672, false), (91750400, false), (98304000, false), (101580800, false), (104857600, true)] 104857600 = true := by decide
private theorem h587_c1 : checkCells p587 104857600 [(108789760, true), (112721920, true), (115998720, true), (119275520, true), (120586240, true), (121896960, true), (124518400, true), (126156800, true), (127795200, true), (128778240, true), (129761280, true), (130547712, true)] 130547712 = true := by decide
private theorem h587_c2 : checkCells p587 130547712 [(130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_587 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((10223616 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((13631488 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((1703936 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((3407872 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((3080192 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h587_hdr h587_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h587_hdr h587_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h587_hdr h587_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h587_hdr hbR (intervalNeg_trans hc0 (intervalNeg_trans hc1 (hc2)))

private def p598 : LeafParams :=
  ⟨240123904, 13631488, 17039360, 3407872, 6815744, 0, 6160384, 405716, 466132, 89975, [(104857600, 112721920, 113888), (112721920, 119275520, 206798), (119275520, 124518400, 233367), (124518400, 127795200, 233367), (127795200, 129761280, 233367), (129761280, 130547712, 233367), (130547712, 130940928, 233367), (130940928, 131072000, 233367)]⟩
private theorem h598_hdr : checkLeafHeader p598 = true := by decide
private theorem h598_c0 : checkCells p598 (-131072000) [((-94896128), true), ((-58720256), false), ((-22544384), false), (13631488, false), (17039360, false), (60948480, false), (82903040, false), (93880320, false), (104857600, true), (112721920, true), (115998720, true), (119275520, true)] 119275520 = true := by decide
private theorem h598_c1 : checkCells p598 119275520 [(121896960, true), (124518400, true), (126156800, true), (127795200, true), (129761280, true), (130547712, true), (130940928, true), (131072000, true)] 131072000 = true := by decide
theorem s2_leaf_598 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((13631488 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((17039360 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((3407872 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((6815744 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((6160384 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h598_hdr h598_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h598_hdr h598_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h598_hdr hbR (intervalNeg_trans hc0 (hc1))

private def p609 : LeafParams :=
  ⟨240123904, 27262976, 54525952, 27262976, 54525952, 0, 6160384, 525427, 285805, 0, [(112721920, 119275520, 666271), (119275520, 124518400, 1727281), (124518400, 127795200, 1727281), (127795200, 129761280, 1727281), (129761280, 130547712, 1727281), (130547712, 130940928, 1727281), (130940928, 131072000, 1727281)]⟩
private theorem h609_hdr : checkLeafHeader p609 = true := by decide
private theorem h609_c0 : checkCells p609 (-131072000) [((-91488256), false), ((-71696384), false), ((-51904512), true), ((-12320768), true), (27262976, false), (54525952, false), (83623936, false), (112721920, true), (119275520, false), (124518400, false), (127795200, false), (129761280, false)] 129761280 = true := by decide
private theorem h609_c1 : checkCells p609 129761280 [(130547712, false), (130940928, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_609 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((27262976 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((54525952 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((27262976 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((54525952 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((6160384 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h609_hdr h609_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h609_hdr h609_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h609_hdr hbR (intervalNeg_trans hc0 (hc1))

private def p631 : LeafParams :=
  ⟨240123904, 81788928, 88604672, 20447232, 27262976, 0, 6160384, 502304, 461002, 36695, []⟩
private theorem h631_hdr : checkLeafHeader p631 = true := by decide
private theorem h631_c0 : checkCells p631 (-131072000) [(81788928, false), (88604672, false), (131072000, false)] 131072000 = true := by decide
theorem s2_leaf_631 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((81788928 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((88604672 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((20447232 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((27262976 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((6160384 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h631_hdr h631_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact leaf_contradiction hf cd h631_hdr hbR (hc0)

end Erdos1038.Stage2Cert05
